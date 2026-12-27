import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 114359544709146) (lf 90117)) (node (lf 55528894341157) (lf 102260219002908) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980235) (lf 1135032458745249844) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 1044959922616074328) (lf 1958059) (lf 1958059))) (node (node (lf 1384601) (lf 123151744991239) (lf 127554355527716) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 927828389891833886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573325) (lf 8486466157483194499150) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666395640378834994) (lf 6936804511016068513804) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1543675923) (lf 112159112134708) (lf 990900782826569796) (lf 1543675923)) (node (lf 66524279119897) (lf 1026922976333217836) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297449857048) (lf 1022395190134030348) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1139548161054703836) (lf 104463134605326) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 102264984453258) (lf 1117010364392734806) (lf 102264984453258) (lf 102264984453258)) (node (lf 5570601027) (lf 1008901980485746734) (lf 5570601027) (lf 5570601027)) (node (lf 13208364209916567371846) (lf 124805575901216) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3473717) (lf 990896381558767636) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3539315) (lf 120958090608672) (lf 1204359)) (node (lf 1035923583082487942) (lf 1117005965339246620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849541) (lf 1008908577555513402) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 5682263784414951669772) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 10604306462) (lf 127554489745446) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 8855355976573503766558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966672) (lf 15435874388) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9224480056518695862450) (lf 7674728317161321299980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46731190542357) (lf 136347495333895) (lf 127557845188696) (lf 46731190542357)) (node (lf 105016045559963) (lf 125351037141036) (lf 105016045559963) (lf 105016045559963)) (node (lf 15034196172) (lf 9396051980) (lf 15034196172) (lf 15034196172)) (node (lf 3260681) (lf 693635708623208468) (lf 3260681) (lf 3260681))) (node (node (lf 18144022454287) (lf 1035951068523839584) (lf 18144022454287) (lf 18144022454287)) (node (lf 125907840311491) (lf 8486529190285791756334) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 1022420480512458788) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 990876590483390486) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3383707) (lf 13288128544) (lf 1220741)) (node (lf 15637749927) (lf 16107044892) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 8855446063959214129210) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909359) (lf 82472767504396) (lf 909359) (lf 909359))) (node (node (lf 81605370723245044590043142) (lf 1089580) (lf 127555160834096) (lf 81605370723245044590043142)) (node (lf 434227) (lf 123155906297886) (lf 434227) (lf 434227)) (node (lf 12544308436063486509076) (lf 1135039055815114836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 6051207674188580175886) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 13690830853) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661785629) (lf 1080987063388209196) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287299617) (lf 1022401787740766228) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 1044916484389994516) (lf 3211543) (lf 3211543))) (node (node (lf 2080563215) (lf 1008893184392282140) (lf 2080563215) (lf 2080563215)) (node (lf 127007486173379) (lf 113255335444532) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 1044959919931719728) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440973) (lf 96767089967126) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335889) (lf 102263507337244) (lf 7010609514903689986084) (lf 335889)) (node (lf 837765199679471754) (lf 86864908615710) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 936862535504150670) (lf 125358016593996) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057856721) (lf 6125057699778824273932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 927837189810274350) (lf 8560172059089269456956) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1008901980485435436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068102) (lf 138553498501216) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1121531563521933528) (lf 120955808776206) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393367) (lf 125353251864660) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 102266258800686) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1130500273559961622) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 6936768486617095995412) (lf 3227941) (lf 3227941))) (node (node (lf 87046200935750735069642768) (lf 138546786959388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094345) (lf 1035945568885194804) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1022425980218163268) (lf 893003) (lf 893003)) (node (lf 3342681) (lf 855768595756744730) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3539307) (lf 747687700647411744) (lf 155655)) (node (lf 1026913085091496068) (lf 1080966172666970140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 1117024657037197364) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 127558584336488) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 126452897726492) (lf 7010591501604692099110) (lf 1138699)) (node (lf 97318524510351) (lf 1080950779504132126) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353743) (lf 131955220676686) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 7010609501709550452748) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 117656670355508) (lf 114362363281476) (lf 1812127763)) (node (lf 136351858360472) (lf 927853678659469356) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 124803965255692) (lf 136903762043081) (lf 136903762043081)) (node (lf 9335178535360133824700) (lf 990906276760911886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15944730714125) (lf 15301910628) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8265105211006091182126) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 124807186710560) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 990899680093700116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3424633) (lf 12348489760) (lf 1335435)) (node (lf 3288670247) (lf 125351037141020) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 117660227125306) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000833945388945089052676) (lf 1035914784640122910) (lf 103365904662576) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 113260301500446) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1026943867054456916) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 114358605185036) (lf 8121131093) (lf 8121131093))) (node (node (lf 83418980840616371656237060) (lf 102263507550266) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029098) (lf 14362001452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 1022399588314824718) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 7674539170375017906196) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121431) (lf 1035953267547095140) (lf 34636831121431) (lf 34636831121431)) (node (lf 1026930679425286276) (lf 927843783054671924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 11006664740) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178821) (lf 846759197344530454) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3539327) (lf 15570108448) (lf 188423)) (node (lf 12416589993) (lf 1035951066443415580) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 9298276008120105762874) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 7674539165976971395084) (lf 16175194287) (lf 16175194287))) (node (node (lf 113811198713999) (lf 125353251864620) (lf 103366441533496) (lf 113811198713999)) (node (lf 12550824099) (lf 136350046027806) (lf 12550824099) (lf 12550824099)) (node (lf 5973401671) (lf 136353804124246) (lf 5973401671) (lf 5973401671)) (node (lf 66527500640313) (lf 990874390923231246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 1135019265209892940) (lf 1253401) (lf 1253401)) (node (lf 11658617006051033448476) (lf 1117019159478976556) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101296856) (lf 1022418280415428628) (lf 15101296856) (lf 15101296856)) (node (lf 3162395) (lf 6936714443421567451156) (lf 3162395) (lf 3162395))) (node (node (lf 105014032031895) (lf 95660598984732) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486430125394151096454) (lf 1080977167783411764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1022420481854636088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211601) (lf 103364159832086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1106053) (lf 112159246352412) (lf 103365099356196) (lf 1106053)) (node (lf 26941055082509) (lf 86867056099358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 138552156323916) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919587536) (lf 990882087370522636) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5435957261) (lf 963865986829303854) (lf 8560226102284798001212) (lf 5435957261)) (node (lf 4228325399) (lf 5637570604) (lf 4228325399) (lf 4228325399)) (node (lf 1108004270018969750) (lf 138553766936676) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1121531562716496056) (lf 90169483231246) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139161) (lf 136348368306260) (lf 14564139161) (lf 14564139161)) (node (lf 105015844126878) (lf 9150422825756193669166) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132933) (lf 1022435872735952918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 7674674278363839266836) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164750401552) (lf 102258474123292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 15033172020) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 15235317828) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 6789140494130157486106) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 855774093314916384) (lf 548875)) (node (lf 1368103) (lf 1026932871938015260) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 112162668904506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194661) (lf 15571116136) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 783713205506916382) (lf 103365233573926) (lf 9597722763)) (node (lf 131404458762415) (lf 8855274911780210950174) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353741) (lf 9298167932724164952142) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 8560136003903971360780) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 125351036878853) (lf 114362497499206) (lf 14161191059)) (node (lf 34638576050203) (lf 1035940071326973996) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570696) (lf 1022420478901846028) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))) (node (node (lf 33537319477269) (lf 15436144742) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042021443) (lf 123156980039726) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 124808529051680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227961) (lf 114359142055956) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1044938474622779424) (lf 1597603)) (node (lf 3825541157) (lf 14362001436) (lf 3825541157) (lf 3825541157)) (node (lf 121509793800333) (lf 123157785346106) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7969660049559096819724) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 102258474057733) (lf 7969876242132420296752) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 963857187447930910) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 1035953265466703956) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 5682263785514463297550) (lf 8389566517) (lf 8389566517))) (node (node (lf 10201768068) (lf 12483354682) (lf 10201768068) (lf 10201768068)) (node (lf 9224227823600260169882) (lf 15033172012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794655) (lf 1022408384407977998) (lf 794655) (lf 794655)) (node (lf 3244303) (lf 747678904554356756) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1135032459349426276) (lf 4228128799) (lf 4228128799)) (node (lf 56630687948871) (lf 1026922976333217844) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1022425978204897318) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 10066591766) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 2953019397) (lf 6789194542823244169252) (lf 1237127)) (node (lf 3154485291) (lf 1035953265466703900) (lf 3154485291) (lf 3154485291)) (node (lf 5302181903) (lf 963882476215369804) (lf 5302181903) (lf 5302181903)) (node (lf 1080995317645164718) (lf 846753699786391564) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6420178585566483398790) (lf 131950321729580) (lf 104465953177656) (lf 6420178585566483398790)) (node (lf 33538661834773) (lf 9150611968144450551838) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839052823) (lf 8855464093750886432854) (lf 5839052823) (lf 5839052823)) (node (lf 13872496542763149099064) (lf 990876589946519566) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972893719) (lf 13825531982) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 95663149187118) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 1022431474555158548) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 7969732111551181389844) (lf 3490077) (lf 3490077))) (node (node (lf 87421510402190) (lf 113254932512796) (lf 87421510402190) (lf 87421510402190)) (node (lf 4899528773) (lf 123151745450036) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 15235219512) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342673) (lf 990900779739562006) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 8926167068) (lf 104464611000356) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1116979577059901470) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434573) (lf 963883575726997582) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 7231871351402665394188) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9731956877) (lf 1008901980485435397) (lf 127555966140476) (lf 9731956877)) (node (lf 1396149973103820822) (lf 125351036878892) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 66526426882133) (lf 136355548954736) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 7674638246268285353998) (lf 2072701) (lf 2072701))) (node (node (lf 85231410240267290920763402) (lf 14362386518) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685090993) (lf 8486421103894734667822) (lf 12685090993) (lf 12685090993)) (node (lf 134705543946405) (lf 124804904779802) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457327) (lf 7010609506107596963860) (lf 3457327) (lf 3457327))) (node (node (lf 11476967587) (lf 426012) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 16643981364) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 124809335324742) (lf 1958125) (lf 1958125)) (node (lf 3506533) (lf 91269800181786) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 120957419438112) (lf 1138821)) (node (lf 127005338427555) (lf 963883575726948380) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531337228) (lf 113262180548666) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693645) (lf 6493893502061884063756) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 86867055984645) (lf 107763280150566) (lf 10403045515)) (node (lf 105015105872015) (lf 112160789856286) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353681) (lf 1117010363385823316) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 7969849200743446724620) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 126452897726516) (lf 118761215164496) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 13825065004) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9150593986187843141784) (lf 1022431474018287628) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3383707) (lf 6789077440436839301140) (lf 3383707) (lf 3383707))) (node (node (lf 10478020865789331144716) (lf 16644087928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926090784102505085681668) (lf 136351119769646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1859616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 693636808134836246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3473789) (lf 120959030247456) (lf 172037)) (node (lf 7046897705) (lf 1135024762163740700) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 136351925076026) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 5682272791614206427148) (lf 909415) (lf 909415))) (node (node (lf 43433863667727) (lf 112155286667271) (lf 990906279042613296) (lf 43433863667727)) (node (lf 16174686377) (lf 117658348077086) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486623812) (lf 1080990361923141716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980582645) (lf 990873291411587086) (lf 16980582645) (lf 16980582645))) (node (node (lf 118207768879251) (lf 1035930177937129530) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860085) (lf 16643981356) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1022435872199081998) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 882786895388737556) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870927) (lf 1135043454465704056) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217821735768226848774) (lf 13690830900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 11140882470) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227975) (lf 90170020102166) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204807) (lf 3489890309) (lf 7231952429390097743908) (lf 204807)) (node (lf 12550791339) (lf 1117019159478976540) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 117661435084876) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992432) (lf 972854491231813644) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574514024582) (lf 95661001654277) (lf 7674701321951836094524) (lf 7600842271574514024582)) (node (lf 31339638464533) (lf 837765192095219756) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 125359358771296) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 846754799298019342) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825475609) (lf 117656804573268) (lf 3825475609) (lf 3825475609)) (node (lf 4228243487) (lf 1035923578652360750) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 15234924564) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 7010510426915794632724) (lf 3277089) (lf 3277089))) (node (node (lf 855771350710796430) (lf 123151745122332) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5436416069) (lf 136347495596084) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 15235252284) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178841) (lf 14765178902) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646725) (lf 1089564) (lf 108862657576996) (lf 1646725)) (node (lf 34637904994343) (lf 95668115193886) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 1135020364117213262) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 6936768482219049484300) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 1035923580733145134) (lf 990910678028714046) (lf 14026940557)) (node (lf 3825639465) (lf 927843783054671916) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769369) (lf 8855464099248444571744) (lf 66526963769369) (lf 66526963769369)) (node (lf 208915598770236) (lf 101164599672846) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 837756402512576650) (lf 1026938371845161046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12752191664) (lf 113261375242286) (lf 12752191664) (lf 12752191664)) (node (lf 9003056068993060733092) (lf 1022431474957811738) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 8560136008302017871892) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 131948911951900) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1135030259721961524) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 13959454800) (lf 1941675) (lf 1941675)) (node (lf 3457383) (lf 7969840201240773361690) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 118757591285786) (lf 155653)) (node (lf 88253503491431971867082756) (lf 12482723868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893198019) (lf 1080990361923141684) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 14496325720) (lf 1859787) (lf 1859787))) (node (node (lf 1646745) (lf 125351036682245) (lf 7010555472807673069606) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 86867056164894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595533) (lf 9298122896727891165262) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 7231952416195958210572) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 113258623778868) (lf 8560181070686570725444) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 1080966172666970156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 1022398488668962828) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548161054703804) (lf 107761669537806) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143888236565) (lf 15033171973) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1026916379263664174) (lf 13356277955) (lf 13356277955)) (node (lf 13208364209916567371814) (lf 124805710135328) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3506485) (lf 8560145015501272629268) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3252619) (lf 11811553312) (lf 1335431)) (node (lf 1035923583015338118) (lf 1135020364117164060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026922976333430842) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 666609712812425228) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 1008893187010068510) (lf 6936804530807277813808) (lf 1155085)) (node (lf 8781505959783715651726) (lf 9150503881753393463326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906933904) (lf 16107044948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 138547391594548) (lf 15571058792) (lf 46732801187861)) (node (lf 103916399648923) (lf 126450682986540) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913268957) (lf 15234859020) (lf 16913268957) (lf 16913268957)) (node (lf 3293449) (lf 6789095454835348815892) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121435) (lf 1080987063388209157) (lf 34636831121435) (lf 34636831121435)) (node (lf 125907840344261) (lf 9150611976940543574062) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 1130511269615927332) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244349) (lf 84672461881366) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1351813) (lf 3408255) (lf 13959299104) (lf 1351813)) (node (lf 11879653541) (lf 16643981340) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 693631310576697356) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 1105964) (lf 7231970454783723536440) (lf 96216999387275)) (node (lf 3959857203) (lf 125354929586206) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 6124994650483552600078) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 13691297868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 1135030259721961516) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401054597152) (lf 124804502126612) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227927) (lf 9932374036) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1026907583170199580) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 13825065012) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 11811971120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457357) (lf 990893083158052886) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 102263641554972) (lf 7231970443788607258660) (lf 598033)) (node (lf 26941055131685) (lf 837756396002181150) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781587041621250719886) (lf 126457528238156) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856689) (lf 6789140486433576091660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957263) (lf 95663149137925) (lf 107764756545596) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 102258474123308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 972895731106496662) (lf 126459138850916) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1121531563521933496) (lf 9529720846) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877015) (lf 125351037140999) (lf 14563877015) (lf 14563877015)) (node (lf 12819325087) (lf 8264979110216524578862) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 1022418280549646358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 990888684977258516) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652056) (lf 95661001654300) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7047159881) (lf 1080981565829988404) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1022431477776384068) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 936833390257373210) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 792723697592205344) (lf 548871)) (node (lf 1026913085091496068) (lf 1135009369000722460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 1135039055815114804) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1802339) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 136348368306204) (lf 990893084231794726) (lf 1006739467)) (node (lf 105015240155303) (lf 1134993975837884446) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573265) (lf 136353267253326) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007219) (lf 7231970430594467725324) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 425989) (lf 14765555780) (lf 10134659219)) (node (lf 1531963) (lf 963882476215304236) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 1022407284762116108) (lf 136903762043033) (lf 136903762043033)) (node (lf 25636487230) (lf 114358739402766) (lf 25636487230) (lf 25636487230))) (node (node (lf 33537051025429) (lf 15301927012) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 8486466139891008454702) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 124807320944672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 8560172037099036901396) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3449251) (lf 855787287454646304) (lf 1597579)) (node (lf 3825541159) (lf 131948912214044) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 8265105217603160948794) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 95666437472300) (lf 7231979457584931782704) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 8265069173412979130398) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134467) (lf 1035951066443415636) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 118756651761676) (lf 8121131061) (lf 8121131061))) (node (node (lf 83572884127876) (lf 102263641767994) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150620029082) (lf 1008923970718318636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794711) (lf 1130485979371716622) (lf 794711) (lf 794711)) (node (lf 3326221) (lf 990876590349172756) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 1080989263820882020) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 102260219002932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 15235055652) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 855766396733489174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 1105925) (lf 7010510435711887654948) (lf 319495)) (node (lf 15637815465) (lf 1080987063388209180) (lf 15637815465) (lf 15637815465)) (node (lf 5436465167) (lf 7896134317226884448332) (lf 5436465167) (lf 5436465167)) (node (lf 16040911055) (lf 990876589812301836) (lf 16040911055) (lf 16040911055))) (node (node (lf 96217938911371) (lf 126452763508780) (lf 7231979461982978293816) (lf 96217938911371)) (node (lf 12550824083) (lf 138549069316126) (lf 12550824083) (lf 12550824083)) (node (lf 5973401623) (lf 138552827412566) (lf 5973401623) (lf 5973401623)) (node (lf 1693419988130267224) (lf 82472901722126) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 1135043453861691436) (lf 16980091067) (lf 16980091067)) (node (lf 15101296848) (lf 1022420479438716948) (lf 15101296848) (lf 15101296848)) (node (lf 3244315) (lf 7010501419716539875348) (lf 3244315) (lf 3244315))) (node (node (lf 105014032031887) (lf 3490021404) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466154191170060422) (lf 1117005965339246644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 882806688678707256) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244369) (lf 990896381692985366) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 113254932381701) (lf 7231979450987862016036) (lf 1187975)) (node (lf 33538393350157) (lf 963857187447603230) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 8486529206778466173004) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 90169349013516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 11677319173) (lf 114361826410556) (lf 3288604689)) (node (lf 3825524759) (lf 117653515960364) (lf 3825524759) (lf 3825524759)) (node (lf 1108003719927611542) (lf 131956831289446) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121530463204868280) (lf 7010510423617259749390) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 972878684850667668) (lf 136347495596039) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819341497) (lf 918829987132964910) (lf 12819341497) (lf 12819341497)) (node (lf 134705812644037) (lf 124809334931478) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522861) (lf 7969822183543728963604) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 112155286732828) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 15301640244) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 16845930564) (lf 811051) (lf 811051)) (node (lf 3391845) (lf 6936714446720102334490) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 11006148640) (lf 286739)) (node (lf 6912598055) (lf 1035940071326973980) (lf 6912598055) (lf 6912598055)) (node (lf 12248998395249496195084) (lf 8265060181606887161914) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389533805) (lf 16846225512) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 86870344499230) (lf 7231979452087373643814) (lf 10403029131)) (node (lf 131403519221903) (lf 9150422816960100646942) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556881) (lf 8855464089352839921742) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 103363488743436) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 125353251864628) (lf 990910678565584966) (lf 10403111059)) (node (lf 11584834534455804051498) (lf 1080976068271767596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1008925627905540248) (lf 1022421578413490188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 675621310113693716) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477261) (lf 16107044869) (lf 33537319477261) (lf 33537319477261)) (node (lf 46734412161093) (lf 125356003328046) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 124809065988128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 118757188632596) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 12616957984) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1008923970718318620) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 125356808634426) (lf 130305886822541) (lf 130305886822541)) (node (lf 925807) (lf 990873291277369356) (lf 925807) (lf 925807))) (node (node (lf 112159649513604) (lf 102263507337260) (lf 107763951239216) (lf 112159649513604)) (node (lf 11879702697) (lf 10603888670) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 1080989262411497556) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 666610812324053006) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1008908580038639674) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 15301640236) (lf 1548349) (lf 1548349)) (node (lf 712783) (lf 1130494775464869902) (lf 712783) (lf 712783)) (node (lf 3260687) (lf 828743699054985236) (lf 3260687) (lf 3260687))) (node (node (lf 17044242358287) (lf 1135033558861054054) (lf 17044242358287) (lf 17044242358287)) (node (lf 98530627489893313900199942) (lf 1080966172666970164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 1130512369261789222) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 6125057705276382412822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 8925839388) (lf 7010555471708161441828) (lf 1368199)) (node (lf 3959791659) (lf 1080989262411497500) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 13690896460) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 855760899175350284) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 136348368306220) (lf 114361557975096) (lf 7600770206283894702214)) (node (lf 29140480991253) (lf 9150620975343705309214) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 9150611998930776129622) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 84671925010446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214797333) (lf 1026933973664432206) (lf 2214797333) (lf 2214797333)) (node (lf 516155) (lf 963865983540690990) (lf 516155) (lf 516155)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 990882087907393556) (lf 3178785) (lf 3178785))) (node (node (lf 104464276209814) (lf 5637505052) (lf 104464276209814) (lf 104464276209814)) (node (lf 5436416071) (lf 125351037141044) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 16845832248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375445) (lf 108861718052886) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1187973) (lf 9060384796) (lf 7969876235535350530084) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1134993975837818910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 13825114190) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085497268139327664) (lf 990883186882166796) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456911) (lf 1008901982968873006) (lf 990899682912272446) (lf 11879456911)) (node (lf 1396146674166186006) (lf 131948911951916) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 66526963769429) (lf 138554572243056) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915598835820) (lf 96766553096206) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10404098780955983101962) (lf 14362402902) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466222612656) (lf 8855355985369596788782) (lf 104466222612656) (lf 104466222612656)) (node (lf 9003074085041039229124) (lf 1022413882771505178) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522863) (lf 7231970434992514236436) (lf 3522863) (lf 3522863))) (node (node (lf 12013838499) (lf 123151745187868) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 16912449588) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 15235334214) (lf 1941731) (lf 1941731)) (node (lf 3359079) (lf 96767358402586) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 11140382752) (lf 1204357)) (node (lf 783718705347707014) (lf 13825064988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082885) (lf 8265069188806141919290) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 7674485122781442850828) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 963857190736281630) (lf 114360350015526) (lf 11476787339)) (node (lf 131403384938639) (lf 8265060166213724373022) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906966728) (lf 1135024762163740756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859795) (lf 990896381021896716) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 131948911951877) (lf 14765654096) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 1008919572671741996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454455960) (lf 120955675107340) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799912972) (lf 16912449541) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 2056224) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 6789095455934860443670) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3506557) (lf 1044939574134423584) (lf 303109)) (node (lf 11342766245) (lf 15033171996) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 138550948364346) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 675616912067182604) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 5637505029) (lf 114361021104176) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 8265105202209998159902) (lf 16174686353) (lf 16174686353)) (node (lf 12544182333624451366932) (lf 1117019159478976596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712114405) (lf 81373390077966) (lf 16712114405) (lf 16712114405))) (node (node (lf 118208171548823) (lf 1080966174076698682) (lf 118208171548823) (lf 118208171548823)) (node (lf 33539064438813) (lf 16912449580) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288977) (lf 15234875406) (lf 6510288977) (lf 6510288977)) (node (lf 3227925) (lf 936830091722489876) (lf 3227925) (lf 3227925))) (node (node (lf 2080595983) (lf 86864371630108) (lf 2080595983) (lf 2080595983)) (node (lf 118211393167559) (lf 1008918473160097844) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 15235072038) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260743) (lf 7305658333195195957270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335879) (lf 8925904924) (lf 7674674287159932289060) (lf 335879)) (node (lf 11745452171) (lf 1117024657037197340) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 8412679180088710447180) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 120955674558476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 95666437521454) (lf 7969849227131725791292) (lf 1187857)) (node (lf 33538661720085) (lf 918829986595848236) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 126458870415456) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 855761998686978062) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972959257) (lf 688133) (lf 5972959257) (lf 5972959257)) (node (lf 516143) (lf 1080959575597154350) (lf 516143) (lf 516143)) (node (lf 1859779) (lf 16845537300) (lf 1859779) (lf 1859779)) (node (lf 3293473) (lf 7231871355800711905300) (lf 3293473) (lf 3293473))) (node (node (lf 53328528793629) (lf 126450682658844) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973286981) (lf 138546787287092) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 16845865020) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211609) (lf 127553416003606) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253521) (lf 229383) (lf 114360215797796) (lf 1253521)) (node (lf 26941189316623) (lf 8855220868584682405918) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 117661569302606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 102263507337268) (lf 118760007204926) (lf 14027202705)) (node (lf 3825639449) (lf 102260219002924) (lf 3825639449) (lf 3825639449)) (node (lf 103971162662587912732344344) (lf 9298185957018279116896) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436585663037500) (lf 7674692289463813898254) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 86871821664394) (lf 1035945570965700694) (lf 86871821664394) (lf 86871821664394)) (node (lf 12617973936) (lf 8265069182209072152622) (lf 12617973936) (lf 12617973936)) (node (lf 9003074083391570215076) (lf 124809334964250) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 103364025614356) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 138546787024924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1035953265466703924) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 15235416144) (lf 1958115) (lf 1958115)) (node (lf 3539303) (lf 990895282449776666) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 14765211674) (lf 548869)) (node (lf 88255274414891845003001860) (lf 1008908577555300380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 1117019159478976564) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 15235481688) (lf 1859755) (lf 1859755))) (node (node (lf 1646761) (lf 125353251864604) (lf 96768163708966) (lf 1646761)) (node (lf 97318524510375) (lf 10603626526) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858316945) (lf 123159127523406) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056437) (lf 7969822179145682452492) (lf 2056437) (lf 2056437))) (node (node (lf 3422724115) (lf 8926167092) (lf 108864805060676) (lf 3422724115)) (node (lf 16711622825) (lf 1116994970222805036) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 1022399588180606988) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054572732) (lf 990900779202691086) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888236557) (lf 15033475168) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1135002771931168814) (lf 13624713411) (lf 13624713411)) (node (lf 13208364209366475784230) (lf 124806381305888) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3522869) (lf 104463537258516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3375481) (lf 846777889042399264) (lf 1597575)) (node (lf 1384489) (lf 688156) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 1080966172667183162) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517101) (lf 6051198665889813790732) (lf 16980517101) (lf 16980517101))) (node (node (lf 42334217805837) (lf 1026907583170199557) (lf 7231952435987167510576) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 927828390294700062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 16643981396) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389599349) (lf 107761535320076) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 918836587491065914) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 131948912214060) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 16845471756) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326217) (lf 6936669407425293664276) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1080987064931844192) (lf 2214846491) (lf 2214846491)) (node (lf 918844288368394372) (lf 8855473078959908634670) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243881) (lf 124809335046180) (lf 62129454243881) (lf 62129454243881)) (node (lf 3350935) (lf 738672804677025814) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3441023) (lf 14496235552) (lf 1613957)) (node (lf 12416524453) (lf 16912449564) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 8855464078357723643962) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194343) (lf 6789095450437302304780) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938927759) (lf 123151745122309) (lf 7674692312553558081592) (lf 96217938927759)) (node (lf 3557187603) (lf 126454441230366) (lf 3557187603) (lf 3557187603)) (node (lf 5973401683) (lf 125358687682646) (lf 5973401683) (lf 5973401683)) (node (lf 16577781975) (lf 6789077437138304417806) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 1026932874152804428) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810909) (lf 1080989262411497516) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961617) (lf 1022407285298987028) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 6125057704176870785044) (lf 3277079) (lf 3277079))) (node (node (lf 4228112399) (lf 1080950779503951900) (lf 4228112399) (lf 4228112399)) (node (lf 127008023109831) (lf 1026933971449659444) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 15235153968) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490125) (lf 101165136543766) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598057) (lf 112155286536197) (lf 7674692301558441803812) (lf 598057)) (node (lf 33538124898317) (lf 918821190502809630) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071971074416656526) (lf 131955086458956) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057660081) (lf 6936714439023520940044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 95666437783598) (lf 7674737350748855124028) (lf 2214731789)) (node (lf 3825623079) (lf 112155286732844) (lf 3825623079) (lf 3825623079)) (node (lf 1108004270019068054) (lf 131956697071716) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121531563521802424) (lf 6125057700878335901710) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393365) (lf 126452763508820) (lf 12416393365) (lf 12416393365)) (node (lf 12819226783) (lf 8412553062806469427246) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 96766955749396) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 11677319196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512069) (lf 1117010363385823284) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 124809335308356) (lf 909411) (lf 909411)) (node (lf 3490145) (lf 120956614082586) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 828752495148040224) (lf 155659)) (node (lf 125355399856260) (lf 13690830876) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 918836584202731578) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 1859804) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 138547391594524) (lf 101166210285606) (lf 1812045835)) (node (lf 97318524477583) (lf 837756397747126302) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 138552290541646) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 7674692288364302270476) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1089588) (lf 127556503011396) (lf 10403094675)) (node (lf 34638710399019) (lf 13690830892) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930377) (lf 1022408384273760268) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 118756785979406) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 15435874309) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 8855401021365870575662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 124807723647008) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 107762072190996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3187075) (lf 882808885621522464) (lf 1335443)) (node (lf 7046766631) (lf 136347495596060) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 8855401027962940342330) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 7231790286609372577804) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136398098436) (lf 3490021381) (lf 8560145030894435418160) (lf 81000834017453136398098436)) (node (lf 62125695688749) (lf 9150512888952648220702) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1080987063388209236) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 14765096972) (lf 8389566565) (lf 8389566565))) (node (node (lf 83572884127876) (lf 12482723845) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 1080981565829988396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794703) (lf 1022401787338113038) (lf 794703) (lf 794703)) (node (lf 3162383) (lf 84672327663636) (lf 3162383) (lf 3162383))) (node (node (lf 34636831121423) (lf 1117018060839911524) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026932878649892996) (lf 12482723892) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642313) (lf 16845668388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 972859988789952534) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 138547391594503) (lf 8560036937906308562980) (lf 581639)) (node (lf 15637881001) (lf 1117015860944044060) (lf 15637881001) (lf 15637881001)) (node (lf 5302214727) (lf 113263388508236) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 84671790792716) (lf 16040911023) (lf 16040911023))) (node (node (lf 113810124955787) (lf 126452897726508) (lf 7674701319752812838968) (lf 113810124955787)) (node (lf 102266595197074) (lf 8855446048566051340318) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988130267192) (lf 693632410088325134) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 2214797335) (lf 13825064965) (lf 2214797335) (lf 2214797335)) (node (lf 16912982202) (lf 837765192095268910) (lf 16912982202) (lf 16912982202)) (node (lf 15101264080) (lf 1022421578950361108) (lf 15101264080) (lf 15101264080)) (node (lf 3277083) (lf 7231862348601457147924) (lf 3277083) (lf 3277083))) (node (node (lf 105014031999119) (lf 102258474057756) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466157489772093574) (lf 117653516222516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803273) (lf 1130512370469748792) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260753) (lf 104463671476246) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 113258757996572) (lf 7674701308757696561188) (lf 1253511)) (node (lf 33538124849165) (lf 10603560990) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523156041) (lf 8855464088253328293964) (lf 44535523156041) (lf 44535523156041)) (node (lf 8892402629997261095088) (lf 6936723446222775697420) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436088337) (lf 11678031918) (lf 118759872987196) (lf 5436088337)) (node (lf 4228177943) (lf 426028) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 7969741115451901263886) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 138547391594580) (lf 1269787) (lf 1269787)) (node (lf 12819341489) (lf 112161863598126) (lf 12819341489) (lf 12819341489)) (node (lf 128108474179749) (lf 15234940950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 990893083023835156) (lf 3408175) (lf 3408175))) (node (node (lf 2617548835) (lf 113254932578332) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 15435874356) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1022431477910601798) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 90170288537626) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 846767993437601824) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1080976068271767580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 8412634134196832010298) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194605) (lf 639588115048153100) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 837756401035460638) (lf 8560145025396877279270) (lf 11476770955)) (node (lf 96218744414351) (lf 9297996769550045495326) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579089) (lf 14362001492) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 7231979437793722482700) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 125351036878855) (lf 14765572166) (lf 12013723795)) (node (lf 11584834534455804051482) (lf 113255335444524) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454570648) (lf 1130511268005314572) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795))) (node (node (lf 33537050976269) (lf 16107217008) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042054213) (lf 126455514972206) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 15235514400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 14765162516) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3416479) (lf 882809985133166624) (lf 1089541)) (node (lf 3825606697) (lf 1035945568885194780) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 126456320278586) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 8559955859918876213260) (lf 7584211023) (lf 7584211023))) (node (node (lf 112159850864772) (lf 112155286667269) (lf 8560181059691454447664) (lf 112159850864772)) (node (lf 11879702673) (lf 1008893184392724510) (lf 11879702673) (lf 11879702673)) (node (lf 48933972254741) (lf 1117018059967332436) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 6124985643284297842702) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 1026922978548154426) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504365) (lf 15435874348) (lf 33539064504365) (lf 33539064504365)) (node (lf 712735) (lf 1022425976594284558) (lf 712735) (lf 712735)) (node (lf 3293455) (lf 846758097832902676) (lf 3293455) (lf 3293455))) (node (node (lf 34636696870935) (lf 1135033558995271782) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217785703672605851654) (lf 1135009369000722484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 1022435873809694758) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 6493992586751244533782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 95666437472284) (lf 96768029491236) (lf 1630343)) (node (lf 3959808043) (lf 1117018059967332380) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 1008918473160163404) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 882782497342226444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 138546786959365) (lf 118759604551736) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 9298275992726942973982) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 8855473100950141190230) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 792711602964267022) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410069) (lf 1117005965339246599) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 11677368366) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 124809334915092) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 90169885884436) (lf 3211553) (lf 3211553))) (node (node (lf 104464276209806) (lf 117653515894812) (lf 104464276209806) (lf 104464276209806)) (node (lf 5973286983) (lf 126450682986548) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 124809335242812) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424597) (lf 114359276273686) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253509) (lf 117656804573212) (lf 990899681167441956) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 783713200071098398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 1008919572671791182) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 91268860657676) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 1026916379263352837) (lf 107764890763326) (lf 14026940559)) (node (lf 1396149972701069334) (lf 136347495333932) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 66526426865689) (lf 138555109113976) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436585663037500) (lf 7674674275065304383502) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 102815008776339) (lf 1008923973335646294) (lf 102815008776339) (lf 102815008776339)) (node (lf 12752224440) (lf 927837186387722286) (lf 12752224440) (lf 12752224440)) (node (lf 9003074085041039229092) (lf 1022420479841370138) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178801) (lf 7674692292762348781588) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 125351036878876) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1026943867054456884) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 16845946950) (lf 2056429) (lf 2056429)) (node (lf 3408231) (lf 101165404979226) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 828759092217905184) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1008919572671741980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301387) (lf 8412643141396086767674) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 7969633027961332547596) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 10603446277) (lf 118758396592166) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 8412634118803669221406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8265082710607389065360) (lf 15033172052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 8560145011103226118156) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 131950321729588) (lf 127557308317776) (lf 1220629)) (node (lf 105016045559987) (lf 688172) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103322218701) (lf 124809334849548) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211529) (lf 990874391325884436) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 16912523388) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 8412724199592309817390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 1022408385884373028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 6936669408524805292054) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3539325) (lf 12751192096) (lf 565253)) (node (lf 11879653543) (lf 15301640220) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 8412724206189379584058) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 6051207673089068548108) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370651179753903570950) (lf 8926167084) (lf 118759067680816) (lf 81605370651179753903570950)) (node (lf 1080961229026295952) (lf 8855401012569777553438) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486623764) (lf 1135033558256894036) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 5682272792713718054926) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532435) (lf 1135009369000722437) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860077) (lf 1026943867054456876) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 16845488142) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 972858889278324756) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 837756396002066460) (lf 4228112411) (lf 4228112411)) (node (lf 127008023060679) (lf 1080976068271767604) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 16845684774) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 990883187553255446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598023) (lf 3489890311) (lf 7969822192339821985828) (lf 598023)) (node (lf 12550758563) (lf 1135039055815114780) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 8855401037858544992332) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074417) (lf 1044912086343483404) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140973581) (lf 837765197128482862) (lf 8560145037491505184828) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 95663149137964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 936826793187606542) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 1089620) (lf 5973155865) (lf 5973155865)) (node (lf 516127) (lf 7527109347266800336942) (lf 516127) (lf 516127)) (node (lf 1859747) (lf 124804636344342) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 990883187419037716) (lf 3326241) (lf 3326241))) (node (node (lf 53328528777233) (lf 131948911886364) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047028805) (lf 14362001460) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1044959920871243838) (lf 909421) (lf 909421)) (node (lf 3227993) (lf 828746997589868570) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384593) (lf 1105948) (lf 118758262374436) (lf 1384593)) (node (lf 34637904994319) (lf 837756396002246686) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 8265105228598277226574) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 990888684440387596) (lf 811059) (lf 811059))) (node (node (lf 936845489248256140) (lf 102263641554996) (lf 14765506622) (lf 936845489248256140)) (node (lf 8120639541) (lf 12482723884) (lf 8120639541) (lf 8120639541)) (node (lf 103972048106303450790821912) (lf 8855473106447699329120) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 139104664395965) (lf 103363622961166) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 102265185853586) (lf 1035945571099918422) (lf 102265185853586) (lf 102265185853586)) (node (lf 1597507) (lf 963865983540953134) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 15234973722) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 7231979442191768993812) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 918836583665713180) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 1080989262411497524) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 16846028880) (lf 2056431) (lf 2056431)) (node (lf 3228009) (lf 103364428267546) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3506539) (lf 127553684439066) (lf 90119)) (node (lf 92370051022980) (lf 1026922976333217820) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 1135033558256894004) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 16846094424) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 125353386082332) (lf 6936804525309719674918) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 1026907583170379806) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085573321) (lf 125358150811726) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 101164465455116) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 5637570567) (lf 990906280384790596) (lf 5570207763)) (node (lf 16711622809) (lf 1135009369000722476) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 1022401787203895308) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548160517701820) (lf 108861181181966) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477275) (lf 15301640197) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 117659421818926) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 124806918242336) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3408249) (lf 972878680487821344) (lf 1204363)) (node (lf 2751782949) (lf 123151745450012) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 1116994970223018042) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 6789068428839538032652) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 1026907585385365534) (lf 101166881374256) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 7896134291938117009438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 16912449620) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 108861046964236) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980732527781374738436) (lf 927843786745823290) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 138546787287084) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913244364) (lf 1022398488803180558) (lf 16913244364) (lf 16913244364)) (node (lf 3195149) (lf 7231817312605183361044) (lf 3195149) (lf 3195149))) (node (node (lf 18144022421519) (lf 1117015860944044039) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412634141899923931268) (lf 918836583665713204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1044959919126413348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 828744798566613014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3473791) (lf 1802272) (lf 122887)) (node (lf 15637749925) (lf 1026943867054456860) (lf 15637749925) (lf 15637749925)) (node (lf 5436465223) (lf 9298239979323086733370) (lf 5436465223) (lf 5436465223)) (node (lf 16175194319) (lf 6936669403027247153164) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124972175) (lf 125351036813317) (lf 8560136028093227171896) (lf 113810124972175)) (node (lf 483379) (lf 131951999451166) (lf 483379) (lf 483379)) (node (lf 48934106587159) (lf 131955757547606) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7010438366023221690382) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 1080976069681348684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570745373) (lf 1080990361923141676) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709823844560) (lf 1022413882368851988) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326231) (lf 6789140490831622602772) (lf 3326231) (lf 3326231))) (node (node (lf 87421577519247) (lf 1116979577059786780) (lf 87421577519247) (lf 87421577519247)) (node (lf 7896134315035445444742) (lf 1035941170838618164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388457) (lf 16845766704) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178833) (lf 7674692293861860409366) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014184452) (lf 112159112134684) (lf 7969840206738331500580) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 927828389891768350) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071971074416623758) (lf 136353133035596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132506789224625) (lf 7231862344203410636812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 963865986695086126) (lf 108864268189756) (lf 3288473613)) (node (lf 4228325415) (lf 113254932578348) (lf 4228325415) (lf 4228325415)) (node (lf 9076770979996205891734) (lf 136354743648356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 7010501416418004992014) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563877013) (lf 131950321729620) (lf 14563877013) (lf 14563877013)) (node (lf 105015911243935) (lf 8855274920576303972398) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076771388835266596) (lf 1130512368188047382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 7231952420594004721684) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884619280) (lf 1008901980485435420) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027399367) (lf 1135024762163740724) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 1044959921273897028) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 10335027226) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 846766893925957664) (lf 286731)) (node (lf 125355601207428) (lf 1008918473160097820) (lf 125355601207428) (lf 125355601207428)) (node (lf 59928820162573) (lf 7896125300132025040954) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 2056412) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 86870344433694) (lf 7010609516003201613862) (lf 1812062219)) (node (lf 105015240155279) (lf 102265185058846) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 8412724217184495861838) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 990895281510252556) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 123151745187845) (lf 990906280519008326) (lf 12013707411)) (node (lf 34638710399003) (lf 1008918473160097836) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 1022418279878557708) (lf 136904298930329) (lf 136904298930329)) (node (lf 3416479) (lf 14765113358) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 15435874311) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150548926545760272430) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 124807857881120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211577) (lf 108861583835156) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3219847) (lf 120958896013344) (lf 1597587)) (node (lf 3288670245) (lf 138546787287068) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 9150548933142830039098) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 8925904940) (lf 104465416306736) (lf 79174300680324)) (node (lf 11216124826914795094032) (lf 9298086841542593069086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 1135030259721961556) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 127552744914956) (lf 8389566549) (lf 8389566549))) (node (node (lf 10000416900) (lf 12483338298) (lf 10000416900) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 1135024762163740716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510207007) (lf 124804099473422) (lf 6510207007) (lf 6510207007)) (node (lf 3211535) (lf 738671705165398036) (lf 3211535) (lf 3211535))) (node (node (lf 2214846479) (lf 1117018059967332359) (lf 2214846479) (lf 2214846479)) (node (lf 1630279) (lf 1008908577555300404) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1022413883576811558) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 120956345647126) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 86870344319004) (lf 91270471270436) (lf 1171591)) (node (lf 1400875) (lf 1135030259721961500) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 8855365009061525962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 792710503452639244) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 131948911886341) (lf 8560145035292481929272) (lf 113811198828687)) (node (lf 31339638579221) (lf 8486529181489698734110) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151127) (lf 9298167937122211463254) (lf 5839151127) (lf 5839151127)) (node (lf 1693419988130136120) (lf 7010456380421731205134) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 3825410071) (lf 13825515598) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 927837185984856110) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 1130511268542185492) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440925) (lf 7674584206371291693076) (lf 3440925) (lf 3440925))) (node (node (lf 855771350710796430) (lf 112155286667292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 688180) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1022435875017654328) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293521) (lf 107762206408726) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1384583) (lf 5637373957) (lf 8560145024297365651492) (lf 1384583)) (node (lf 59927477723149) (lf 1008893184392396830) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412365) (lf 8855473095452583051340) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 7010510422517748121612) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219409) (lf 11678048302) (lf 14765490236) (lf 5436219409)) (node (lf 1396149973103820838) (lf 123151745187884) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 53332287348821) (lf 138553901154406) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 91268994875406) (lf 2056379) (lf 2056379))) (node (node (lf 32437673631771) (lf 14362001413) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819308721) (lf 8412634127599762243630) (lf 12819308721) (lf 12819308721)) (node (lf 130307497435301) (lf 16845553686) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440943) (lf 101165002326036) (lf 3440943) (lf 3440943))) (node (node (lf 11208532131) (lf 5637570588) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 16107044916) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164704931299370) (lf 1022435875957178438) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3457381) (lf 990883187821690906) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 855775192826560544) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 113255335444508) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 8855355991966666555450) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501029) (lf 6124958620587021942796) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 927828393717252126) (lf 104464745218086) (lf 13624254603)) (node (lf 105015105904783) (lf 7600977379558972555294) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353737) (lf 1008923970718318676) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 7674701295563557027852) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 126452763508788) (lf 127556637229126) (lf 14161207443)) (node (lf 11584834534455803985946) (lf 963883575726948396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1117012018962432152) (lf 1022425976460066828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799962132) (lf 16643981317) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 55531042086981) (lf 131953073193006) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 127558583386144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 127553281785876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3441021) (lf 972881979022753824) (lf 106501)) (node (lf 7046832169) (lf 1080981565829988380) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 131953878499386) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 81373255860236) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 112159112134700) (lf 108863462883376) (lf 1171471)) (node (lf 16174686383) (lf 1134993975838146590) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610133) (lf 1135032458745249876) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 7969660050658608447502) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 1035930177802911802) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064504349) (lf 16107044908) (lf 33539064504349) (lf 33539064504349)) (node (lf 647199) (lf 1022431474152505358) (lf 647199) (lf 647199)) (node (lf 3326223) (lf 855765297221861396) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1135039056419192944) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 112155823800372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 1044959919260631078) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 6936714444521079078934) (lf 3211591) (lf 3211591)))) (node (node (node (lf 139271) (lf 95666571690012) (lf 6936804524210208047140) (lf 139271)) (node (lf 11745452195) (lf 1080990361923141660) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1135019264605585484) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 936825693675978764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574581174406) (lf 138547391594540) (lf 14765457464) (lf 7600842271574581174406)) (node (lf 33538930286613) (lf 95661001654316) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 9150621006130030886998) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 828740400520101902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972893717) (lf 117656670355540) (lf 5972893717) (lf 5972893717)) (node (lf 4228341791) (lf 1008901980485484590) (lf 4228341791) (lf 4228341791)) (node (lf 1876195) (lf 9932922900) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 6936723450620822208532) (lf 3244321) (lf 3244321))) (node (node (lf 104464276177038) (lf 360476) (lf 104464276177038) (lf 104464276177038)) (node (lf 7047028807) (lf 131948912214068) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 12617277500) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490133) (lf 118757322850326) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384581) (lf 229381) (lf 107763145932836) (lf 1384581)) (node (lf 1433647) (lf 6862972508620426952734) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1080977167783460942) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 6789194529629104635916) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1026916381478387758) (lf 990906279982137406) (lf 11879456909)) (node (lf 1515577) (lf 918836583665713196) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 8486529217773582450784) (lf 66526963769417) (lf 66526963769417)) (node (lf 208915598835772) (lf 8560117990604973473806) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 102815008776331) (lf 1026938369496236039) (lf 102815008776331) (lf 102815008776331)) (node (lf 12752224432) (lf 7896134300734210031662) (lf 12752224432) (lf 12752224432)) (node (lf 8707908163813707907236) (lf 1022421579353014298) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260721) (lf 990895282047123476) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 126450682724380) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 1080987063388209204) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 1044959922079203408) (lf 1941707) (lf 1941707)) (node (lf 3424615) (lf 7231970438291049119770) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 936845484885409824) (lf 1138823)) (node (lf 1035920284480454790) (lf 1035941170838618140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 12482936890) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 78074720927756) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 10604290078) (lf 14765309990) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 8486421095098641645598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855378520966094717072) (lf 15301640276) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 104463000387596) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 136348368306228) (lf 14765719640) (lf 29139004465171)) (node (lf 105016045559979) (lf 123151745450028) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553499295948) (lf 1044959917515800588) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227913) (lf 82473304375316) (lf 3227913) (lf 3227913))) (node (node (lf 18144022454295) (lf 16912539772) (lf 18144022454295) (lf 18144022454295)) (node (lf 112713432342723) (lf 8855446057362144362542) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 1022418281489170468) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 7010456384819777716246) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3359103) (lf 13153894432) (lf 1155205)) (node (lf 12416524455) (lf 15435874332) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 8486511182484352008250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909391) (lf 6124994649384040972300) (lf 909391) (lf 909391))) (node (node (lf 81605370723237347941498886) (lf 360453) (lf 14765391920) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 9298122870339612098590) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1117024657037197396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 138555110105316) (lf 675618011578810382) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 711652314142883974) (lf 1135009369605242938) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860061) (lf 1035951066443415596) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 1022399588717477908) (lf 6510223393) (lf 6510223393)) (node (lf 3162391) (lf 120956211429396) (lf 3162391) (lf 3162391))) (node (node (lf 34636696838159) (lf 10603446300) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393151171) (lf 1135019264605519924) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915977) (lf 124809335144496) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375437) (lf 91269531746326) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 9060122652) (lf 101166076067876) (lf 204817)) (node (lf 12550758539) (lf 1135043453861691420) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656582) (lf 123158993305676) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507191877809) (lf 9395503116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 918829986595848197) (lf 104466221613116) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 11677319212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 136354475212896) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 972855590743441422) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893333) (lf 688135) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 837765193840148526) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 91269397528596) (lf 3195173) (lf 3195173))) (node (node (lf 10625473221738958618640) (lf 136347495268380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5973352521) (lf 1008923970718318644) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 15235268670) (lf 893027) (lf 893027)) (node (lf 3277145) (lf 846761396367786010) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646737) (lf 123151744991237) (lf 14765293604) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 918821190502875166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 8412679181188222074958) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 96766418878476) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 112155286732805) (lf 127556100358206) (lf 1204243)) (node (lf 8120639529) (lf 1008908577555300396) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297584074776) (lf 9298240000213807661152) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104127525053) (lf 8560145012202737745934) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102265185853578) (lf 1117010363385823239) (lf 102265185853578) (lf 102265185853578)) (node (lf 4765294659) (lf 11677630510) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 16845586458) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 7969849205141493235732) (lf 3424565) (lf 3424565))) (node (node (lf 55528894308389) (lf 927843783054671900) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 1117018059967332404) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 124809335472216) (lf 1958091) (lf 1958091)) (node (lf 3309929) (lf 104463939911706) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p33230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37f46fa84491a79252e34b805100aa1a34273894b1c0e13346fa48e180a235ba150c8cd243a34ac346868511c21b9433382a122d137360f088e9a4361d0a150ce071b8e1a5c34686090bfa0144027805300aa35bc69e8dbd054237d4273827b099a23a26b0cd61024e36ce3ed8739905e1ce26b3c33915fd35861ed85009abf24e438e4d338eae07a2470c8e11a57126424a92148e6b0abc05d87790fc61cd2470c6df0cce173c30485fd2472143c2448505245e45fc028804f00a60a846998d5f1ac234ac6b3827b08a223826afcd331abe13444b94d5f85d63732699c053009e01446998d5f1b661344228894aa473485424192392483014c0288dd3247f35bc91ec2eb1b7948ee0808136a473021c2859237a46a32142998cc2a46b14ac2968c7aa46709dc157523182c604fa8c9c1df0e4f464c393522f8a1e48b624c8086a4572114914c82b0f11489e35a881b9056206c340477d906a1df2912c8230fb9488e3a9872d905a1cb2910c1e1243f1f7490dc8230ead384e6658533191926d68fb879c927320bc39348cd9602487434a868d0bfa1a1433586690dc6486c12480fb119a24e4043812b00aa164c90f89b4919b233449cc043008a384c6d685611bd5246619e8339115d233607d86850d1a1b8c124921b0d2a17f437780870256008c02a859306e20dbc910921f12722464466820106720d4c830521f9c2636f42bf8df49603487434a868d0bfa1a1490f8b010b8619ac33485730dc615d412480fb008a021c01192218492081a90ec68d0bfa1a142e68669241f0fcc3704b01a41e1bbc6748ddb243a2c045d8521d86724874600521fa41e1a3437786852436170c6ed83070dca374c0b38d5b05ae30045d8921d867a2bc290dc68d0d0a1b840b486e296030d0c58052198e4e20bc3a052178a8a148a90ac51f1c1d262e4c58989010d484e3e984bca42344cc3c3520f8dde0d32906c7dd10461f2a905c3710cd5482602782a68ec3208c3b0520781ea021a0bfc169010d05f60bf802702f9481628284e4a4070aec15c8086a403094c19e8316a3ff192415151fd81f6021a8fdc7a70f4147e63c591f7902a1fe28fac353234947ce8ab8830a3e31964154829ea29f1bbc8a7470586961c128f7c0f301a547b609a82f4a3d70ec42c051e9813205ea8a7d14f06511c0e3128702a2a718840529152a3cf02941cb8416a28f120c23147058dde1c14383868b228d1d264168748a3cb1d64390c72100cd1e4641187908f2b1f8c3ca51e38b16175a38cc7190ec947863138668a3bf19243374805900a17ba5ecc649053d20ce3578bd88e1f1c3c41951dd8dde09641b0832ca3b7096430647e5819e119238ac7150fc94766089817a8a2b044c0a345118a22020c28a51bd8696148a274c6ef2379138e274869109c5475e320835b0e15475620284030065474e37991d18e26473e31c870aa39b15542c251cb8ab2192c1e286c50b314726120823b0ae9471e2ac855d0439200e38c88010bdd1db62f7827f100620d43b651c58df617bc41888411001470e20083ff00654706017817aa37f156c2ae8032a37b0d8c19847c3902a1f0a8ddc51d0c5a1c1a8dcc61508e20fec0528414a36f1c648dac83f0e1546ce32c91b1906620d440751af8ba620328d6c6330e1546ae2ab86bd0c5215d28d4d03d0f333e140c78e9e8ee7033c12c836705451c4e8d0883e889f15543cc879d0e1e1c4c3b687f5100a0a0c2c2844f0bdd1c5e38b87728edf1dbc3fbc82b0fed469e12882ad04fd449e89385eea33b467413f51a5858e0c4a18dc255058e0c6a8d1c5fb0be21af42ba51a1908220c28cfc8150ee146763b88815108d466e10d864d043d1c864058720a3330e0c1e44209808608ec104519780a608f4145821aa32b1ce48c9c82f0ea9044607281de821f044408786a0a3231a4c34f84e0a31f01040b28086a303162c1f59180a31b15642c6860c841307bc104518b80aa0e241fe83c6a313192c8c3c3fd0c19460602991808257014c11f8086801f04340954001801e00041188202a30b04348c1c1650255460610f8031079545fe02a83eb010d45f68248655208545ee1b79022815f00fc057475f905e1d7a8bac05322e945e611d805303de087a8bbc28b22e545d610f801d010d45ce029823d0441001e00880070002019c1d9871b0f6b20b43da5171891a021a8b7c71922db20c437d471184020d04388516b8dda18a435e8702a2d30c141838086a2cf0fd404351658d5e12a42efc5df0df620c438c8797102e0c4c2f586808bbf177c2f186810626458e40d882b0f354586085812e8e230e5c35980a50aa6159c3f6871122bf1d9c3e0915da26217b420b515b80f6144a403c7c50bde1c5440351598c9e11a28abc8410f2d4556163831b094344d4385449b893601fc250515388de45461fd8414a29f1a2c381514d877e00ca898c621226144ae2a986b50c3644aa8a5c12309794526377834b06c61c0c8a3c5f9065145160e9828f03a1450e2ab8572a2831d0c4118730a27f0d5c0b7833b04a60c5a89ec3410402048c7a4513b87de1b8289cc6ed0e0944de358861f06861bd289ac843226720d43cc5131814a09d2897c2c3062544b63768702a25708042b347c78e5a20b43e351298bde210c893c835100544961c183e50d760ea22e9c841107d17462e880850ba5) (ReplayFast.packedGroup 6 0x113635685530c3e192447d8937111e080431c80cf24b2249c42087f31002160422685ee8ff31ab430f88cd0b720adc324866f069e0d943fc888f912a223c2448537124d223e44a85311265113e30f86ad089e1fe63fc8917109f18e48d047f984a608041618d4f24b1113e021844f11f51dc603c807700e601d403488cd0b7216144ce88af119622cc358835323a201142b992491191161615b864904b20d848ba829e875f22ac1a888b2826b155431e884e80d3267409a80450ae620fc03488db122623ec30b86ad0b0901a64ce8135107e01142b986b1075e187c03488f7126a16161aa879680d3267409a883f00d20ebc100877111ba0d4c2c2477186b6010c227c20120e10ebe455835b075d01a64ce8135107e01142b98069003a01dc1a7821b1f661fe446d891311f6245c2a9861704aa0b1c18982130c7a1e7422788150ee2240a3fcc06900ee00744ce8135107e086c7d9834f008a15cc447861f112223dc49a89a904a244bc2aa82130c7a1e74227881512a61dc63b887f90c8e09fc92b85829123267409a883f111e187c16086b1069e224446e8253243522464ce8135107e223c00e861f0d6201a403b821b069e48741008fb300863e1c49b488f869e0ebe09a83ae909f084c2c1483f923223ec1a188b28f2f19048d047198e321e5a1d7c6b1008a15cc45588b3075e23223c4c68909aa1b9237dc841107e473a1d7d12f0c2e45ba09ac06900ee007410d8fb3008600fc0228573026a0ebc37d834311b6245c1ad8213209609b473746fb8082010c45588af11960d6c109904b05b63d621d7c06900ee007410d803f008601141d786fb11b6244c48b864104a20d6c2a982132126412c737856104d2160c3b7c76f04fd1bee0348077003a086c020803f00861bec47b89a906b6084c825908f1cde3d6413482d921060dc484446fb8c3e080416086b100d201dc00e821b0086161437d82dd05ce413a37dc7850f4e20f437d43af808622ac45788c9119619041ad86b10c2e084c1d7904a8b0b010c838413580d201dc00e807504363ecc021803f00e6006c00c836301a204fc09a85850686236c449891704263b941368e3f0382385a2c2c01900e601a40688041008622ac457888f1196084c82782db1d6a3c5c0d38f30826b01142b98077003a01a410d8fb306c60d3c09a88f71226232445389a904a20b0410991370c8220e441b881510561dc43c4828303820bd209ac077003a01a403a804304363ecc1b1801b027e006403980d1069e185c3568585026a236c44989170c82084c772884f102a20e437a484f84a2154c01f80450ee21fe413f858304d215847384135803201cc034836301a2010c1608201109e3b9445488f911221b0c4bd81351f6e3b041b6827b1f69224635686170aa622444798841102e1a04253853511c9224635685530d1225944488841102e1a0425488e58a6225ec90289a091530b04020803f0086084c45486c311ce04d471e8f15236a3e92454c6ad0c2e154c47288f31082205c34084a70a6a22a2479c5530fd21dec2b282dd0b360bdc37148e58d5a154c34488e51122210440b8681095222a629888e7240a23ca448c6ad0c2e45b2427c363008200fc02188911152084c7a28e612012063c42745858d5a185c00c807300d203441a78fb3008622ac457888f119619041098ee5075f1bd41608553107220dc40a882b0ff21e242c2858305de0ebc2cd856105b2356a92dc6ad2493185c37a4fb38ab24922772cfb31dca069c80452598aa61fa43b2856504e2495e2cd82a90cd549563c08769902a1da2929d0691ef60b648645251831235c2927c6470912119a926c63d0426113a897c255225d492e7a181891cbd49262dc86c11601491e154827ea48b3d0c921ce5f03123f9a920c647091219ba91ec5b924731914335522f840241528dac18f10a9468637a91a1236939467238e5103123f7a723c183031e391a90ec2550586486e189916fa2de1e5a6b0c4b51ac1460e16686a0a2c709541a88312a19721248e74f8b85ba1fbe3f788150f013e1e109904e9eb71fb441587669c0f18043374dfda33e1e726facf7d05b2432a6f5d1630d01374e1138db69abf357c0334dad8c8e12243344da3824622326adc041008a3d6c7c3857f1f15353e420879706252c06322859291c31b0c28286e0919b192415b866a8ae7155c35d85c30ae50a8615088cd11c2199c460803f00862c0268ac8150fdd2c066e38dad04d23492470c2a1007e0114466859b1602181c21d899d12ba250c3568617008200fc02180450aa60e5c2b18d151a9e368c3f6882b106e1bec13682db115d1c7e3ac81e68b0318e42c0469583ce1f3440587588d0b208c38f80668a031f440f087a50eb90a8690d921d119a173c2fe82a10cde2c0447085b90abe1a6434a86090ca6140436f82bb010e058c15b820f0d0a45cc0fd47dd8fda20ac41b46859ade374c10e923c8a0337f4342868d1b3603b436386e51c0e0f7c0ad854108fa1f2c41187dd0a0213fc2618df5079600bc1c18deb096a460c6ad4df5899237d290fc161010d486e22188cd054223842fe866f243a1a3434282bb240645a4372850b0a1e48da90ac4d903ad34ae0f3921f09fd20b63ec873f905a1cfa4a5c50f010d23862fe8607009e015423192410dbe2384695894a903320d440c86809a57)) (q (ReplayFast.packedGroup 6 0x20c28f2d1e503bd4a8e04280810a354a861608bb2a53f0b1c18a529d82c6051294dd29b18160cdc623529b868a0cfc5d952998f0a1a0294bc23f04414a5603d84a4a52705bc18a5291864205f2947c07b0a354a3631583a8a517193c30642cf8faa1fb440d84bd059e1b3a944c8430e1e1bca943c6170d5a1bca06cc09b01b14a1604a80aea4f31b0493c5283878a117a940c5b70dc149fe3508387074949f61b09204a4f700a416652798b6e49ce2c885970be2193478b9273043549de0f98206a4eb048c1a284bf0dea1f5c41d527383de15d2938c383078d49be28e918484b7067c7e640c384b6030c151526d8482086a935c1f7043549a61a286f4a1131abc844526787321e9403352658c521af4380526387d20fac37052618fce20921d1c62b0746450a92fc259054d46663149198a4bb026406852598d72391c1fb86e49f6f0fec7db5257822649260b0813ea477122c2a65231849a175212bc2a3054a095c10f521d82ca04b2902c259065147be100881ca3a3412482286c92051472638e8779055d20ae30c882aa38f12048e2c51d0a9546ee30f86f4a36b08e41158812a34f0e5c885519b8e7e1c328ccc6bd228520be36180810a161ba441786e4a30b18b4380518181323e1a8b7c09901a545b624083fd08bd458615a82b3010d45562b1912589721f5c3f850cb8a421c02844c61d0de540e612a9038a1070d2c8b55039867e1bd48f98316a01318b48964fb784aa0cfc8e24fb59dc606a47654e478d721b8a70bc24b0ba926861e4802f027d23ce35484f30d95210638e8779056120d627184e1095a04fa417c6bb0ba920ae1cb85629053092c2ec482381e6035a410c251100911862ff8460903f0e0c1e5481d8d6a23ca39ac0e10e69205e0278e16902b0d4c8aa48138aaa26823c4c6910f11202e0c88e468ffb012491d45818aaa16023f9c637234d0c6e1a8831a8ac7154c2b1412580720492102c03b0409080e01d8202873700f41cd4399807a0e621cec03d073902ae01b80aa814f00dc05340a9806e02a2056c037015904de02481368177011c05d40bf808e02fa05ec0470179030602380c0842b012c10a4129807204a2093c039024d0ed602683b4876f01341db43b3809a0eca1dcc04d0771160e2aa85828fd720d43f5472390821c8a3f3c8410fe5005e40580168f5f202c3d7477790161dda399c80b0e651f3640587cc8f77202c3dd47b990461ff23d6c8230f591d0e41187428e77208c39d47a790461ee23c6c7a70f191e163d387848ed71e9c3b547d78fce1f5a3e2c7e70f891d463f38750900b205440247ff902a204a3f6c82b10511dfe415877e8fab20ac3ea47b390561fb23d2c7a50f651f863d287e08fa31e943e847bd8f4a1ef23f1c7e30ffd1de63f187788ec71f8c3b147ab905e1eaa340c8210d01202640f86808e4b20743404723902e1a022f7c8090bdd019e39280668e3b1c8c033471b8e3a019a386c71b00cd005e38680168acb154c2b245678aa6159a388c6210e21254e02a8952926f013c49b48a78ab6229a7d2c05124613e1e02791ee96031564580483f890620fa226c62708990a8637682a08e071bb43814f4580a6466a798c0f7015d3c5e2ab91c89e2b01548cc47738c9e1dca28ac0510a293b9637691ba9d8301048c24eb584824602007c041001d39c604980ae8437014c10d421d80a6087210fc053043d088e0298222879701541e543c980aa0f221e3c055078d0f3602a83cc8443014c11043318dde0cc2059c03f016507ee2ae81fa871b156c1c6412f808204ba06ac04f01a9036602780d88b3315642cc4e6f808245820a0c0510281050e0288142828f01440a3414580a2051206bc04f01ad034602780d081a7013c06940b1807e02c205ac03f016904b6020812c827f014409f4131808204c22bac5570ae915e62ab85788b2f15642cb45958ab216522c9c5590b2516462ac8590840f010c103420f8086083a105c04304150836021820c874f01141d343a5808a0e921d5c04507550ea602283a8875b01141d643298dde0ca2195c6ef06550cb6377832c865f1bbc19745778aae15da2bdc5570af51c2637687088e0f1bb438347018dda1c024bdc04f12f515ce31185729cc3014c8e34e3f808a449271ec26b04ce39aa70bc0d101360274306438b8796156c1c586a09ac338ec78981891f31356e25584ad0065353e81990eb0a8243b2648c157007a35824d0c6390b0525ee07a8453126d254e1c483c892971a1c34786e0926f027406949338a6a320a493c6bb0b861b8248cc61b040209c247ccce10a622b2a47bc05509c5239e043917f009e119a472cf0104f6425a46ec8dd0a5a14ac64148dd992214cc66748db9fe6061473f48cb9ede060c7fa46eb8d86139434486e48dd31ba434186ea91533a6c7c0818f2071229e1f483ef07192256286894a9123060c0c78e4a911f058c0b086e4909f143c2a6483f8c8e0ff423248018a16138a3fccfe51f5e06cc7704585803e00840bd444d8c8e120c337406980f201dc0398075133a01a446685b90b0a20fc22647a184a61dc61a991f5089f1e843d390ca889b01e403b807300ea01a446685b90b0a267402285730ee2187c2268935122626a43588353109d1136039807700ea23342dc807922ea0adc324866f0b0a166c3fc82a5053e093c2268353089d) (ReplayFast.packedGroup 6 0x26bc4b549218b1e3c340268f0700963bbc75a8f111242050c0af81611d763be437486c912d625fc25a84ef1e063c3c4d38383074a109c2a6492180b60134783802f005a042c1e58ebb122a15c602d804b1dde4da477c86c912d6248425a82d91e063ba42b883a8922b0134783804b1dde16343418e3f0d764fa47818ee9096a15844b1458f809a3c1c0258eef1d6a3c4402d816307d2050c28b810b1c7e1b7435d8ebb1e063be41048ee905b2158448a405b80963bbc0268f071a7a34ec02d816309b20fa40a1802f26e6163c1e5405b80b63b8a4aac4dd09be1a8202dc04b1dde01347838d3d1a76016c26e84df0d424dcc0fb8955043e088c040823d047e04fc9fbc36506f125560268f0709863c3429e804b1dde0f142c593ef1e2225544d7c6c926d23be24bbc7550e7204924aac05700b2017427f8955244a14dc2d8405b9e1a012c777804d1e0e25dc2be858b0b1e4fbc02d8f108b631d5c0f3405b9a7634f49b9853d00963bbc0268f0700ae016402e805b26d23be4364896b0286051c041815f033a3aec0f384b50eae3c0c3dc83830b62157c1d449779e1a012c777804d1e0e207c78193f722f23ad477485791e2215844b1897709e226ba9fbceb527ee058437453f782863ad401693f58dd24fce11f821ea7e3042c0af8142a7df162c2c786e0a7db07bc10353eb847a092c2cb53e9841608241238592a7cf0b2412e8328a4db16649368590a7cb15ec1239142a7c7059c00753918d4e4e429f0c0fb06ed4f7e07b80fb08752e0e56e8b8304022d429eec6650cbe18320ecc051009e07629edc5270a954f661fe848325054f5e122820ea7ab13ac0b1851aa7a719142dc86688ce7480c338c6730be219c29e8c627092219a28f5c55523d54f3e35c8702a79b0f1496893cd09d616647d28241005a086a9e6c3c50d8a1382699c6851a654f2e2d386caa793024c19651898ab246229e3c8450fda1b2a9e2d38f0ac94f0e9c786caa7834e9c3f453bf8e1617a418953bd8efe1fb440d82df09621b3a9ddc6cd0fda20429dcc6c50b214ede2da86450cd14ed6283854ca7670bdc1bc53b1891215329d7c46b275b13b42a647f18ac610443e2c7c50fe144ee1d683f122754eae123820ea7530fc41d653a785821c8a9d2d21d0dc94e8e1f883a6a74316dc373539f85ee13b4372539d84a60c4a9cdc25313914e662cd82a90cb14e5e30986f8a7174e2c42353958fd6203a98cd31910894e4e2d38565271e1b329c8c5a70ac54e3e3f58826a71b16742b1538b8ffe19629c4c6130de54e1e30986b10de54e168d786568ff71abc379478d826a084c3fd878d05e949ae2e0926b0b314e0e9be8fa4a703173c0348086a6ff126c25280f508d14df608a811726f71b6436986a0827300b4013813926094de606f81a103bd4bbe1e583c723164bba9bbc1610dba1b5c9bac14326e7045c08a86a0a6e3024407880ae8e6f1ef439b536f8432193414f536d82c613640a044418be217fc21d4439888217dc21c450181da140423d536b8592097419742158afe08529b4c161047e0c228c3c3a9074a18ac8c352b78a22146c04092b70bb14d9e2fc860b08794d96016802903014d8e0c781268f4b040c0c181268e57151433744678f7a1d1a230c46108cd0e661cc87a50e554d860f8860ca6bf42dc2288ef2a6bb03ec252535b885a12929acc0f909454d5e12586e8a6ab17c42ff843ca6a7021403e84a2a6a316741cd534f82263e928d9c61323654d3629f90baa6970f5c3425349883e10bc3065347849a0fdc36f85daa68b115c06a53438232024c1918180a6830e0c1d2533f82321a8299ec101024d4cee2a28512a67308ec10d53378ada176a99ac4d902854cce2618512a6631b7c184532f8a0a050a996c09301614cae1c1881f0b6e0ea2994c08b017a02a449c872ea5e304949788136817f022c05f474b821205cc09b87430e954c9e2b583a8a64b024407880d2a64719f4990c70b263f44d4189514d9ab64c14270813d22994c76121820aa36746cc379531b8ada0eb298cc7ed0d994c5e2958cd8a62b177438553139bd644ba988c6cf0e462092987c7dd0ac54c3607080df203d4c2e04780bca61303b40718ed4a1630f7c1ec90b0a60f00e401e803b1e9936d66f78db50afe38023f1c71d0fc616ca982cd5b09c949d63589274a6070954140481f87ca207a980c7ed10894bfe0f68202a5fb0d1c97dc61f0df14be60b381308e271c4c37c52f785960cba97ac7130ded4bce2778123095212f2978c7390e814bbe325860ca5db024c0bd52eb81e202d20d9c1b31db54ba637f860ca5cf17e419752e582460b7a971c3310596051a970c2330e414b7e35286f6a5bb0d1c8ddc6af23754b0e30c92c2a5b719045cf52d997ee33e41008b40a5af044c0a052d583fa0e3c2bd52d380f604b2968c64b0d8a0f142c852cf87ee176a966c2010d6a1592965c2c110354b2635786f6a58f1ae437252c584020b72961c3970acd4b0619186a0a3db084c8f652bfa3aa183295ec3fd2507192c94152798d7649e25d2c64117494aee35286f2a4d31ac493452b98dee0d1c59b52b78d8a166295ac2c10d624aba950c2c725414ace30f834704e14ac60af813ea3f347e417752af8aaa206a410c64310414ab612f832ca557166c2c952a9868a1ac437b52a78f461cec09252a58e46))) (q (q (ReplayFast.packedGroup 6 0x4ce2a6fc3831bed537607a849ca9b7191c1fe94d98c4e1832908c2c705ea484418954d78c4e0ff441f828929ab03cc40b441187f61042a69d1b10cb54a9635c926ea4d349a416092a48f13138c361878909c153462ad85590d361a3c27094cf87ce0f22152c0df0b610a7615286010539533631b82808e1318a438454cb8b721ba2946d28d0879532641c8d150acd4e36308938ca3ff0adc8ff54c78d221a24370547587b20dfc2239474a67b052c99e47c9a8ca111c3e454c58e421f7c27f54c3874a523c1c2845ea67f046c99f54c18116037405454bf86fe521aa5ec447290d52ee01e83d90e4152e6047814d033e1d2aa5bc0210036059c1f98086a833506405454b58a82079aa59c3e9010d5136047944ca8c7061401b80ed029a518a6d9c3e708ae0f1a27ec40708f5049e0938db309f952c61dc87bd00cd52be39094ad8eb20782a15c0f9285552ae0c1819f03c1357e0c4808d01d2357ca4454a985b20c0a9b1c08b031e018c49c873901520e4c9b154a788ce0edaa52c589043a19242ec54a3804e02ba998c169266152862c5821e92ef25dc0f0549fa826527647481e6a9370624a35549987e20ea2a4bc3eb0795525621880b0a92705a436f83f70a2d5246092919503bd523e1c183e507495236214849ca9170fbc289548981d21034054546b811a02a23e4c7cb0f921e9c49c946b290f0f4c1d94dcd829a067c6e68136a90b093404354838bee11a2a40c08b01ba02f2a3fc5c328fb188c335547b8226050aa3cc40d031e2832a3bc1c725ad51d626883b2a8e7042c0e68140a8e3042c2b5546f849a0deaa36c3d908f551ae00880a8a69701349a554698036008404354678032007c043546587a6111c23d54638092067c8f25461801a02a2a2fc4310749517636186c10795516e026837f24cd51660d59412a8af122c44a54558c96164a3d2c1530f49514e04a80970c19514622581af017908ee11d93eca89f1d5c0ef544d889202f2a18c0392861512e1bf857f076951260e5925ca5af058c96b5447870e0eaaa22c6231b59117622d845d0c190a2614482930c19510e2668136a88303e420f8097016150fe08182d9024950f604080830b16176299bc3f1266d50ee01580d4a873059c096515b80fe456aa1bc22703da0812a1ac24d048a15d2002c7bb0e4200141d9526381d6498aa19c42b0cc2127a8b3c1e1232a049a700c0fb22cd37de1f684270749379e04780ba9017202c71081871c5135d66ba8193030e341a6f1c5650fd61fd26e4c53d1c01367e04c91be9a8b35146cf8dc905b635226e9cd4302ae364a658c5a3196102b620680e901592ffe16b815502492fee2ab855917f62ffc2d18bfc9b4f378c6f383d91bed36766ce8dd31b4d354e0ad81531aa550c6390873d024d50be078809101a135d66ba81851a21368639086c90f260c0a6a5c5570aba4c72604c1670a3530166048c049a8b36846a582d51a89368616b82d91b4150b607a8091285710b40584d9d846608b46ce4de387c20f746f15429a85206440c38d40a853352c0c18d749a3350a438d4cfd81ca03b468c4a4d99fa2932a14c739025136de6db8d11031e352a6dbc1911b6d509e00f806b01615086347869b09c217ec301845f1a8636446c78d931b1a5082698c04b008e34c26e0c09101a936de0c98d029b5f36bc6e082291b6d36be11b822d1b5d35e60b483e90a35324e3a2813698ef36440c18d78989f324c627839718ed50960c181031921508e402879d0631296670885570ab22962a10c447099231c20cbc19719771d443cf4cb5996a167465d541f826e20b427d5409821a04ba52cca59281250762d185a714a130262ce8c08a8371cb405d54198e4e0782a0bc5570aba25aa67ec5570ab229242cf8a4699f333e467b85a719f933e62cf85a319f150568ab877a8e6b012c13d8734a827053409b5411809a01246b2540f81d62102a06c68f0d361392a05ce111c0a1b246e854098aae156452b859f14a5501e0638464a2ab18641cb9154a80b37a425a8e049b1b363425a8d92a807155c2ad83a8a80324e4053485790b6217c043485590aa215c04353ff9c0a37ec2a08d98a7fb109c9fdc3ed074d296e2b08cb494b3155c2ac8a5594aa296c2ce8a58a7f3059409842c5858a27ba9f4c3ed01f210a42524315908644cc18a535b9a3a063c6aa533581f24d6a931c6850b61483e07c849ca3c71a3c34383f5241d26be347868724c5269e2998aaa92ff14dc63e496b848a082a4b1c6b50ac20b72162cd871b020b646a1411f823e0b1416f49218aae156404180810ba924561fa8667120f03ec25147098d7a1c223d7cc290a5630c21cec3eb0739002e024800b1d95163e2f885f9054515c60fb82cc8ad7058c99a405b805e050a02cc16309b20fa428b400b80b60134783858f09b23c3402c8e6f1d76002c7818e3f070601742b585711e21002e7378ebb009a3c1c2c784d91e1a130c02d804b1dde12d448387af0016157c1048ee90ac20b647888ef90db64da23d7c53d1dc50e7612091e280bb0e0c1d44059809a3c1c2c784d91e1a130c0258eef077a0fac1f383e522f23c447858f031dd214ec2b0800b096a39bc75d400b8016016402e84fb073a1ebc3ef458f80b6012c777804d1e0e3ad4788858f1e1a2484041808507ca050c781802d0216087c75d8915096a) (ReplayFast.packedGroup 6 0x17962f585e4abef048c7ca4c85958214dc64255f583ae074c04c80d4abe7148c87e55f19dfa06bc81952f5a5ea1c2a8edc64923b557be87690e3096a3dea055c08b01ba02aaaf6c3ef0a3557ae1f584e2abd3139427184ab0791579e6e081d0a9af535c22655e5889a0a3c41f55e382462812af0c1231ef5577e09190d72bbb4fe47ca55dba08e3e540c78eaca5974b2c5d755d99dfa07047e455d7864a1832a9fc4832a7d575631384832af1574e24195d187fa10eaae7c4210c195626a739588ab9b06547214b47878649b25a2cb450b3e2d1aac2d50f07ee5612abfc3ef0759201e4038410a7871af4314857aa06f1aa4ac685a727853dfe02280430af53a66254957e92ef060c4bb4b019d3240dc0c78f7e907b084458047858f0a20f2ae5d37108c557261639164a98b0f8ca6255c78d5e12a495755c58bd619f4189532f8a1e4cbaae1c6bb2a8957061f08684ab7f193c23255bd87b65312addc4812add56e63608590ab6f0d9caa355b587f620127dbc61d0c863eda9c8c6cb095e4e42ad9c05300aa1662ad8c085043956be16093bcab5b084c3f955ab8c62168c2c155a9817a569e91181e0a8330234072818528315696315914292ef040c0a98976ab4700e401e84beab431f2c3d6839aab3f168c366559d8c6a1962acdc10f025d566601780312305565e30d8562ab2b12e4404c7d71011564e2aa863b1009564631d8802ab1f00c41d09544aabb1aa4aae558d872e4e42816d02d031e3dcaac5c0270259562699f8180ab0f020cac2c0810bb54e4e10093929ec33d84ab68e28a72b4e449ca8656ab070e3c25f5581a33e1ffc13f865904224aaaabfc4f109794ef635493bcaafb0fbc1d2557b87e20e92abcc3fd087955ce1cb9572aaef029431082729fbb03dc0584f779eee3a3c0c7902e9f5f18844024ee1832a40ba76bcee103823eba762cec51f4e070476b4ec5835606bc76244339fba06dc7d34423884610cc306557588d61ffc32d53938c224e4a71ac191032638d2ab9c6110b4e4e449ca8658aae31c8c3f4556f87fa1f92ab6c0f7016955ae2f885ff086d55a631b8658aacf16dcab2c6c10b25558eaa2954b0749470601591c0870b0e141d2556180ce1f4423d555f8d7616dc93c85750af20f941c1862b0749557627886ce878701541e18032aab708fc10e480d81f239c23f3c7e7101955660b18140aaaf014402781d6aaab08ec2bd5553a3223e9427551a38d7a18a4aa588292a1a468aaa8c2c92a420cc2aa7c099053955362ec8574a7cb4f942ec9142a94b08eca5291a2aa97551404283f1040e15d2aa4c61504e5551e06781d4aa8b15ec9f28206aa87189c32383fd107e117c9b8805d08751f9632787e4aa8309641b38330aa7f0ff4313883f26e210f2a9ece931ffa54ee04980b2aa730954163878b84260bbc13f919f0f1554de838826d1d3d54d60b08140a733193414f93990b2554ce0638460aa63042c0a0552f855219c2a96c13303a145c62499170aa570cfc19e89d2aa5354849b553198b4e4c648d6476f84261dbca8e538b8c6618448d685a72715549e3128b24a3f3084c8fc95258b3e04d2a91c6b50b4e545aa90c029005a05ea9ddc37706ea0aa417b93bb0cb14e3e30d86b50b4e545c9c792cca79302941a08e64812b02cc04a93c8aa3f169ca8f4de38c2216746f1951caa3f0d6ca8b9301a60246b23b5c34304a20ab489b89190ed620f2916c497245954762ce8134a5270b0c19b9292a73b0d941bb474d85860cd49ce4017802e1d340b94cb18b4e32c2a8bc2fd0d994ade1fb92b6a70317349c055158c265452a88c61323410a960d682a4a6c7054c9b1516782a6459a3e4c0e90f91049e0ab8126a8b70f44a2d4005809a0012935c69324d54dde2ac9376871701541c554ab8c56544248ac3e7122937360848dcca6f30534a55413980ea04e29a0c15926f14ac608592b0a6470fb49a045e58bca4c8a417c083105d54261639516aa070f54a8154fd849653f2a76c15529d950fe0aa943ea89b038ca26545181c65142a25c3dd2895529612094a4a8870544a21543387ea50ca994c0dd265108561168214a6570fc499554a182c654222c5c3eb0b1551ce0af9472a66f091c99b5331849a4cc2a2fc2412941506e1f7945ea5ff089c97f53918c224e428f5c63b23d54ede31193b6a64f0fc499340bf81ba02fa986c0e326194c2607793088ffb052c3fe477581c20abca0d87748017011c005405d87ca01726e0c0f11b81546e1f79402a4e30f9493842a18bea0a8278ac3e51e29546632780cf054d12861a984a123e9545e1298353062544a62aa9129239d5456944870a874717141d15513a91e1642a88c5b5276e109c8a145dd8bba178c990550f87ee146a0bfc24902fd54361218206aa17092c2ed550989b6050aa83c0f9016954161f98516a2df071c8b755038992111c1d945978d8a165aa80c04902a21a12a7fc6bb0ae953f633182bc8b17162c1e454fb8bee1192a7cc50509c54c6e1f8931aa9ef057434254f5a94604b2a79c0f71ce153c6079925c8f8f0374045844b0a7e51443e3847aa9df18043058468a9c31c9c0884915922a0f14a7054ed85b204a2a75c0f9085a4cb2a5bc167296e04b2a74c7770eb138061258e00a9cf028404f860ca9cb09ec4e454e381f6092c33382bca9c3199c414533983de)) (q (ReplayFast.packedGroup 6 0x1ecad54b3f86822cf612882ad2aed1df63f686a90aa61df2595c2550676029415683130e32552258dd5f304a60294310879d0f861da4abb9131055207f4337857b08d60e3c20c4a6fabe6094ca97879c93cf0ff46ef49a78d52598241ec61724351df69c8881a83c7577c3be834b22d620f40f1834f14de279a41ed5df0efa0d2c0f183632a520d841a78a3b17d20b040918cd90aa6484c16082fd041a2c6c4d3883d1656191caa54b1b8682585410093f920ad29be1608be893cf578c3be89e702460bf40f18361069e1aa4b2c88450efe0b7c1a0951293cf078c1a79361058227ca4d3ca6f0a6e2c6a41ecb3f16791df6aef81e30efa30c416389a706ca20f4b0e8be8907b078c1a789e726c220f49904bdf8c9a4ee24d3c1e3069e1aa461882c714762fa417e833702460b7c3bd915725262b0241ec33322d51df60f1834f0d521b1c4d38365187e475c42287ed0efa1444661883d17be13c4701954f25951df6aef81e3134e0d9461f91d7108a1fb49148a3b0efa0b1c990833717d11df63548baf2c8a1df261fcb6313ce58745ab483d946627cc17e955c8efb078c1a78b63175e1df417e82c1187e20f417749a7abbe1bb40f1834f06d232144d385212c4249941998be90bca30f6502962d18792f7e5ef961d185517a62ee85e8ac370bf4b01c123066e0b7aaa7c255058e1aa4254881b0f360c6c189818b242517a68d085e92435553632394d6aa971b14b0154a582760c229cac6452c35468e19a85e49d33169c9ca4b9d8efe0b72570c6a91d311c2603d82bc83c7577c0f1834b2c921b1c5708b9d0e122cc45f48a3b17220d04091835b1ee11c261a593e70e121bbc12c91dd24fa0b2c29086290d7a5514aa585570842183432691a3294a553caa64b9d83c6598c570c34b27ce1894381916b229e1a2c106825f04b20caca048ae106b6437c8388f8505b62bbca9b82671e6242ba570cb5715c22e744f281232c55598e66c8be919ba4e3c598439f891e0e7c21b566185fa0b041a292e4acbf174c8eb565d877e0e32b2dc84323ad577e2918a3b17d20bf4aef5659a3ae46b45cf554d8c563dfcaa6958f00de00cab23c1231f0958961348eaca4e7011401f843e907b1b1441e41e5a286523c93941e39862078c19985e517d1078e0f1916b03c9587619b85e483cb30c416381e506a646b4b128cd883cb079466e55afac3a46b22f2c2fd06a60b1cafc85e52b5d57ce19d9508abc72fdc66d8bf4aa272d0466d8b3ca6c3292c5238cdbac4a46b20f2c1e303ca189461886ed0d520b1c1a98cdb0d7a45ac93283330a422fa417e95130aae4d82a89d5130f361d348978ae0aa271dfc91482df05de048c524821313cd52ae12984a0a3f3084c3cd922905dd2cfe59f91f915c107960f181e50d7a4994a55852083cb0794a898cc38952330a0f2c6c503c62fa4af181e519b22cc462f87111475578e0f18cdb0d7a52ac9324cdb8d52078c618862519b556ae09d95f499b72fa466c8a3b066e048c66d8b30aa2730c416386a917d2336451d82fd0aa60cdc09187232c8d53be2d187f70fda56ac17386cc8f0f033ca77425780fa031412b477d975e0b0417e86a9042647e41778c3d0f0e45ac3be83332bc60b7a0f2c6250d7a544a0f1d5f306a630c202fc1e300be0792b2bc6230b6a2332acfc839106e47dc3f6959eac2f4da414f51e189064782a77c64f25a20f148ac94ef08c20ff415183f5056e4d72acfd59f05ce56aab08c33f2c2e5842b2ac33f2b91594e14e824104ad59461a191a0ac9f05840a1561b8c46586ab26c6332a29592e12a9200a7231aa42d39390ac1f094c19e960f23e60c4ab24d409025e0b2c19556478ef60b7ab22c59b2a2d590e1298faf87f63ebab20c241044158fe10995aaac570cac9f394092c5558f6a738180aa87120caa1563b8ab2174470856398c220ab49668f5b9eb62462b1bc2c305c158d6106913cac674fe41ba563184024b343f782e0ac5f0d7c385562d95fe1c446094ddf8c8e120c6ef805d086d5056161825304020c64a0a82e0aa5f02941cb861b1a2a1f0c3b4882b083255dc2cd846b2a5d58ae106961584020d047a44cdb8586094c30d820105c21e0468a87690aca585448c859b19b60aa491c51df856e477a89fc16f227e32ee65d8198a6c30adc324866f084e10742bd93612a8958a6161932186aa190412a9320862b05bc1ab83150e15484e35484a909e21c8c9095627855a4e2ab12c5a70aa61aa442388451a2a1fb49c8881aac4748043f456218c4a1c1ab0fd1570fd1587642191330e99586e2da866aa403190c1fd8802a3770cf490091baac33033c0eb5315a62a1bca1d0c3a107190c0635484f506021b3ab0bc8310ba6455c9df55918aaa5642b0ac59f2599473631c91ccac270b0c12a831899ef169c67b5611867e1bdab07c33d23755536103954b2a99583611e82bcac171af42ba5609aa0e55b433756078c4a1c02900d1f32401581633f8312aa63057ca98526d878a1b14325926cac070f1493656018e223362affd5af106d544e3229512abfb16d496855138b6a544c8a155fb8a6a330a9d4d3a9075a0fb433455e59f2a447c25a910aab9719043854ddf8906572caea49a78c9e535caf28dde92ff25fc29a89a692ff25fc55d55118c665442afcc79b2bf11a062f28681103647ecafcc845277d) (q (ReplayFast.packedGroup 6 0x10540f184f315e22bb22f2c415098a45ac0f184f30bce1894b1085210bca468c4f845e58d5213141a982c715e20cec9908bb7084e477c5aa4415882a179447c8b1c95e7327ca918bce91f30d4c8d68843226657cc51245e586a613148b582c719b62ccc1a982c719b646b442191332be628f220ac41519462bcc2f28bee882b2d6447c8b1d098a3b94163841516424d849908b7e91f323e45768cbd0bc923e68d184c519822dac47c89f096d713145b58ffc99830b1c9908b6b867627c25acc4c5058e0c2c0b6817d26c22d645b58ae913a62b7419b932096d73b9459093212a7a27940528b6a96b32d642f28335197b0cdc4eb4b5996b209541298ad696b320543208b5496371a9c9e54af186a60b1c17e86ab066e1b3c3f695f88bcf13cc3548353058e2bc458d95092bf2179434091fb0fda12a442486cb0b362d6220ac4c50e061a8c3128353058e0c2c1298b212bf2177486f84a10fda0da42f3862f14de591420a4b1b95e60cec19a8b1a976f1a0487690e325f212cc7bd4b1b99b627d2578c4f30d520d4c1638b1b15e646b466d88450fda1b3c17e8af1067627d220ac9ef15d22edc19d8414993712242a54c7980a204ec9164af398f22bcc19b89dc98f30cd419d89f896430cd419d89ee91f305bc5428bef26c22d52262c33316a22c8459d8333098a2d4416393210a722c8412984a10c7218fc2958c8d11f2332c5cd878719dd2f5e29a8cca970b0adc9fb4b83892256aa368c0a50c424542262cb210da20ccc5a88caf098a330431984a104a62c9a262cb210da20ccc163932116a22e141a995f90fda0adc5938253094218e431f8cbd18f24e542449241196e19c42fb86a70b364a0c34086cb098a326a5a8c6a52c592c963129240882b54243ce87c32bbe0294154841508d619ba590c333058e4c843688b210d4e1aac5e98ae916a2094c25086330c722f5cb2b8bd48f0f0d943c34b218da22f3c1998353058e57e43f6877f26421b4417e951705ba166c0fe8b8323560d4c68d8b212a462c9268dd5af040232ca5c1c1fd0c4a29bcb058b82978b1cfca09499f878a13aa368c99f0da2078c35484f306660d4c16395f90fda1b2c2cd8681095258b45e28b3b1996094c96884a10c7233ba674c64723c12f16354962d16763234129863f0941267e36881e30d5213cc1998353058e57e43f686cb0b361a0425485e52642267c5378b1b16b2210c899950915d92d668d691cf17c64b446754b1b8bca0d4c58d8843226654242968ae6963746b4385863f179129be31288cc933f2b5c5a98253094218e431f8b5925a22d3a368c3330d5258b4368899f167633cc4f3c2532c21267e36883330d5258b452286d106661aa4b1689e7133e12241638ce926422e6a4f3d5091675267e3ce91f7133a267c646863f1c265524537854b13ce189c2934a6f96761244a83852718d2590c0528d1a93cf33a43378671173619142cd88e7826a33ba368c33306a61b444738a6f1086279a537d1332a12275a4f3d1ad1481239e1a988e70f3647ec3bf88492c3646b45f748e7aa12179457646d18d520ccc1a98625178a12249208dad23be0aa41b682b90576166c47389e50c8209548fa879d0f3634548cf91f70fda4c0c09a80b7107e153427696610da24edc17e89f691cf18946d6864709121aa4ae2879b0efe586c4f386bd1efe17149378b1b17ba153428388e693cf18941a989e70a3a29baae2d50923ea4a7e12a8ade93cf191c244854f13ce4be4b0488a8978b1894354833306a60b1c5e2929f13ae54243cd877f24521fb44f882fd05ba0bc40fe8201026628f435e926f0af615d4a47859b0da213b4271529f866618941a986c72b8a1bf428e96632cca4a7ca8491f502da05bc536824f04aa2b7c32482b706ca0de4b0b81d2accb1e743cd87c30ed21dfcb0d8aed17862ee412980a50c4244c41fd92d5082d598e537879b0f8254248fa8b331632178c12a8adf161a477c1cb846b082129be354877f2c3629baae2c62506a6571494f950923ea05bc536825515be0adc1b288cd0a924cc41bc55c5a4ca1aa43cd877f2c364e44537caed17d629bc5dc4bc5978a4a66518853314352f1631286a925321e6c5e2877f0d7a586c9378bdd16370b1c25492af15da2ee45f6864516354a663548353058e5424ae28aed1652586c2549298978b1aa4163879b0efe586c5e28bdcacc31aa436882fd13d620ac4fa4bc58952206c2a985331789586e35482c72c35577e12995df2be559661b281d2ac5b0b1c1a985e8ac573dec7a1818703263cb49968e36ac3b578c1bd5505aa0a05a42a456118c661282b07c5f70bfe19aaaffc6c50c9a164aaf1c07d00f60c22aefc7192aed56ae31391deaa0b1524a82854aab2b063472f52cba59630ec5d68afd05fa0d0c89b8dd72bfd55761bd919706e9544e24886708b2b19142ca52cb8d524b2ca8982c706a65844b0789d6aa27544c6794ce9a3be188c3138b3b19d231a419d8a6eaa93551caa484910a0e553e2938548aa930ae49169547a76a15342819202877b16ec3628645077a1642a89ca45058e544c565936117364ee49905513948a06740b7817d1ffa4ee619d8b3aa72312442a55361856e4e72965c3530d5259341a991ad108644cc59d95f31489484e2a983972b29380e0e881d306ca37026efc5371919330e1b29546987f) (ReplayFast.packedGroup 6 0x46c4b4f57118d1e1a1c37186e502ce5af2b87c6030be64f7c21d94671e615b7e34785570ab21a1cb6f86e2ae0b15642ae823d043d4826b8280530bf618141b392092e0b1a74b82570d808215742ad8099021a00cab85c5590aba5c26120821eae0f1d4c0ef463d8c7a54e61a895389b1f155c2ad868724de0eaa6c1cd831b1d4ff62ab855b27f9360e6c1857f1b2d5326b838e10a50f185c35694c9250d4fce2ac855d27e55c1e6dd857f1be55c16b8095409b1b36346a157039c2237a42b08daaae0305d40bb91bea84b3564a128d7cadff4b34b0f874cadfb03dcb7dd467015d5be61fb96f4a4a349446a0c18f030a3502b7bc24d2dad5bd612596a2ade717ec2f9866ea80b50146ac5251a4a2350ab78c6ad207108762ac855d05720adc10e56ef8d1e1a1c37256ed846a03ac1584de19bda37842068d16add736ac6e282691a455ba66d58dd105b23562b73c2411cc15b962ab85592dc701fc03e85d4ad2315642ad9690adc319546e24de59b4a15846f256df8dca0fdc70b4d9f8226367ab6ec3f70ba95b6e66096d987e6128ab1cc2512c715b5e1fa96a2adab03940a9818f03bd5b4e1fa854cada30fcc916851aa40f0fcc90356cfa026397c1349022ad9b078c66f50f99f0243e425a90f2ad97411c29f911aad93411c88f854122355b1e09182011ea953ee2f894faad8b348c6ac818f1b315b0eb5d8eacad83010401f80431eaa39ac0c79012ad7f22341a08922a3370f748cd5625807e010c83f9625217d530e1f894c2ad7b17342e78086ad77411c0c781851f2a003c80254838be2520ab5cc48108c15ade78584512221451e3238055009e0ff48a351858d724612b5ac3e907e6117ab59c5b92b715ac61a2969e8f0b0d14954878505c15abe1f4856b09b200bc1e356ad998e14ac66e56ab824638a2b54c05100aa13aab53c2c105fa4ef2aa9c6932aa55a9613780a6ab53063c04595a8a9670154a5952738c1617e493956518a622b22909c6b3242537f631e8dfca25318e41298621225156fe12482bc9d13187cb284cbb86a657225a8c18f1d111a06068925d255919e63ce867916a119f61fe95be86330b0c0918cbb063119ee1f383ca8ceb12a434045718ab21b141e2864b133e1a842cc93730ae1178620280cd08d1177e41886f8883319ec33a867d0bbd104e20c85e108255a8e2ac85570bad4c7e8d0870b0cf24c7ab50c35323595a7e30986f49bfb0d445b582131bfa09fa105c24704155a76164825d06610b8e358834125ba048c41b877f05c55a6ea90820cad331adc09182e0a5ef04bca0492f6ad2f024c019569583a602640eb5407890a501ab36c5532cd949861fe926091e7167c4799524ad27077454745ab872a16ac2b1569187d60f22b47c16f06315a3641b9088ad1712442935689a166158482a5687a8a602ba72ad04503263aaa27ace55032238b2090c4f502421302b42d02d1d155a0e0ee8c18ad0312246265301a6022c6ab3fc35b234158be320962eacfb0774610567b956614d464a56798c8e117a34ac69508fd59de0528eacaceb13cc0f14c4783ba311ab39c33d2c592da61a98b68acdb0e5c30c966cace3175c338566f8d121a0c275566d88de201a6f5c2c71bd647d2569c59d15a559ae0528ea4acd316748f5566781f6127a277c4ef2179524608193cd82a652423fdc6130ff532fe32593cc9973198c3064cb58a622b0a336c649056e19b2659ccb3197e167c65c4cb1996232d2b32c1dd1405598e2e18670acc30b043bf82e0acbf117cb2bc3e9079559161358eaca90b0fd4a42481985821adc40c564387e61182b1dc3972219586e1dd8460ac2f597c4185611847a07d4142821aac17022c05d55df828a04fc3619372aba71ae438055c5a17a3d9425a90b2ab6b40fc82284b51e8556ae01580292ac5457e052862122bd563e059953b04be0cba969c02725a555460528e86aa930d047c54b9da26e0d0c1008b9d106d4a2e12c928aa507189c941553da35608ec2c9439f87fe0e7aa91c5572c75476e37791da9dc3063c77055178c56563aa0fc25d2aa104e60368138a683061c9a052c38d664b0a9e5c6272ba520ae359882aa59b186c966496b83e625aa9cdd17f010e013c23042cf8d560b3a934c6b124d13e2e30d92cd04023e2a9cac39723be2334235859b08221f144155315abea03cc0eb49b596d626d4b1f51f9858e47e45b552f195322b0c3888a6ca5972ae4ae38ac4a57f0fcc24e528f84aa4e6a21ec491087a10e49aa83ff29324f42941c4910cdd4986241845ea3c30ce44e551a3831e4ca28b1c523223d45461549576a263514c7984f7f8c523dfa7d7c5b50aed1c6638c91309a3701ec24e4cc180fe4a3a65ec0cf22b1201e1fd88068c6b18d4239865691e749844794bb7a6e604fa5b5c2c722c52d6608092f096a30954189499f8d8a267a1d3c383074d2c86319865695e703948f24af18c7e3eba47cc827104a1c3c2e99314900b191c95f45e782a2507a2f2c04b00920bd2262c61d2b6907760ee84c506164b2c0ee8ca72a562d4227cc33f16a113de320825510091056355951683bb0d4c0ee91ad108a1fb42f284c522d62bca0eec5e5082a13141a982c7144a256c4af8c9d19461c0c3518bcf05fa0cdc57890c9264257e486f84f709f20dbc3f690332152545c0ee8237239117962f289d70bca))))) (q (q (q (ReplayFast.packedGroup 6 0x2662409c5db1252187c4cc86a52512176c494861f13321a9437985db1332473c1a7807300ee01d403c857d22ea24a441b88130b4625744d58649056e077414f8259126925762aa8043008a166c2d185770c46259c48e83432d4d204e41b87ed107247dc2ed8999239e1a9436682e7102524a645e85db133222bc429888ba55220dc3bf89a68bb723044ce89510bb62624486888b1332010402189292c2a048ca53492990e2222c4ae8201133201d403b8309125125767728866925301d4020804300f2146cb3a8f5120ce0b5c82e488b93320d2c44581dd10c1222e1a589991116077447d488b86962664020804311165b1c494488b8666257416186a70c36048cb18859b0b4e29bc4ca45db9b4625a4a7685db11a6247c388888a8bb725a41cb80750082010c02280770bb60774459834b061222bc17e8f6720b20b6c86145db92d207741cb895100ea00fc022807700f20c2485288fb06c20d2c902868b0e06176c48e943b0c6655cc751826b21c14296021804505fa4292a76cda312d2254403a8077135a0c2448988c905fa2214020803f014a048c71350a584024162741c03f0086011482c8e8304d242924b4c969120a529e0ee892912a225841a588bd24fa4e3c345870312cd51ce05281231c6541d61cb820120e9368e4b689b900ee01d418489230082368c7b7543b9226169c48e533385fa0b0416e52739d2a158474e496392c644aa5cec2c105fa2e72913c553244d474e10093c8a04b06dc75f4faba01a0b6c81241b39fc206cc7d5518d8b365bfa792ce291e6a0614792515582b23daa49fc93512a224fa4dcc92305fa26e23c3c7871eff14142a4478786ca1e1c8ba95190c1649cc25287e49007154c40187651231253e4c2852d129d3d6e35991549cc30f242754dc5a59a0cd47ad4d9f92e214cc4a74d1f840241da68bc3972255344e30991d292a31af47bf444f889e1d32450c8a10a6e2542688c37f00ce1ef499983b287cb03ccb0643a787ca0e9a687c0d5005600a404d809d231a56c41e44d0d82ea0b2caa04d0b81ea0f9c22b943b079123a647481de9a0b5b345134d0183ba297a67ed73909d52e8663f838f2809018e6cc801780c631fc07280df1b8a5cdc67e8d011be2081468f8d0d2e72345c1bf857f002e34145d08d070212067c68583b708ce504a685d73909a2345a5d0cc7f2e72345c1bf94ed1a0606ac2688057a94e1ff200bc0e52e6e371467e8df11a3e037c68082051a1a5ce468b857f00ae013c6cf801680af31fc2ab855900862e844d44017ae6e03946e280df1a0208146868cfd1be2347cb9c8d170afe013c63f868f0d36181434e85570ab2341c00b804102be015c688832f186a0c3c68981cd28e6138490381a504862b3c5d0c5611a15015e00b80411cc25cdc0728dc501be34041028d0d19fa37c468f97391a2e15fc63f8d4b1a1615841b68d070c0a1a742ab85591a260cc40d18c35159e032c1aa8ba0802f0394b9b8d071b8a037c68082051a1a33f46f88d1f2e72345c2bf80db0c0a1a742ac8d4b002e5ccc689833106a630d200bd73701ca371406f8d01040a343468581ed18fe33f4681810303065ce468b837f00ae00f401380891a1e344c0d180169a1f31fc6f88d1f1a1615846818557039a492468781a505b22a1ab9bc0df2e6e34eab9cc457299f15642ad94ceae6f5c646e2573589024baab99c1cd051e03426f8c3f51be15cc61bf83b29b8b03ac6e2405f8f4a1ce43aa805eae5f0f4c390572d87ae1c826d7c5570aba36bc98e8d9cae3b03ccb8e5725830a3732b91c71b127251ae0c2946aae2b4fcc6d854318306040ca1853fd892a5b928dfcd7b0306355274ccd7b030e3752730c051237d37a635a963089f70f7c23d920d09f5373e0d0944c9b6301340258db0980b05646e74c03844a39846ce4bfb8ab22fec60297150b4e300a63fcde91d324ff4706951b0d1e17ec301869b0aae0174270845f1be637ec702844718fd5b86b708e109d3337a4a8d8de92e464ff474c4c058ab230145fd4cf999f2337a9fed3fd1bd13a662fd85f32e4935163088e9896b3052c5ac485f9a8a217ab95c4430a5a3212b94d4c912f95c9e2fd860308c95c96334894b14b15c8e2ab855b293137c62ab85591be153de1ea94f6a7fb0fb4a014df18cce385a25fc4a9097d363e70896e11bf531fe264853b18fd35a62fd85570be615642e896f50cdd320e6f884d11ad531fe6f493fd2a3631f46c78c8318fe0d1c58b4d659ad213242658d649ad337bc2688d6898ff17ec2ab85f30ab231fc6408c830c2e1ab437a88391a2a158c2cd859d0b3e19a44a58cf0ae43014408985aaae1b112c2288dec89cf1a3c34d805100aa139a3bac27d0ee933e62ab855919f146fe08591bead2f03e421680b4a9db013cb86467b8ab2156c33d479189f659d427f45ab8aba156c01f9696840b08f41468e60802709a44e540098eae1e443aa875f0e72055401c823105b253b409283030012004c08381050d521a1410182050e46186c3f485aa8417155c2ae820aae3f022c053571d851e5122b85c1032e155c6e0e3925cae330244798570b82a60492b73c2a72e0a0a8a10ec5fb0be60874b8596e70cd55c2eb8585f3119a477cb8bc2412dad5c2e347868727e65c2ab8ac59f0b3a33c2915d22b05e95c4e17e8b04ae175c2c37151b18cb2) (ReplayFast.packedGroup 6 0x1fec034807500e600fc02180770d8e0c2415e843f069615e44d588c912260ab417e90a320a209b473b4579806a1fec35385790bb60ab4a8f88ae8bb701dc03a86c7061200fc021891d11a2080417e905704d6398a2bcc073006a01a403b82bd0ff6475c42287ed00ea1b1c184835b2716247446882fd0d9910fe01a87fb087e0d6c0ee893b1166589c49f44b385b60b6474043f9824638da01ac03505a710fc4ce4035806a23043fd843f008200fc05c82d304d23a4c71b834b07f2080416c893f1d0e0d541b58e9e87f31fec32094ab11f50b4e460803501720a04b60885a8503010c834834b0502006e1a5803f008639ac0208f55003600640c481811fd90a063fd962910c102e601f80431c7900d601a80b906660b4c9e7807500ee0fe4184828087f3010402182d505ae3d52140c0410086417c16d8f6e817300d419982d3279e25443fd88c104a21904034803f003a010c489891f07f223ec8eb835b108e54dc8cf91f706c60a04a9288930172245c29a89030c8a552c48443f9806a230403a807300ee01e419d885685a710fc01a96bf118100d63fd88c104a2194c21f82d3006a176c4d88579136610fc491864113720d6c160878a806b10fc1698923109a1fec4608251008200fc01a8043040224643b387b322564b341ee83f920aa3d54735837106da417c83896c12026055411c835f15e50fe6021906885a7230403a80410086011403c895107f24f3c3818dd720d23dec87186a305a608044828397096a24048768ee50a350b4e48989ad12c20b6416984b509664c421fcc7fb12a210fc1a583f9122658a449f43f98ff619044608251069600fc02180450c360fe4455889f0402200c735840b20ed227e3fd82510c82216c47d889f2aed0fe6034801d003223043fd864104a218941a582610dda243430d803f00860114100880320aa36ac1fc93dd087522ae3fd82510c8224044928919113f0d548db87648d9b1a9c0218e8320a21584366487991660954250486780d2475c455481382462b823fdc06911d91e5eb0b91368f0f1914b5945b5867a4c7a2bcc623008601147d7443f80d223b448691d710861c3c89b88c085bf0d6c3cb40699182204c48683430b6a101c2bc82df00d2154c49a8201226e20dc418877f12ad0b7e409861f121a0d0c2da843f0af21abc16f807500e6010400e8043008a01dc03c8633234226141ae889f2b76367c28285490a9a10ac43c95c32d8e262a2dac57912862434460896710f110fe40986f10a7210fc4ca87870b6a147a3c3c43f132a0adcb1288c08b6b204c378886705bd10fe29c894f125e204c3788539087e147c32982df00ea01cc03b80790f0e16d221fc8130af21fec41c87ff0c2618cc29c86f1007e01141fe892f06ca033c4a3846b0cb60aa42c78523087d251eab7892e928b148c21c492f8a62227a46bc63306ba5452446c397126901a616f80691356251c35d898880d3204c37882df008a15cc03486271289219e31380689027204c46b892310ce26c42bc804100865b1c446486790260b7c35d89891292235c4918579008200fc4ae888c9027204c2bc82df12a21ae41a5912d0c5a219c4898b9d12d22512433c81305be1ae41a5912d0c5a15e4020803f008a219c1cb892f115e214c0918f73133338b40c98f38925f15e41a582df0d7244b43168867072e01d4039803f008a01dc03c892f2cd6215a497c579072e010c0228d1e90cf01040218901116e44f44334813925e0b7c6d188131332235c9e788d0933315e44d486b30aa601040218253136e248c19a82011bd626642598f48936f15e416f8043008a1ae489687030c5a24744a3833504020e5c83149a985be176c4a886b90e0626aa409cda306a60b7c19988c12a1247ec42489b70bb625444d58813239e26a24dbc33306a615e416f8ea3136e01a43138949072e2662751c995121a46345374da39b4623026e5c4772211368eb50835300ea01cc03b8079108644ccaf9874d10ad2e7646b89511191266646b89232a12587c895498980860114315857a92e318cc32c496d8c4a574a4b4c88512cf010401f895d8246029471b49578d6e0b0439184b305c124d689b87dd225524a631091e68bb701144d88573136d15e62ed82df00ea01cc021804500ee01e44b089510ae61aecaaf896d12ce15e42bd91750c2618cc2cd85f10bf222f4482913706861ac441c95110ffe0d3c8f84871830a060c71b48138b7229ba2edc8bd120a0804b6088708b6b25c4295898485bf176c4cc86a512520b7c4ae8b9d12090b7e49485db13321a9403a804500ee24d441b87ed061216d44b0891305fa0d0c16f86ce8b6b26640ee8935106e1fb491488130bb626643528043008a16d42bc85770d061a242f8895712bb243449a88370fda176c4cc86a512ba259617e86ce92bb176c494834300ee01d41848935106e2664352804505bf1dfc17e82c1277a0b7c25a8dca92af2594482859305fa0b0410886cf05e613b409984cb09ca255a2dac935106e1fb42ed89990d4a166c36585b509e2105448245b5926a20dc3f685db13321a942cd86cd05fa24d441b87ed0bb62664352859b0d9613b441885d310721ffc40989290c3e007448b88fb121219342da825906c21b1448e86330cb246b49cc82a906ba517c15188932322138c0e39540926b176c494861f2576)) (q (ReplayFast.packedGroup 6 0xb0c35b8905095220223c1c6c3007600f401c88bf125a256c16186b705c21e043c18d150fae44ac25d894d130d417601b803d20b9344e84090790afe413a4cbc09302f119fe01d80390cfd2536276892692831acc9c6484ba0be212c4cd48eb81ee0af244ed23b21ee1532087c10f2871212e4cb898d20ce212c4c3894d0b9243cc4c9889d128256ec475895b06b61abc689489d913a14d44b749418b9225bc4ad90c3128143de24388c0a0b315b480945c98d76141436186e10dca17242e5830720b248ec6d150598a0a53e491d828087471aec2e19513074637f42879058a1e7170ca22484ba0ce261c4cb85331095349617b86e8909725bc42585050d861aec37286e10b920c1c1828087007a31fc01b80390a9a03e471b8d2521c3043c90e50c38d5e430c3ea968ca18700f401c84bea0cf417c833899aa14b12442a650a38dbe0dea833c03b007a4a1a82fc997007600f401c906720be21dc45f898722d60ccc1a5890b12b6457c49686b70efe58da833c8bf20be21dc4ad87111215417e9528940a0bb11dc209505785c2495413a467f8faa1dfcad1867f05c11f7630b925b0fba415a82cc3070dd1415e01d803d0d5a159a034c06904e9006600c9710a0a300649034fb5803248227d9c0192e013ebe00c96d09f170064b5e4f67803252ca339c0190ce53d4600c939a900b00644024c79803231e25a3c019168d3b2600c9546878700641e14ea3803245c274dc019245905fe00c817e9d070064a2b4e0180323802740c019229939de00c93049ab700646ad4e638032458244ac019112937f600c92029bd300648ea4dc58032470a095c0190255368e00c917e8067006401940878032021a6cfc6ef02f9347e749826920d12da61ad8b68997f088494b82410dd132f600c83f323f9324e7da81bf035a3ec2491c04d12450b4e1ef82d286b30d648f646cd82b21b3200ec25300392e7602694f695c31a7caa941218d5204824dcc1e32cf926de35a95489367186c6f449b18dde4a2a4d6c2531b8926ae35896b093530ff4a03499d86a247e24a1c6b7128524ee19a893a932b1a9c98c412582960492464c1031191219e07a886693170f44b98498983065c2a05cc3e901712616079973287cb0a341f24969895659724b3c0dd2c150e7e313839e92c31acc9ca495d8d6654ba21ec6270879255e19d913e92a31aac9c9476f8c621dba4a7d403230d25263628cbe928f1ad47c549438586580a49fc6b725c924ee35a9414926b1aaca8f492f807a516a492d4510a7e488c442412582020492491c0ed2e5d247e206884c923b07040a5810109a2227c64942d38a760b4a489c91321be45ac48b8bad040241c410782451233090c1b9491797620d045034913a1be45ac9f3820d20e254dc13390af29e60cac196868b0bf244b2486c90d207a0714771490d836206bc780490984220d9a482c6b725e5240e0d08ec89203067c7ec48fb872e441a476c207075d234e40f93ca88c733a424183fd0c8e156c2ac8c7f292e0e3c23193712795234600c8ce9089a092c241864707fa20fc22f94d701e60fac8bf86870d361a3cb51850b111e1392464c18b17fd1e1e910879080eb189c3c38fb30ab20a8491e93d300ea58448c593dc8b7b16f491c48c1803245a2069c97b01ae034c251849d01361924a6c48bd8032521245bc4d11b9922ce01b9722915f067c09b48ab82aa03940c780090221227e39987bb017a00441d9489387b200f407681590e3522160d781e090f300dc06e870c90cf115c0694861880e0df41d2485b81ca03b47544367819e193c1b3925e8bc3006432786c5078a166465e85e1043247546ad813d09d520ce35286b11065214e299853715712136072946a905b0f641f09102900700e401b8e2284e3185412882ad04e11fee16082fd007d1e2e7bd818f1d251c66015802f03011b360c281a102211a8e07a93448cef072492b45db80764b822eac6b90b36167437086c118691306ab68eac8977130433b84ba8b77096414f45798032021c0bf824b0dc510fe00c80fb1c0205fc37143cb8c9a559c11d955e875f188c2e194fe85a7055c26581c10f2220b43fe42818032014490f40b989b215ac01783ca80f30624a1f4077a1ee3a6c20690f280eb189c322848f0b7619a2039d56d06ed01a63b488390df101163a6820122ae2072021d0a91cfe09b482a404184aa37f201fc6b5258900d62d39638803b0cec10087190e99006e1638b2a803301d416980350ff6190421f806911a6006400d834b10f1006e35c8045225a438c31688b7072e22f200cc01b05a601d403488d30d721fec01a843f11a2184400c801d0c82010401f804506660b6c8968e371f1a18b42b088b710ce10349c2401b80d2010401f80431eaa39ac00d9069032a214a00dc2d300d2006c42940698ff600d400c801d05a610fc10080b90501007648e82ad115d00663fd803505a601d421f807300d201dc15e89510dda00fc00c801d0086011403c83af123e22bc35c90551cfe5a2413690c1215217541a5889f04c22404316926f2312253a1d7c073006a01a403b82bd05a60104021857920aa3d9416c82db214e42a41b5834b075e42ba2bcc7fb006a0b4c21f807300d201dc15e8043245d10fe039806900ee0af44a88041007e26ac46482ad1eca39fc442818f204501d61698951006a) (q (ReplayFast.packedGroup 6 0x18943ee85e510c61f749e7833304ae256c14192a50556166c22745e588220d94227c44f166214b458c444f8c365bfc1298b5517da2f0c926950888233214b958531155107660ec8311a8ce51a40c042fb83a2596406a42f5810a020428942ab8c4a233435c92a512b64f3c19987dd246e1b0c72382f7060a0dc4338849505561b8418383f3010d0aae477899d13210a0e4ad82570d8e4f3c3ee80690c4a113c2e188cd05560a0c12985c323320e3c1d781fd12da4f3c19986530d8e0b1c189879d0f3647dc188877f05ea2d545f68bb90082109c4b742f5858e5a645bf8ca112be0bea141c95b04ae4f3c19982f515da0a0c89742f5889e18942e188cd15bd0a0e4ad844f0b861894466929f0c4a113c2e188cd15be095c3cd922912b60b1c2f2879d0d8e4f3c3ee80690666194c14187dd16690a0e32091f7233e084c4ce8041026a484414191cd0472053c07083d710810aae22785c30c4a23344ad8257279e0ccc3ee928f055627244ed8b6b0c82084c4ce80410f3a484417b82a9233e47dc723947f05064734361864708a2134458b42ab8c4a113c2e188cd279e256c94782570666469422785c30c4a23344ad82570d8e4f3c3ee80690666194c3ce879b23ee48a420889e313ee21741638213133a010409a91cd05ea46d415583d7029e1f8a208c44f0c4a170c46689e504ae1e6c91486c70ca61f749e7833312da01a44ad844f0b861e748fb82c30bca1f0c8cc82fb1112104415d82b906e2391c37486c3112a28d42958a4888230e3cb31947f08d6109c3238a13143e188420842fb842626740208135239a46d417d82ab07ae1f8a227c7dd19c6095c4ad8b33089e2faa4adca6f0b864f3c1a58c33279e0d2c5d693cf0696256c57e46fb90561bec3f4495ba79e0d2c1608a6f0b36256c19989b30246280a537c95b279e0d2c3ee8c3504ae29bc5d693cf06661adc1608a0302460b8437d877a94df4f3c1a581fd235630cc9e7834b13372eb41008afc9327264c2b08df493273e0c16c90ce930f19c43358647257d260e8259017212a424c7ac8eeb046615841ee8153008e1f8a4b7c2a92cc5256e9e7894d8696307a49ec2c1174d24ae1608bac91fb0b045d54297852e25ec30648d195f22ea49668c1c84af0d4c12b48638b9a192415b91df2ca6125402788d084af4f3c1a5834f06ba0d6c49588fd04ae24f457e4257a79e0d2c3ee89bd13ca218c12b48fd86ba0d3c9e7834b0fba23f445d825714f924ae9e7834b0fba2d7c4958257151924f6160835b279e0d2c312893d0b8623345b0493d82464f3c1a5833316c230cc537892d8b3626ca12bc64914de0adc2e6825711a323041bc446391a2118caa6491b9f2a4be488f491186960dd2487cb511ee1242e24c849711821ba43338378862f09541aa8316920b08448e548ff8b3a4b3247ac1911cbd23c61a585212c410cae16581750655238e086817a91bf3cdc0c98e2a91b3236410d47f38d8234548cf92cd25561fcc46cc23f04821b8a3f9c21104361fcc1a793e691ab0e5c89292c28e0f44e4383868b25cd233e3168e932a0e43aa463c0832529231631c8633174922fe1f88387870e0ea245dc35306b62d32458c10117fd22b6074949a914b0cbc9b5869d059620121ccd489081a0e6244cc5570d761a82441c6b9229121fe0b3948a8183112c060486f81ba569c4b3486b84b20d8415145998d820bdc183830505de08442cc8593054e0a7c0798da290cb1b042db86bb0dc521661f3845729b91f769e786250fb921461a58bb28fbb1b042dc923d06e2391a3ebd3cf0a45159e3e9877b0d6e048c4a1939f09790b462a982db05a255c42b34785874e511cabf84e08f070d2c77247718c8e189433446e7818e075a33fc6ed0c8a189430646358c4a19ba20bd14129010c4631087690f8602948ae4275855a55a20cdc0b325a602d2065c62b0dde183412f9517006501a64c6884b0f060ccc034899b007600e43ee80cb0c3e214445686b105821e12065c0cb04ea00ec01c83110d62066c37a43119236170c31188cd11b2585c37c4275807600e44638911226e1ac40cdd661106d032e01b803b0072194c3b886f9107220ec3b48751082e09d406588c711062444138819b03321ac43c288f503b605b415f9541114909d637c883b0ea220e43b48037007600e445a88ff10ca09d413886b10f0a0664127863511bd032e3b886f910761d4441c8769106e18ac188859b0196216443786b10cfd032e35d862b0aea545c3ea80370072066c0cc81db02da032c37386af0cfe242a373c03b117609c447140cb84761aec01e803906c20964b4e8331040e543434982cb00de0c1414e86e7006613b406584bb11311dc601b803b0072243c462887f0d6244dc41c883710761da43bf875104ea09c41708199049e23c431ac2bf02da0d8419843118c6200f463f803b0df220e441d87690ffe1d4431a865706222144435827107fa26c44f24311806e00e429f819a80d326343c1833300d224f43d088d480d301a442888b10ee200dc01c85e30df220c441d85d30ea2473c188819880d301a4129892c80d3187c01b803b00d1105e01b803b007a187437c88390f861da420b85ed04ea231482e88ce8f070ccc1a5890b0f0600dc01d88bf125a256c4c9861504a61adc13a867f0ecd1e0e4c185550f0621dc496895b12de) (ReplayFast.packedGroup 6 0xca44208c348ac31ae489c834f225a17e48b590090b36158437085d50d260ca22b0d57f25f215142b08ea520ee09b443145618ac241ec7359013111f51e47aa48639d4a40fc7c6907703260b6c4e5485d84da1584599484196662c0c4e6859d032643c23faca0916062ecc8e98c168fd73aa483d90eb21a609b416a8ae28fbb402429047c586b62d923dfc81112e11e6603f8085057918ee1a783768c373fcc8008655200d0aae35c900905550766183830503b2230230cc34f22d6083c18289188bdb14c42958ab88bc71b0c2f145e58a7e14f488c45e3abd61b822c1c53f1fa9158e1ad8ad8895f00f401d80371ccd0e061a9835b16c50d661ad835306ba29da193c35305050c4e290926485df0d0483442ab8a4244e2141c283108644cc155874d16190aae1608283108e47dc422801305562c3c5898af7069645ac59986b5244e0bbc34986c124fa2c44a8e8ada85df129c35c834b225a183c2f985f122d6004c5898b330c66211491488470ffe47dc68a86ed0d420c4c17b82f105de0844193859316221674a8e90ff06c22b6a193cb33116a2c4c45c859b268e158c32c8657070208a40778479064e12bc0a89266864f43ec1b1832714ca400c0cf9044862724441b1853114c90aae18982830bc60aac4229229108e467c68a8359186a0d2c8b5891318d60d841b192cd16e22a7c2cd82ad04a2391ca66917b05ee069c17843598506178c1558847233e345447f8359069645acad6891306c22dba1acc283108e34542f182ab11fe18c4189884524521dfc8fb919f182a56b45ae83590b060bbc2cd82f71c8d0d668b589fd0666155c35c86ed181a566c0919699127e3e140fe82f705d60d948d586e527063c7a189c2830bc60aac3618313182614ac60743138d861a4c14188452452211c68a834b110649f48b58c6311fe0c4a155c8452452004c60b8c6f06960aac34986c3110649f462e8aa106b22dca155d16b18da174c35c82ab068228522f1c283108a48a44238d1500261ae436081e50bca305c636834b0bc64b320f2c6c10d7218a42db81e48bcb18543608283108e1ae42f28c15069618cc89689130be20d845b782ad04a256022f2c6c10506211491488471a2a174c35c82ab259a0ccc2f1c59b225a391c2f882f70b26084417744bb8b3a5bfa189cc5b153a0d645b742ab8c3647ba0ffc6c103fd0a0e00991ad18c9095e17b81fd0dca15ec276838f097507fe2db953c80d314ac59440138f32004c141895b04ae4f3c199862500d20aac5768b1d13ae230c1899157225e07fc56f890b23bd0c4e3f4877b1056250c2cd8d248557094c02082ab0f3a4692155c7690bda0aac5e089ef22a24902155cd15105625742cd8dad13d901a600982ab0506256c12b93cf06662c345dc804185865bfc3a6859b0f3a1e6c3748d150efe0bdc4b1401380d20a0c2cd87dd04ae01044ad80130626178c2f245ed8aa62bc22f2c2ab1771178e12984ed279e0ccc2f189ed178225747ad879d2c09178e1fd85e317aa27dc41587c51251178e1fd861b04a6154c31d9591224e1fa43df87f5105647ac4f78bcd22a614145f4431380d2166c3128283055601042a9895b15ca2b9c30c8ae9105625843f4964b15ad004e2f183130f3a3454034859b0506095c4ad96ff0026010415593cf066618942f285ed105614dc58a45ed8a6e2c222f1c3130f3a178c3fa87dd04ae256c14182ab008201a42cd96ff0bda2c4409a8ada8bdb345430c882b162a2b7459183fb04aa564a189c0690b360a0c12b895b2dfe0b0c00982ab12da4f3c1998625225e210418945e380d2166c141825712b65bfc161801300820aac9e783330c4a44cc3f5912f0626178c94985e515b620ac56e45e5adfe477c1b2846b14ca17b453445e38bc64a3c2f289d312c22742420c52103fe15148ef928e83ff4a4c56f836514d9004e03486d30b9a1f749e7862512da095c14182ab0026010435c8379056e0aec0ff95572bea223c6fe41ff85564f3c3ee862512da095c141801306f20aec03485cf008207fc20845a192fe14c4296852b154d07fe450889480d318944b682ab008201a415d81ff0cd218bc141855f0572083c3ee88cd279e55b41b682a904ae004cabf92f912b641c42d0855313262174939818f108214dc4f64841831e22ac4fb953913c51fc611c946283ff151495f40698fba4f3c312896d04ae0a0c15580131c8e1b0c02086710a8a48da009c55f2afe4be436380690ca60c14998836b06e2083c4668671252e541c2a2898701b603d44c187f10b4221740ff88410ac242ac74a818f0025210674e90ad04d2210242ed03b0ac240d22d0cf830ac23df20ffc20103fe012c0a988410ac242ac74a940f031e16844ed48419d3a42b477f818f29c91fc6025906f20223d2c829906b1dce0f7411b815304f64722020c625279e191c02093312415010631280411b5a1e62020c96d008215143cc45ed8d6a0b0c30c882b072e1fa43f891570bda0c4a3ccc2ab0a4225b2020c2830c4a4f3c15586472c124be44ad82570fba477c33782a906da40f42af93ab0b360ccc3cc8f85108241b48668e9705b2063c4f1804113ed21062af93ab20e2434474f82d9031e10244e5912913ed1e663cc85e593d65bfc4e742ab8506157caa182aa889f00bc01882cc85570aac2cd92a50506256c12b93cf0666)))) (q (q (ReplayFast.packedGroup 6 0x7cc09189e703b7006c199834b0d7207cc36181db1c8e496437292f91256142c2cd8931136630cc2e580870a5a30642428f430a7e3e420edc93127f23d0c29e852d0a7e3e4c60c8f910a121214460419783b605bc0cb968e83e71b0c57689d703e6004c35c801b06662cdc16181230c660d4c18a95f9264229b43bf8adf12860d9417b8f8525f21b920f9c01b06962bf2039c3532c8d0076319865b235e46b200dc6b922d644b400981f309ea1864168801b19b2339423b8a3d06820294467401b8c3213d40f9801b00e61ae489685f922d6004c258801d0816175461b440ba6d60cbc10686930596102c97c93a48963186427a82010d6a006c03986b9225a183c2f88013148212c450191dd13ca378c8eb8a3f0fe6211a258c4bb008a1b0451f42d18c3213d40f9801b00e61ae4896860f0bf217cc8b590090dda1fa436188e10a0a44ecacd93ab10121ad4100876f144a0e5c8318f4d20e612c41684809947a327c1a095e08fd31ae430c84f503e6006c039912d0bf245ac80480130fd228f46628c9f19ca0d0405284a90d6e048c4048c3305861d343cd9157255e159c3608ce29013477497b8b93055a3d823f4c6b90c3213d40f9801b00e644b42fc916b0aa61ad4100876f144a28c496184a927811dbe00e8711183e4dac97b820d0815186635c912d09ea45ac59986b50aa607cc00d85f320121bb458e89d7072e048c16086190d862ca425fc4a9101212fa30cd13b2b363dcc79381871e7117561a0820122d6175487893ab20d1175635c912d0be245ac2cd85d50b3a4be461a840b0d8208242c944f595da07cc00d80730d7244b430785f90be245ac0098beb17de154c5e784f5065a4dac19791dd06c61a4c5aa8a8511b20ab4128876f17da164c2cd882b0fd2480429a8bc324da2f7227ac1f322d62fac5e783970d66154c0098bef0d7240245d682c709ea44ec36186c117ba2fb42549571128113d627a81f322d62fac5e7839700e643d227acbad04a607cc8b58beb179e0e5c35985530026006c03986b9225a183c2f8900909ea0d9454289f1014a0cec0b789571bd63fdc258957f1ff113d65f78633175a094c5aa82ad0ede2fb436091ad2b02211a205c341040258547f58183201d0aae10793ab060a1ba20f9c1f3003601cc35c912d0bf245ac8048bb918c22c340208c1118a628349b592f72c6907ce35c90091772314c97c8a0d0246102c7bd401b8d7245ac804953b003655fc9f181f317722bb45f58bcf13e209b61cb80a509ea3a2a0f9c6b922724024290861903e61ae400d93e322d64024abf84ed2a7614141368a25146228f44eb86b70952080446a426d855609b459942ab86820294b5582aa8c3307cc35c801b27c640248b58c53141a318489e8b0c83e745acb4d916b041a00a401681f30c3122e60f9820c916b0b0c495404585860cd402248a1a67e1a84420d27b030118ee59b8ce52dfe30da155cbcf144a327c8e98c5284db2bb45868b1d04da0e5cb42401b8c761ae4896801b10822274155488f81ea072c92e836102f9220e0e5837690c7122c2438086908317dc2f8804f00aa11a23facbe90a562f723f7c5ed2bf62b02136c40b163a0e5c136401b8d724024155953b225a45ac31d8305041e44e4760816d00e6183c009854d0fde0dbc3fa886302fa4e74420863f0036220c5998b0d15fa2b7c2a983fb058e0cdc12a94229107220c63080411821220e1a093c9014a080473c8b93055a339200dcbad15da2ee45aa801b17dd218e1b188410a6e2acc9788a84908331346438bc323a62c623fac07322d61fd41b187f7937e14dc50d47f593e2275c51e804114051fbe9f0943311c24a643f5c7eb1ca640ac0ca8f368fd7243c0c888de8cb3179481e4041866a010231dc6b922721ba431d83f520121534290463b802645ac37486b90dca1b0470b837a8c63214c63d85351551186644181808ac30d6c4f244af86a62bea205cb0d06822ee2136c123133100fe01f87ef225501ce30c834f0d724024039916b04da3a4cb198f7b081640cc0c78a3c88170d3cb198f7b20d201cc749840b040240cc0c789f088170d3cb198f7b00e63a4c819818f13ad09b61a782ab0d7244e430c900900e644b42fc916b00260d4c136840b0fea0ca497b8693059644ec2b084af166d158635c900922d644b42fc834f002601cc30c835304da102c3fa83290d2644ec15f92f70dca1b8417b859b0ac2549c43183971625158652089b717dd102e5998bfd0682294a136c6b9225a40248b5863b055644e41a7835305521864039860f0bf21584599891706524bdc3198693059644ec25786e10b3625c4407863104da09946d4901320ee449c0c9840b142118c67528eab1cbe38dc25a8191145112be2578539069e1514282932f06ea524c31886591cd63a947548e5f1c6e390411983d901da06440a980491a651966136907b2026223c83b4631a10209b475745618d7240248b582ab22720d3c1a9861900e61584318957f25f21514282837529263abc8868f97209251e488e4631869e1ae480480730c320aac009912d22d618ec1a985610c1e17e42fb85f1108218c437283070cb256cc700854c8cb35b4c70b463185521a4c36186c10daa0ca470b8c3507ea0fac31887eb08be196440887b30fee2344b348471181d21068408eaf0dc209b434986c12092) (ReplayFast.packedGroup 6 0x37ac2a9855514a6076c52b43138d6e0b1c4a1877b22ae07fc254841283ff5424596407380ee006c9fc836b008a0ccc18981ff078e113c03989d4889f0b0c35b83530ce9104e8ab87230bd647d21e3c1ff15d90c9e35986b713e907de2a981f686272c740ffc4b100ed076e35c81da80ef006c1a58077183d076e2db81ff24f2450c325927080ef006c1a58bad008a006c1a58c2900ee076a141c34b116901de00d93f905ee0ccc16084a902461adc49f877b0083355c391403f80360d2c19986b90e024994307803f094e1a44189804110560d4c4f489cd140e1adc10082c10aa61c8c40e40418626006c35c8701060a4994107862d27f20d2c02084bb06a62e9c60a8af7024608047a940418626499435c87010c5a00fca238691094e006c1b5860f27f20dc41a58333064e0a0c03b8041095d0a0e8d38b330f8a0a0c5d8432786a60c4a141d47325d6163a0fbc72323dd01de00d834b06a6308a020c55311fa2eac8f786b50e4500fe00d836b0d721c042f892650c5a17cc9fc8307008a0d2c37680412afe1b5c36f86a103e602cc0fb851307d20fcc2c8803f115201dc3b741f780361ae4380862d06961bb42f980410dae1a840f980b3089e0c149fc86df06d60dc418380450a1a07dc01f88a90d4207cc0598327059a008c1418894864f143435081f301660084a348283850641442a5428381fa3a0c94c403f80361ae4380862d06961bb42f980410dae1a840f980b3050600fc42041f3805207ca0fbc5f10b2616440fb812b078e2364064858e85071bb435c87010be6010436b86a100360dac2f8862d0bf249941b8830505ee0d2c1998013064e0a7c141801b069659dc1acc3530ac50c9e0fb821e80830104189c01b06d643f2020c01300361ae4380926500821bb41a5862d06260c9cb7180b510690c9e009801b06960114182830706d60dc435c87010be2010436a86ed0be60c9c93286a1089e13d42df95b31182202420981d306b120262c780c9246d13d636a85f10a9e0fd491895b3117a218c07a83c70b1e49aa020c80909ea0102141c353174e30d460b893d182a0a0c57b44bb80360d2c1a98c0c8083010435c86e10d82006c93293f905ee0d2c19980132bca12ec1a98baa897712bc1a98c3511fa308c61282838b3a251a0ecc39728e62cca01fc01b24ca0bdc1a5833310560d4c01f89e880831ae437086c100360dac380862d24ca4fe41b8834b00260a0c87c81d9115227bc4e98a01008228a20ecd2eb2a0e163c2a781d9184100fe4e68a0705820e5c01f42838d721c04316926500364fe41b5834b00260a0c2a79507115227ac50a89fd1426284425d89ce85070a0c5dd44f580360dac27a90fc90830d4c4fe44f58d721b8440483050036499410786b90e0218b49fc8371060e0114420953b016602d4a83802b004e01fc06d90472bca447c0a1945d09e921064048835a7f220d4af2882a906b0c1cb61482b80360d2c1a98a0090131ae4380801b06d6499431683ab060e0114017814306961c640e992650d721c0431683ad07da153c02287ee8fe704cc3fc819f034e3b422c1c5831f611fa60348b308f43021425247818a824002189c6d506251dbe14189ea8e9b54cc7a8461981e6021a2eacf6f1ebe0bac78f44f58a82056c85d8fd5200241ec8888f91045e01241ea943088274cfc420440ba05243542a090d2864f0c1c36a937486270e3c9d18c7f2b3107665138b1f17a232b45c082c3165501160ec804504af006c199801303c907e60fc826103e7009c16641e59946279c58e41d9808a253400d40458036011412b81d900262ef41a58ba7081607ca0ecc25700262fbc009801b03e601140ec82570d861ae40f2913b06260c9c1cb86b306960ccc23b84f5014a104c3e087b32b2e25042cd92d113ce30d2193c3970a72126c6e5853909360e5c63f86ed13f221445e480a504a611bcb368ea111f618bc05986ff28a50c4e12b81f300360d2c199801317fa279c5d8425783b201140f986c30d72079489d85d504ae0c4c29c852120ea28f2189c31303b214e402283268bab083c9d583051c8d0c4e00d834b1406095e0ec8539008a1b0c35c86ed0246148438085f32b363e520f2c1d90a72011418941d9808a006c1a581d903ca2ebc1898c3c83cb006c1a58bad05821b0c0f980450d7223842cd85050dca0bdc00d81db06960ccc0098947127e1e043e18c11186e30cc8dc85c91831076e00d834b1405076602281f30d86006c1a583330d721bb40ed88e10a0a166c37282f7060a0c1c1b593f904ae0b0c4a385490dfe15345d083f50baa18640ec88352bbe015443195e903ca28f230cc719267e060401495631479175617b89430ef60b868ab95f283b3075407a81d884af006c199801313ce2fba0edcbe9147601140f9852124ca580462f404580264a940ed8cdd03b6006c952834b186207cc30a85d503b618b435c92a50d86006c1998be906a60b0c09186b70e9a01143cd8cd90faa1dfc4a1825705c117560ed92a51475076e00981db1482076c27ac01b0696280c0f984b18036102e19989e6862b014c120808683b7076c00d81f30696004c5f7833313ce2eb20edc6b90d86076c97c93f90dc90b4696a969883b7006c199812303b60b0c0f986c300260b4418a8e470b3626cc67285b70f4233aa18ac36b06a63e12168c01b0666)) (q (ReplayFast.packedGroup 6 0x3dd487290e91f8e3bec74683d7070d298e531833914e529965a58339160929260a991e493a327447978f3305aa3cd251ac93d232a1e9250fca35143e3dd416c9064946f058ca3d4a35943e0b5c16a8f4e94531ac4b4f4a1fa0b63da416d90c49427352c12192770d41280601c803d006e38b24c1c9831401284611a822f1e8d26664cc8f13029e3cca503c9871535260e07589829403260c07780e71cad27f601c803b006e38924fbc09908c927d64fa8ad10b462b3a35ac2e905da422a0d9c6b5036527d62d38ad293b7023c49449d581da01240a694bb2959257602489d4924703b41f08d32905b03b40f087570eb21a14491882c90f300f407688788d2301244ed41bf81d625720d9c1b30d223b340df8f9881c303844ae49ed81da037c77a49eb834a3e6a4b1c15312c5278e11782352019038607780e093bb022c0d3811110821d541569400817f022c01b8685017e1ca415680a690f30f64699426784ce2cca05fc8790e5a02fa4edc04d00963eea4eac04b008e3b0a4e9c053047a021a4e8cfab05ae0b6480749cfa046067c7e049c999263c0481e81a71f9926de01c8d18922708e448949b384ae45524cec0e901da397a42dc85b01d2397a4adc95b19bd257e076895e933305540a9814b1f4d18660278618923f3fcc73f891f21651ad634886b5035a06a475e4993932644741eb911093270f841e9911693233bcc9948e7e9307260c07280ed1cf5260e72780e9203d25fe6f49158929b253476a80dd1c9d25be4b7898312fd261e23b8473152d260e07480e31c2925fe72b80dd1db925be07280ed01be386a4b6c155103925ae7d18fd51d96373c7e9496382b2053478c4961809e03c4043495f81be3c2a4aed30d26123bc24adc5a319ed253607280df1c31251e30986a52361250e92d86ad261d055e0a9815681c3038476e4941804e050a49ec15303bd16762d3859d169124b607080e71c2924ae0b0947a82af055c0a58fac925302f43969706923b05340ad8f1a92330134b96458f81ea163a489c3e31b41244607c84a4921f058c0a148938e72224a485c04900721c3447ec73f0a26130c3fe48fb87d213640b1851891df1bb429148e1ad06322a46fc3d91abd23662f9860308752356224944d0e6e262a468c0e90e1a1a143968729290211bc05448cf83924ac2466c57f1319230e8468229214d22d60f7919690a30b5c1a44849a69202c2420c1df244602ea41acd01141520ae0b18f66903b08e4ae0480b846252a2146c28d101308f410d47c5a55a00ca3e0c6510c191eb61658ae08f37271c0528a708edf1c240c9880a8ecb4f9c1b195288e9f062c0c68e228e13394479246b59f3e3f840d38ece8d231a440dc81a3036a3afa348c1b30342067c763439988a2247200ac0150376409200acecd03823e62006cc91096a003400a83988c770f4c223891c870f11441c3460f9de6112485b45eb8896111c7834043808638f468f45b783ba004c67845b5827605aa2c8c5d107d63c549f2458f87da12922b3c143039d158e28680768aab03dcadf44f58a0a153225fcfb5136112ee12985b48963455c2e982c706a64efa257c253067a1282227c10d25d9104e0279050870f037448e431387de1b5c36e896b070e1a82170c37f0f4e1eb49a883b485a307c41034283847200e40aa934a84af055c0ad815d1e65027e04c809f054507fe214950683f303e41f6948c83ef1334a81846728b1076e1ec95a108f5049e089953480e70404a2c4045899a0404093404185fa33c201fc0810e11006e0fc860c8027004c02280730082095c0ed81f70246006c1a5833315fa3044052803f0e9e1d9c3e08199167e46e40b68b611832330c29a8a8e807f076c03984a90082095c0fb81230d6e00fc00d834b0d721f5425e84ed0dca1b0461a8283255d01169528041008a006c1a587ae80e70104022801b069630a2020c6b900360ccc0ed825703ee07fc93782d104a61adc01f84130952010436080730626318a039c6b900360ccc01f81db04ae07dc168841300821b0400985350952094c16186b700e60b84abb82a9089e4fdc1898ac4889f0c4c5ca42e185c21d92020c6e525f20102168c0451652095c16181db03ee048c35b803f00360ccc35c84a9089e2ccc3148865166a155439184bf0ef60b42227c1db04ae1adc0fb81230586113c35c81ff24de2c32227c553072e12fa0ffc4130a5607fc5984413808a07fc59443c785520de20fbc01b0696280c4eb80451462006c0ed82570d6e094c19984a903ee28fc189c5551bd507de00d803f0026076c12b86b70d72185425483330d82219451e82c303ed095e00d834b175a2bb40ffc4b10025076e00d834b04ae307a03bc50f1cc64fda039c3551655010609186b7058612a40208566802700fc022801b06960ccc00986b9254201cc5048c2510a230b458181230d6e12a403b8c350aaa1c8c3bd87d32d3207f41008c450c52560c2bd40778d822194723892d188901ce0098bef00360d2c00992a1007e01141998ca300e62cb451b81ff06a61e6c8fd877f10925a641008cd110ca473c66a40738026006c199803f0696328c25486b700e633ac2aa8deb04a62cda039c3530d822194723859b0c7500fe022801b0666004c17b803f0dfe01dc039831303b62fba189c01300e6328a0edc6b70626277451b82530952) (q (ReplayFast.packedGroup 6 0x1b7c57c46cd8dae046c0b486cd0dae2d2c08d4e0b83ae555c08980328daf046c0b483f30a361b7436b8e0b1c36014426a8e191c1e38344504e1b86d6075a705c36b03a92f16a87851b07e62c22380cafb208e3e548028b091c96305c081950f03be058c3a98bc51fb1126e02691e48237126c9b88701023607541b1834c8013386c7ca90d71c160022380c01324ca126c3298e3d25d618b438086830d12393c9fb8dc107fa10dc1f7805d27a9393e1f9935908ae4f5271ec65324ca004cac2811b1c7a390e72181d09c9703ac07690b89c93004c28d4e4782ce53d2572c04d15c9391673781d08bfb17f4303846889374be424d49df93be07744e646cdaa1e2c2224dc49b02361dbcb658a3a8b971aec2e586e289370de408d849b0ca6130c36680c7039a2c542038fd9200a411c7ca8ead00e61c9e90c884c8d9b046c24d8443033a1dbc4a69005208e3c3c60b89da8937194c716849b080e253480290471f2a3c3c86b8ead29361c9c366490b8296242a08dc11b13bb072c1bc411b8236330473889dc9c8704ec26c96430a3538f6b6d8b08937326e466f44179d5a3e5478784171fb1046e08d89dd01260de419081c906ca0604016926d044638ee86b8fd905d6427a4eed3e306f207244ee4417882e1ff24eec94d13b92d46aed8b508237046c719c1c906f1046e0098e330d864f8c1bc83211c76024c57c81810db2046c27596911c1e4cfa71dc0e113bb576c82389dd217d26469af89909c6b42bc7e082e9214d38ce329850926b24f8c717d5db174938b607a96d89c3f387c37688a09c57136c0eb4e1f8dde4b0270cc6ef1c31386e49e81df02b23db270cc3231f661a82001c0032825385e2968b78815702ac3fe4df58ffa1cce39f8753127902ae3a0874512721ccc05582ad12cd2e9651d852d143517d68868ba521650b9e17482e71f7910e6abc93550bea10e26f6c3d707312c3e5b88b0e912322442804deba65a576a6f1d0bb1b97111c85b4b5196a23c3a4f1c9e3201608c480e4da1a62e33126afcc8b0a6633226a8ce6f03a535062ad85590c0617ecb2f4d25a9d2079a68fc5f10bf20a7a586cb0d055a2db268cd3f103a1341e51d852b1461340e94283309a0353cc5464cf78c2218545994cd9805202ba66ace43036e38ea56fcadf1fce06dc7d84cd1a08e3ab40c2900499270fdc9f285d0982b3054887447188e2446a648d4f3002920a61fb8828990b541c2a54c77835e06ac7654c6f8d7244b22f5c5eb2d6d31b607280a895bf069456f4c6b869a0dea0e0cfb103823b8a2cec59d16650a5e14b881698bb039c07490ba8f171e2c8194bfd97fa2ba262dd24516e721c45b98f2c989b39040c78f1e988b004c1a6494d925a253261ec193032238da616c0130a4d27764ee8fd89847054c0a68f1e983b0f741eb9104982f054c0ac8f6e982b11447844adf83563e8a569cad3030a060c7134a7794ee3ca456f8fe294ef29dc56f81851c5d29de53b8f3a98270dd4607c2490e9d30367ea909b05d6434a5ffceaf2092063c7cb4bfd965a063c5954bd598fe34cc43c83d11bd92f3606f80e51c3d2f060c78e7e977b53cc1bc4bb1807e0dea5d3d0431d52063c7c849c7a0523ec4175901a937b271c0ee89bc974b195488441f583ea086a004c00920fd2c0e0c181911ff929f65458a61067a29f257cc523161126ee574861b15f2060c581492d81d624b2021c043137517562ea8b81248506260c4818b1d252e062ea818316e7063c7264b71829a05647e241bf9fb63f0432a8fd481c306fc0704b6fa12e42341748fbe96c70bb417590d096bf3f347df82e71f892d7687086e296a34ca47564b4b8dbe2c225a4d04721de061c802425b81ee15e20dac25b1fce3ec40da903c965b39fc75786551d51096e12d8fff03523e8a12dc1a304b51466038806d0a312cae7b28f970caa3e424eec14d1d5a27747874b23846a4792584d11b217e19548914015802a2c2476981a71f452c6e1e99262962f5a248604b1587e61292589c6530ab2155cb6e8d8e9623004c2944b0f9d523f544ee8f0a961306840cf8eca960b03cc2bc49019202411a581cf650caa3e5a4e7c9cf1fe52406480900495b331dc6a84903a0863e440c190008ff32bc481147f395b21fcc48187f88edf1dbc8234afb9f2a411c0c1900495f3186c57481831f212bde2e0808695e33d940c18ff295d345f481149f7aa4216140bd8de913ed10e621c936707fa0fbc4a7838308bd243e013890e95cf072496b4a9daa36281a200c43900561004946490f921e074254dca9b153a3a3c0c28ffa953b061c54e4add95ba4082567c17d0e1129565678a5495cb01247e84adf8306063c7244add9cfa063c7b14a078be6180c21b47c5a7ce0cac3e249878c0a5b9a238c987140e11c45554adb80fe01ec28b4ad98fe63e82448c3d307c242d2018c031043d1dbe4488f2b030a38ca3a7c16906111c263b787090e9e57347904ad39c8a063c7914acf9c6a3a440c78f78954349446848d411a06060c6834a9f8496186254ec1931c952a6e8178e5b031a3f9254bd33f064258f2546ca97151a3cfa54bcf77032606447194a8d9dc2396a52ad0311e82065472e49998ca629524b1c96313312956a0e8a54879b0fa41e64a35830628d253bc1891cad29cea3d81d694df184435393c5163529a60f986a0870f) (ReplayFast.packedGroup 6 0x126c5b985d4978302f472e950f0ca60fdc04085d92b0a330408d96db162a472c315842716e7148c37e955492d7308c396873f12d604dc3fe81091e590a5e329811b017a39745b98296944328840ee89fe96e70fdc660950f0a4202040b184350bb2148c37696870c9a192caf347279f823fcc73f8f650e4e42ea14bc11b0a4202f472e950f02d20de41b2865307ee02042ec958516e6046c604862b052e148c37686fd0baa08ec0fa85892b9e15ea5b9c0bd1cba058ca874b0f811e24924c8c8ad132129a61e991e493eb08d446149c99392063c74382eb1ce927760c78e8693933dbc1758f5e915b2f047b240ab833a130c45690231e86397c7d883790156072c77148ad9306258c0ce84c3115a3f0485d8e7f1cf624da456c98312c606742618379039622b458789378a7e078246fd03f11aa410214bc40712c6067426188df2046397c073829691bf237c7e08e7f1fe6039463b48df81d624dc46f81de926f03ac78f8fa31c82378ca4d48df8ea61cfc3fe81371cf6042471048ad8ea61d5439f89390e02530473d8eca8e0338dc3fe8e408937260c24d829703be1d4c3aa873f12721c0478f8e7b1c6d1c063fe8fa3115a390224dc9831faa410c63b900088ab0ff449b42979e86397c7f387011f6102fe4b188032086408c7a190291cbe3f9c7d888ad046a012439488df0e7640fc03c9058817b397408d80bf07e63024329933509863304b6d851b094a110c0b1842b084e0a5c0ce849b1c8625340eb832113ea148c37686fd017a135c22a95888937397405f82970ca65b6c0ce811b07e6330425284270a36058c0b492d118124cd426184572cde569424d89dd139127d67458fb093932dcc7458d608937266424d4297823602fc32983f31cba33042528427080e146c0b181692db64b442218c09266a0a5c4fa852323324a444e4873693eb194c05f83f302364cd472e8c0919825b6c28d816902c60a5c2528427080e4b44221852323322b7c39bc9f50beb3a34824429787e6129422c842b0a461bb414b8378893743047ed90491f2e03ac6fa41bf8e7e1d4cb6a40bf817e148408d40bf817e046c0df84db09aa3974660852306961bb437e8a69015d06fe05f8e5d11f639bc20384c317fa06fc2988d04837f126c57440bf837e1cdc05f8e5d15d233040ce811b0092130c0a68e47165600e43fe87450e7e1d4c73e80eb0bea447429f81e6983b148c08d40bf823610c42038e5d09862ba40d58ab515d206ac0a680490a7e4dc485d911d2212038411b83dd007a02fc39091110e8a0fa43fe8c0916551f2673d96d48e6f2cb40df84c315d2260c0d58e0f27c62cac5fe8df48e371ff444f8744817f013438d80670f561ef43e440bd8e6e02fc73f90b7216602f477947379d5e445c88680bd1e2102fe5008c1d046e02fc00381531c6e3e3475d80bd9316022c39b80bc800f002c34280070e1a1cc43da80bd13163c0a05fc00b1f1e3a9c32a8f0702a602fa746ceaf1f2e468c7884de392721d54b6a48919d4a063c7c647c986fe4d441db46559f1e063c753449b93262cac0a98039165a260c5fe8655093642ec6f1853f1121195688e91170a7e1f2224dc2370caa126c8884e8b9006012472f8f432092408c81f814b0ffa08dc073919a8b5316a41cd4e7da176430407683e10e1a176c1169055047642122fac2370caa2464390911107ba17d4218948e9cf71d4c3aa873f1272518409b4e79829a077a72ec11b1c97004c2914e0f95d2130c707861b030a06fc63bc14d021222be47481368e4f261c3fe84770e4d1c063fe921929351b3608488ae8d334854230401b8d32006a08dce0d1cba1b3408d87012a1e05a463b470189861b3472e8e4b2a1e059c0b4816315be1c0263bd29106f1070663b81c09ccf576c71ece3d137d39765848e4b8d9a0fcc28d816906f2058c0b3811b25222bec7254e5b82264bb272bd04703563f625dbd2cf176e1742728ccd11c972b7c4df4bb78482472a366cbb70d9a2be636f83788d9b1b340098af89c1f2ba40d2861a976f392c00986cd0a161b0c08d8af90db2383c5db92911201392e1b580130d9a142c361811b09862be436c90471c1e435c725911b217e4be45db8c23046a3e547ec803900921ff43a2873f0e421d4c23c81e69c7b14c451d4ab599be078c55a488581be2212492c0ed12492d1e0a98b469367054c4d949438c2e250a405c1551015261e07297248183038c06042758c2a09d2457c14d115d24762fd89868cff054c48e43ff8ab219fa1d0c3ff0741366e3239260969709141034969880625a221fc3f3087d1df63d9877c916703944594b4781ca56a2447c6c5168d1b36706850902362d2c02886cd01ea23044474d7f9b3606946bf488f9cde0de44478e3d178b411c0d290048d9b2d2c26c8bc5023617f43668e6f06f238f49488e4f9e1e411c0d090049c7b26fc9488afa96972f14361811b1c9e115c27584ad25f24dc471e8b4a9c9f046c5e28509098639447274e5386420de2728c7f302fa0c8470d4e4f8886194c7078fd925f23e5420b87fd01f24fa4488842f0e8a442cb4387bb08aa262c88a4e3da3d2240270dced7036206ac7e54d1da0363efc0d38eee978b4be4329850926b238ba5a5d5db137d1b3636e86cc8daf061468e46cd8a16577a08dc11b02d22f1408d86cd009e1424460801301ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4be429183af26e2576c52043af86da148c221819d0a12075434c94f326ba101c5a843958a46038428489072d950c56548835514f50c0e2988ac68527075c19081d083b3110433740e180261624181852901c2076433895071d5a314c51280a51639076607085090d861624181829309da1b7c9d580130a52246c86b907f05b22f3a070c395060614243618589052655fc009852925f20ccc27680e10ce211aca838a01062a150c0ec8aef17ea0ebc5dd41d982463e240ec8c5e8a87283c52389f3111a276218ad2c92246246c85f910b1d5a20ec298823707ba039c38a854302a6063c43d91e481c30e5418185090d861624149957f002614a497c850b0d8e002419984ed0b9e16e436f93ab260e166c48d90bf21ae41fc11a815505b2202c0708793062a08843bb80db24650e5618185090d861624149957f002614a497c83950ce2329c009950717e629140918f8903b231a21cac5090d86162462283030526004c29482a10a161b6436f93ab072a315c5938bdb145e32dc052859d040239a455b95df2a764dc43f94395988a1424361858906060a4c36f85b90b36004c29492f9148a57dc5df8c0718021bec2ce835d15150c0e2c4844d060632742968c728607162422692f909da392c5d283031f2a048c5f44303923614b40918bc281c3435c85f909f13ea0c0c025878f0f2a1d7c97f943704d2250c756839526e25bec07c80e10e390a4e15086bb0c460a4ca1a85ca8b3b0d8c1bc45938c2e2cca2c4c01300124be4651852317de57dc5204583858224fa2bcc35f16cd11c60fe94fe875f22345f44293875e1aec2b9927724fd02ae1a98c36801302ac004865306e20db4b6f82930aae15643298d992a4637ec29f895a8527194cb6f83f30d1e1a6c28d816308e233f448e4285989a3ec2004c29300120a1405582a90ca6004c1a584710af249945db92d12d96337c0f1895b195230845e889ad163d15e637686ff0a420ff4144867c88e727747b744219d5237e48218f9121a622ac83d429380120a14055801325f20a4cb6584011a090a4e2908009002633042bc80ab0dfe1bb4329847105124dc414983e50dfa4be41b6834b06e20a1421089b90b1257fc8cc859308e6288429f9245203645bc5b185828b27447475490431f22063c4cc45898156194c1fb88292a164adc362857b09a6284a2bcc0090dfa02ac1b6841103ae075471584d51c3d15a60278b0488031004aed44398b263982200d4f315f50026055840106da0dc414284392ada14a400490fd0a52411cb6581b11581002634c80cf21ae43f4b6582e91fb2071c73783812d3a5434004443988020a142b4852326e210e22b4c569080202ac1b682850a463c3c82390fd035a10e44df94f325f22bea2b4c40101560db41428699019a3cc4291843888e31e6401f851a880302ac1b684012ada11c42b491810a5233445d245698ad2059c737800f03a511c6055840106da0a142bc8529121a11c22bcc0ab06da075490a84012ada0a1429493e30bd65b2caed8a1c88030a142bc840107de16249928944880302ac14285790b123e1c992852308011626055836d0b1253cc9f185688b13148c0e98ba51cde2bea2bcc0ab06da15e40eb84108af31044055836d03aa53cc73785698a4638ba22ac61329a64e5a168c6b90a350a1632980ab07e6241c1b6828505a21154009834b0a3602042b4817c88ab0b44055828529e6194c1f9935d080e130c22a814902ce148caed8fd91f2a3ab48238e5701ca1f222b4c0fb03ae033c15e445585a20a14291865301560fcc483836d29e60fcc28d93e31cce1b0c07d83f303ae555c22b966f0af10b461f981631c9202ac0b18051197a090c14294f306da0dc42918e6f0013576c75690fd208e03940d88008850b0b4414280ab06da15a40b384548ad302ac1b6828505a211540e9812d1ca2009c798445595f6074c71e42d1850a02ac32983f326ba058c16891850a350b461428e6f208e02ac0b18051197a090c26c828506da0dc407d834d05a2340c9b881d50f590b4657d8e3d15f6067475680e500110a1632980ab07e6241c1b6935d07fa110c20393350856109c29186ed0dfa004c97c851b010200fc0b182890c9e07540d9860d050a0b448e5857b08aa1cda08dc1bb1db502ae0558c1d0ca615a46c783f302364cd42ab85590aba004c1068e112dd616722b4c653023602aca8d86870be615647258c9289371bfcb1e44799c2e2e4205fc8e504f209f477740bd87a61c6a055c0bf1cba02ac6608e708157046c29080bf017a3974a87816906f24a4408d8e5d017a0fdc60480bf0ca6543c04085d902d20de4ac2862b080e0c84362857d02c60524261819d0396253400585230dda1bf454b93650b0e192c2c482072db630344e389fd015617ac4c8865513ea0f4ca5840bf817e397466080b50ca602f408d80bf1cba56146608431086a307437e80af0052551222ac5d10c56324a14bccdf03c6315205fc11b0a4202f41fb811b1cba30243298455266e27f4ac285691782543c0b48379010217640b1814919820a5c2618407017e11e456f849b1702148c2c482990dda205a23cc9830292194c00a800b156a1c9c24d8ad3170229dc11a943d08f225ac3864455978202f472e950f02d2194c1fb8163029256146608297023630242618521080e18ac21d8455002a) (ReplayFast.packedGroup 6 0x4c8418cdf2d9a32a45e8938f163d130666e8075098225ac31b8ce08983130467086130c6648dc3fa87e913d20ff43b988390fca0aa4aba44c180ea14945988c5f014a48dc26087728c6f1fd43738b908c2f43b42658fc88bd31ac4b3f4599802626e203ac7af0b32004c3d7807519c1128632482b728fd01d625080750c920adc2f4947f0b3117a619f8a552c59128619f8381094116660ee8cde89430b1c99085e90d622d5a03ac075069e12846208c430c661c2c421870f135a4e5a250c4a119c116062bc8cde89430cfc03a8365094113e6352969f107220dc8fb87ed0b46160426486ca80eb1ebc03a8cdf0e3a01d427c8cde80eb26b403a8599188233ac31c94ab168116663d7863329562cc2250ca4f0c2e0e04389870a80eb18dc03a895b094233fc6208bf70d6258b2250c95b0c9a28cc6218633058e0d4c25095f9049e48a42cc4a33879618cc309895b14aa468453b80cf125519d62588831272d01d64d680751466298c6678c43195e33ec1a9867494c701d45198a552c5a1eba52ac6b10d5a2fd231bc3810c6d293e6208b9f2c522fda519c6c10d764e82513c4191f6d172e2e5866e90e321c4925407580ea1442502c3652c3123d60ca88f493f746fc6ca46d79b2a1b5c6bd496fa8523622487cf7b2066060c7fe48dd91b6408a451c2c726411f8e0b3958a8dcf0d6c36dc6b12a21185e31992da8ae71b6c7494317ab9644d418b43cd8a5237aa1c3c8ad2045088645190ee80eb004c110834f06ca0d8c3738a7d06da256c1c38075079a4be438443cda6e2243c7984387949e28cc50295c9144d01d6009895b27c60aec7388ae72e3a05b41b6836f069e2a34294883f00ea0f3453188dd22ee0e1c4058616870f1a44546896313f6194c363855f0b8615cc52a842712de0e1c1f087e3045a08e48434a7d8dce08841b1801303b229f454a851302c6059c54b8a8b00262a4254bc1d11c0611349754a958026256a545ca4f1466281465d8a2694fb05b41108363069e004c67087e90f5e46ec64e46178c2e40e453e85331711185e30b8c9d2b92333253ecb7b2de2323a373c22106c60d941a780130c6f341c67087af17225ab419f82550c6e184c98f461b8c362ba40c28b2c8443555c5458a7d0db21b4c1fb86df04960dd437382b70cce0a842e185b90cc619746fe816303a64c541108d41267e56241928323275607ec4024a7394e6075253ed557151648dc3738a7d19d2004c2948167057602d468387f50fd23274a398c5e8dcf48dc5458a95246e2a2c37381d5019e1e642894a9582c6586401f46e7a46e2a2c51b96190dce0bd415e4a7d857232f453e4a918a461dba545caf906f205a4182892b082619c40098a8a9257075449581d69517148c58496ac81873d140614a7d8c8e150c2ff96b50ce517fe2fb85ff0cd129ee34986e294ef0d4c531cc2b0a66306a389c6130e2529767258510948f0cc41a641b79fbe06dc7d44a2f8cfe055c79e4a21845608d484240dd979a037477148d998fe0e3c46c49fb807200dc71445e5846a08dc86344b39c5212cc73245c78bca171a3c0c7811fcd17962f289fa8b8f179482245c58b8e1714043438587da0e1250ec53d1fcd27ce4f98a7c9427120c323947d27f5283e8779645217d282e433802b1b65282615b94f08db706bc5a346d58db61b5435049fb8a76410a4fccfdd0d6700a4a8641b99fce3b8c0dc903c8343068435949f394c60cd41a18a9493231c9c4c8801313b3337c0f18c9c932327cc4fc87ef06c659243f7817706c6341c91b8a8d015e01eca3d86e692d725ac4ec899093f32d2468349f38e4e1ebc6838ce1067e43ba4f4d13719c1277626483d509fd276e911930a93b325ac1a2834715dd26b64d68347067e2bfa4d6cb430676310a4d2c6b111ad20563198814932327cc1a189d892d72d0c527834117f1256e4b5895b0686359a4b5cbf9175e0cf4577495b96860cd4621494585ae4f324a1c239269524a607c892884fb09f413c8eec927f037c16b94909253541c94293489237282c4fd833513c1244e87788e5a08e064c75648a3a08e06447ca488d8c2618544f04339a53627e452e83391411212606f892890770574489482981f24cb2405c6af0d5a1ac45e947a1918e578c3d083088f9309641b091fe8b27187c2c947ad868e2b8a3cac33d068627a23c9c1dd18691e3e5b281dd174512567c586e0891f125424780868e6f020c68d41f183e25432393d0470a7a447a359c0df13b519d635982c70ce91c760ee8c428e3717dc2ff866e8e2b33e4a9144e98c0a1a747d984e8812f4dc40599507012e119237dd66514851a667398f5d031e406233ed6ed01d634922bcc1dd18810c5618a83570af118d632386348bb308dc1178229209909ee75d827b1ebd172e32285ca8bab0d8c0e945cb83b259c22cec5fb0be635a433440d381ea034a2c4c0f910910ebe7e98fdb0afe3efa1cac3d307b244020ecc3f707e619c20d9c62703b1038600980e10a463832070c013072a038428585090b120ebc1b68dfd00a2013c451858503650ebe2c480e10a1614241d74589872a0024070850b0a1232b44d2836d1cc6292c29192f917ee2e7c091835b1f01150e027805508c10ebe1b695571bf90e56009839501c2142c2848371057637f44e980510a4638ea1cac01300120c0c07083950012)) (q (ReplayFast.packedGroup 6 0xf840e3896316de012cab0427384c601dc06784c4842f1514373412186c6048424095070a4e1e72090c64b2aae213c2a6854b026229cc29380cd018e4dc48b6889518b60f0410b8175006503a6462870b23ae2e345c594ef171d028e4628567106e1f5441c87ff01d2028c0908cc71026328a090c5a309f209d459440a38ace20e43ff876919e2332459c861304a20ab43b58b3f04e6196c6738c67014611ac31595d1194a0e3c254927481d3159c41b87d510721ffc3b48443131a33ac676898f166a184c12882ad0ed62cfc13992b304ea126c32d8ce3014603a411985ad090218acae89561024232822e0cb9709ee2e1a2dbc35b0c820d9e30f91a085bf1a943588be4859f184c1fc86a505bd08665c782cf17c9033e1b195571a1a033c1b395b7043205dc70583c112fd131626286a50c26114c37a88370efe16dc5aa89a716fd16de30986a508a60b7a262c61317322fc431983450bd1126e352969f128e20e42d1876918c62cd459e8b9487f30d141a38aea859f585c4d542639c2601dc03a82cf093618fc1b1853317ba2ca45c3913704b2343441c83f917060adc3248b850f92316414f921d26e2029411d83871a4239ac13184c487f3126c2998bdd165244dc41b877f10721ffc30f8b8712e6114c1fc8cc7192a160c17b856327ee1ba4154859b2b39159e89b8a29166d126e2998bdd0f2e2ca222cc45325524bec57642cf80ee2f0c63d8b190c3e0b3c5bc8d0d18e604bc09184a91aae49a2167c6411632187c5e186b1059e59fa090c38f02410fe61fc845316760d045f94453868e0d1457643f987f22f746658cc9198e28a441b877f134e32521fcc7e90a6632346458bc3145220dc3ea881318e50b3e64683471631095605980b526e2009c03d856682c32f9c1a08b2e80ef0954614807500ee177c167864f019e1bb41b28cc32c3229cc48e8a37022605842a4849b06e90b3e03a80770bbe09548e382cf09121894323854d2c124be46088afd014a2eb41fc8c1e859f471c0098829186e02d40098afd182202946908bad183e30e45b08b3f095213c41678766874703a4ab042558bbe01dc03a8453002620a48e380b50b6e12243128b2523be15341d192f906aa0954201445388a6004c3f34453802620a48e384530a9202d437344538fca194c2e091c7002620a405a86ed1986316c97c8e6f025e04c49fc8d190a9a00b4013803f08b2115c229826106f6359497445c1802620a48e386ed02da4d9438c884306661bfc37e9563062e1704067864f06ca382c48e94e68b832e645b685c11725210ea04932d080520a656d923a8fcb004c33c479d8a921b9eaed93e319a1177e2ef807700261b9c3f3471d8b4e29ba373c0130a66238233cc1dd1949170627890368a87077459c43a3802607745cc42138fd2331a03bc077042630ea18dd0331d2606147fe4213874601d4109831b2b76033c29383652a0e0d4c38e4403ac5623d43c5431b819e1f94201840506ca330c9b28e0a8427084c03b86e684ab0db48d4421380ea0e8c03b88430636122c240852706a62e6c67782550426150c65f909e8a87143c2a185c1025a00b401382231fde40640c280b11ce517065a4876f06664baca9692108a874d94414800f04461a6218dc075074601dc4218b9b0a96149c33c854d0a1a213c2a1831b0b82230444a8351019a228c125859b06f60ccc5b5879d23ee239a451c131098e228c1b68f310e11228e4dd8cf286a30d4423045c1818e54cc1a8c0b903a10c6e1a8854d0a1a150c0b687190636595c3ce916d2d7254cc8cf862f016e072c46083c72605085e36085c1042e5152421c64b0d8256cc421848b0902121c46085270a922e6c74185c128aa085caae83331145210e32586c12b66152c2a685270a1a26a446088950b82515410b834d2ab91c760eb93f111511b9e0ee8cf48cf3191c4d486270912150c427938119d101de1d1807700ea19d62448c9b0a4e18766cd9543107e4edc9b888d28bbb153437494e306f101de03b8c37198e0cfc38e407780ea0e8c33a8c2900ee18749c488370faa177203bc6e7272e19e4418850d1262174c8d6834f06b62d84067892b00ed20f623584548dcf0d1c57e46798c26153491d846b090e4e5c41c87ff1642166c374889d060e0c14140804f0622074230ec6af0d4a309a2eecbad1872204c60f44f7972a13e45cc4419895213da1d1c5dd07460d349b043a39c260e8c20c85df8bbe30a220cc8e10a661f9a1d1c0750bba0e8c61485df074718745c3833f04aa0d5420c8973192a0e8c35782c7107a331230ec53312d60d54b2a8c7289ef0b0c35b93128833095419f83550dce26b430e83fb1086106427b8678935b3144357967316151b9e19f8c7118960b1c35786e692d70cfc65d8b7490870cfc51345dd9c26177470985df0cea1fa62998c888ceb0cfc33a45dd8bba30a23f3c1dd1991177e2998c188bbb0b1c19f8353096312c42ee85de8e3b0b1c1a991651945131e1a6837485e348a43f692af05e2131c3674713a796207c6cd46e78c3a486a31bd63f0fce09d2260c64b2ac90c5e1aa831685df1a4c37240759a0e01d41b184c100260d2c84196cd27ce32a458f8bd10402083417744c1898218dc326d2370a4654fa31bc4c10fd2149491b8c5f0c8e029404b8eac89835ab4260863700e918e62d392cc8c6f) (q (ReplayFast.packedGroup 6 0xd8c04e836d05e63914487462da16e3bcc85988d51fe5088e111821a8bcf17e470344718c8e53ec337409d806a0de41b1809d0bd2004cb03868306e61dbc9b881d1027611c40ec851b27223212238c5490e4e26e204ec37b013a4be42f4862500261bf4238926f0242316a238c37b0bd21bf4009809d25f207641bc8363006a11c409e84d52942179a238c09d25f207449b88c5a813b0de41b2837b006a17a431280130dfa11c49378b250a9a048424c809d05f739bc62d409d83a2138c17d8d0b013a18da238c5e906f20d941b1834f006a18b40998e6f18b65a5c00986250b8e19bc338863519be11c4322859b08f20b043c687928c5b0744271862d10b21a8c685841d0c6f026c1ff462d802618762e389b88bd30de42dec36318d5088e2de82228bcf316c37696970b3a1a840f98cc1015d177e80181851d551776098812f00f6528a173c6b505ce3f0a2e0c6c306e516fe377868d095d097e12f888e8b6339b47ab818f2029163636283c88acf1bbcaeb41518cfe054229dce6f0e1113fe737940903a1000e00181e683b70dfc0ed44f98d061a2427244f788964c2a274c4e300aa1b149b78e7684ab03d40e3825489bf0f7c1e99112800701243a987570e7e000c34244c5898a3052138c27117e11316223844b1e09095612a84e2871b03d412a4157a5461d3a0a8c157145e0544789438986c64dc40eb425783aa04f4aab81fb1c16356c1c684df2aae0a740fd8e0b1d020f0c1c487c082ab26cc12b815486a348942d8433f87761862179c35105e60cfa1e3c2230d8a16341e344bf95c6077457a425588ae0952257c09309350556813815502b23cf2241ce1d09063b7a251c23104663bda178c3df08f64834178449ba6ca39dc09e81808917142c2848086890f16fc57b4483831e3ada238ccdf03ba2eba22ccd751b1111564e881910326389c16a8e24884301bc036830888070d0419b8afc812b302c04a8cf0880333c41fc8c47255220dc418877f22ae584c4d38c2487f307745b343c78ab256221e0d0271ed6063c7424373826204bc97c813885e30f7c27f426397922f2c5d48b4f136a2f1a12ac3e7094505860b48512806b098c03a8161006a177c1b1834b06ea59243c182550026578c20142df9652029462c427183ba2eb2131c539006a48da0b0c035246a098a04ad29b17662d6c5b591f325bd01a63558964806b09c41788161006a0b7c04a853911e20f1a01ac0950a721fd404a837300d20d0401a83c119e2279c6174035868218b41fe908306c60d2c25f87652c9208341fc8cc7198a00d45c343f999a644f464c4373812a0f1c034908306c60d2c12a8765041a14e46d091d318b105860b0809505e20dcc29c864c86e70dcc04a4161812a14e43fa809504e20bc40b083c799920f0629c81dd0f5d058604a827105e201a41b9816119920ff429c96ad0c66185466586f91072345431c8cc50c5612fc5c382ad08aa14ec1e0433f867e1eb21e0c51122c509c604a83c104e2189c241864707fa14e41e3852b00260d340b082a1089a376415d860d1a9e4a1429186e6878f14e43778627228e191c1fe801309d2113430682bb04be02bc29195d484e3025429c96ad00260bc413886331652332c2578c2884e30254009853904e234343b98523025e1002138c3c105e2004c0b0863316522f746658b87270e1ac43b582ad107233148d987690c56166c238827087830254178801306e714e42928b2918b20294756953b03362bea12ad53b04a905861fc816086a30bcc9dc8bb485e70d0419b8345160d0bc6295809485bf120c30e42cf9bfa0dca13acce70e22319a139d56d18b508660a981e6824302cc05a95072ada5824015802900fe01f433886452ac6175a04ac0750146025403b4097812e192c090409586c6004c1a587832c920254414840282434dc4a83953b06a2153208fc5a30c6d033e3239371107e025a051c26300ee01d4051867506c6033cadd82752a9d033e1b180cf17e62e6c6798cf516760bf41ad8341055a437c857837121a1033e1b180cf0a1e04c45399371173603a61ad91a8819f555c44e85dc814701d403b82630cea067409080a319e21a940678be3068a0b0417e86f7106e20c43bf92290fda174c4d3811f082a25948eb83e30bce2e3448482f2819f33c4352836317de0d1416082fd019e33ac07485c11a1a1dccadd96192ada319459b964f2aa103a61ad91d705e22112067ccf10d4a033c5cb85b7166d028e03a807704c619d409080a305be4e2441b88310ba646b40748be529de475c5f080cf16a503a616f807500ee4e2441885d3106e18cc1b18345043203a43b98275055220f42a6421985be4e2441b877f00ee033c10c82cf134e2df2051c07500ee098c33a86330c2604841b1827301462fc45f686a50b4613e419993ba814701d4319861300ee0d144d588390ffe0f042a6846b0cb60aa43b980a287830d141b182750147028c27b4275998628dcb0c412180ea098c33a812104ea331a090c07500ee098c090867504ea2fbc67582c1255220dcae38ca284eb184c13a880f0e1e116213ac63300ee0d8c03a82632aae09d4235848b090e196c46083c684eb01d403b826302421b1c42583632aae110c0ce884f0a9a152c539850d25f203340638527118222542038379044a08f412182a91e6210844b88c5b133a) (ReplayFast.packedGroup 6 0x5a540eb931504c20f9430c844308ba089434889930e1a558439f80a50e01001e00d81750026025c11181db281200d4131834b29e6576c9b2950d0176147438c86fd0dfe558c1d5836d2352555c3768539033a15342da82fb027a071c0c082cd0112255400340bbaa465ba45fd4007801638040aa89fd0986001c13b82b31cc62f7c1e7821f062e2f3432a889104f60dfc3a987570f6a1cb434283b70176128c689431786224744678400781f605545b48799057a4744b338225179a19544488443000d0bee38c95572d2a075c271849b08ae0f9c2c641db806a076c62d8afb0a3a55b210dcb0303163f9a0edce6f228a02820bac2230a72025c00d8035033a086ca04826306da53ccaab95db05f6141428185070a8a0d347318ba706460c940ba81770a4e101c42d8317038e52842b584d51c3217ac35f855f07420cfc99383bf0caa076c44843bfa082076c81f433f8016216c4c985f508f61f2c3e8875d04f640a47a1880312d90c5e42d955712c6075c98a83e50c322a7c221822504862dbc4fe81fb0096558401983bf13250bee1b69557281215342da80fb05f61bbc19183251f6605d40bb85270902123420e842b1d46274c731860d048607ec32886c507864faa17dc36d098d098ea798255862e1e2a10dc09704aa0db46a8821a84ab088c01a837506c60d9405082f3121d0286737813109fe4be41b993b50142138a111c097003600d417d822304aa07241ba8bbd2bb646a48de8263006a025c00d82fb044609540e48375177a576c8de80510276148c00989b90dfa171c700821723a214848249365084e5694a8695b5207e296c80942178a7a085a188d5b51962412212ac09700360bec18895db062e1e2c8de8097006a006c17d8311062e1e2c1b681d72352073c11189b904c609542e34317987a397c0ca8f42862300d400d809705f653cc111cc5b15f6392c9b8969703aa0d8c4dc822301390bee73781312812451401f40dd979a037472f4263801202aa10dcc5b2e32075210bceab031e3e4a103c1871e5907ce7ca9005031643ba07ec62d217502f667881dd186d02762e396970e4d025e17d85e90dda0de41b2836306f600d4261819d012e316c1c395db0392072c37e86ff12c602740f985390a06141c10b851d01fa4d9438c83112afa089450080bd09a6081a05ecba7001624b405e8b1b0ca907ce04e85e906f60bec04b837910e2004c199836506c6006c01a800903e5081e26b83c70c6d07ce67883f9062e30da04ec37905f6025c62d81cb001607244b185e906f6576c37f86fd070e1bb41b28363006a0674271809d0a7214749b2948f078e28044e389f5189a224493183db078102761bc82fb012e316c0e4803509c617a41bd95db0dfe1bf400986ed06ca0d8c0f9809d137107ce9b283c6812f0bec1bd85e900260de41b28363003600d419f83ff012e2034b4b8afa812f4dc437683330a961bf437f851d016a54ec059809700fa07440158029004e07cc26a856b2942558c103821b0d4217ac96785972dd2098a1ffd371001233c42bc863f15f65a5c111c4c3033a0744481813d027615ac29f95ed04450cfe19f83cd8a9a5a5c2a4433f80260cfc406861c867f004c57d96970c390bee2f4837900260d941b194091cde00d40e8837325f21b142718d0b0a9a187205ed0431e8641047718fb10bd602f213dcc1703cd088e7f388df1dc505ae7718735203502863628d0a813b271c29e83c11899025620080948037088c04e801b06ea00d45de83790572014409d8dfd02d609ec1a586251cde04f40c080a1097e0ffc247843b07de171a13dce6f04f505ae15c82fa803716f415b82b9079a088c04e803506ea075caab9695262a0d2ca04816b00360cfc2448ec88037191c00986250dda135c26983e90d46116c1e2859d0ee2006c2eb86bd0d410cfe1e680350b7a088c15b93150c4a59bc6cd90ca82d7138c0b5833e8b3319c4335864709390f36111809d006a16641e6805509ae134c1f485bd05720adc15d8dfd091630fc1ba81d70c8e115c22d834d0b3a159c70c86230d7d0f3611185bd056e0aec1e695f51936366c29343cd8b7a027415d82b70b324f8c11193151b360f322dec22306f11666111809d006a138ca04816b00aa0de415b9315077637f225fc375069616621ffc5212bb509ee29195da800f0f440034223813a00d41b181c928120ffc11182b9057616f428185070621088e25f862506ca02741b19365044612fc04e83ff0c6a54ec0e494090396067401a84c30ca614e44a68963138e0e1c62681e713ea1d4c3ac873f0eee1ff413d82ae8c6b14749c843ff813a0d8c25f83650c7218d431283fe8783427417583c08c73027425f801306c626e431f81c9281218e231fce71101a33042e34639938e272462646379142271c6268dd105d636ea31ad365232d16f6271816b0a9a015474d44bf86c616f4179809d29e60db43c594090139109628286ea87ff4d9411141cf81c21baa04ec1cf26e2316c04e81cf07fe3542201c18523a10ffe9b8803506da0d8c38483730d061c0c179831a839f027415c8035039e074417dc05118f23b220e7c09d07fe55b4201836d05f6073a201c52115350ffe0ea809d05760adc1b683630c6a004c8b59621137213fc3849285084a0ffc4878403097e2fc419d89170f262d344798baa8c6b)))) (q (q (ReplayFast.packedGroup 6 0xc5e95280b486231a3c2fd85570ab21a1c370854f0dca0fd41268df101f248c49419427231e27ea0c6cd7508b234240c68d708613044c4cb42fb804201b409641959d66065470a42e7ae065bac59942e38bf617cc171866a80e301c403796a2831f36646ac8183031e35f4a798d22829f0b9c6c3814f1ab90b9e0a681591ac50b8eb7b866e84d33a7c8388269215d0ac632e8cb885370b9c87e426196be0ba4130427d829e05647d842578c464c7210fc5df208906e663f838f2a76203450341ad9442230a0d1c1b9035a068c769421b889e088210cd4f32c3a39c210bcdb71a1236240ca8d42840f4d6c6ca41d78f02400a0bbd09716c63f320b5c90f0436081c7a14157885a483a0a8c3d107b637ba09ec9e3046a284411781831fd1036e7579049030a401a05ec36d0e1102ae10f831a81431e6c551409582fa316a01acd471b0a060c6b940078f8a05dc01940038142000c37380350142000c003809526e20bb41fc40a1800e000c01a8013181e02842a2851d01b64be4998867117fa02f41b5834b015646a205ec035000e000c9988013181e028428e80db25f215145fe867106ee0d8c05e40db80260eaa050c007000600d404ac01302ad00d601a80950b82000c28280e10442025401a80030a0a148a04ac003012a036c373409581b6000c0038c0f0142151404a93f90a7205a40ce9331061208941228527080e04f40e38bfd13060e1c5ff8ba707c211fc3e7877905625b3c6118694827b001c074d3f918b5036e9b88095800603a437380e901b605b4003800302d200d41848245181e028428195e302564cc421093f90a8a19c45fe82e306ee075c7159215053a0ccc26a809502ee0c9470c83230a4e1afc0fd83a11c1503a600380a101d2152c40683f881d3000c00380a10a8a03a4af18e7081d3001c0018c0f27f20754998836306d619c44dd929b121d02fe68f91da8143000c0ab80068007001c01a80e90a9a1524001830700260c140508051013902862718055013b3a8c2934003800e0284760809d077e028405f81cb038e03a42a680351106000c1a582fa800702fc050888301d2071c01a854d09c6115c1f380990d4613e407a81cb0a925a2c24f842b05f60c942748591017e00d405081c709c603a42a680990d46152407a845707ce072c0038ec111065a2c24f842b083a503417d856705360c94274842709f214e404e84c3033a450c9eb8151070e0cfc2ec8bff07ba04f40018310827b33c41c383dd168a5b3c001cc4d01d6000a05fc007006a02fc1b78249294a075a05fc0e90a92085c28e854d014200d412b837706964d940038b4b0dfa578c21081d7027622f437f85750e324fec1848225027a06040449369053a14e4760809d05ee067400591a9070e02fc0b58b6906b21e3c4a888ba82d725341c3816b078e056c10c4257800e0284760809d05c5085e0038035084203a42a4854d01420c5c09d81c926d20c24124824506ee085c37781771f660c94191827d0a4e109c215841d04ad09f607485492d16153210cc483160209f43ba82af01161de47188e590eb6086210bc007062e02840e4803502760c24124834d06ed03a600380a11d8200d404e80e9009e071c0e584f909c6085c361830700260c142f184e50dc2148c0438619095622a406380c515ba162c23c82790d31085e05080071d820274aed80a1000e3b0404e8255237a00d405080e9038e072c4dc82fb0b8d03a600380a11d820274aed8217237a03a462282178142001c04e83b681d3001c0508ec1013a576c00380352bc60284760809d062e04ec0e49369061202141268249053a03a410b87a10b3218942924217800e027401a80a11d820c5c0e4813b061209249b4829d06ee09141c4834b137246a410b96cf06b10e260038035062e04ec184824d048a02740508ec1039209249b4829d01d2109c215841d06ee10841a686ef02ee3ecc19283230ace095c323829d070e02fc23c40e98b8e2ff433880e9173d0c5e00380a11d8202740eb82e386d60952050c035013a0b8c62d8e6f2cb20282171c09d006a0b8c361831685c7027462d809d01b600d40038e6f243a05940e984e30baa009c184836f06ca0934351861b0ce2171c2c040db800e07540e8836b0a7502761e69371006a001c17b809d07fe39c4a79953b101a01ac06d95e30d8e1b0c0098e4b0b7e12bc1b18fb307120ddc9a183c10786137436a889916120b8a1e1c035000e130c0ce90472bba054c1e143ff800e07541fc83631c9602744dc43f983aa0dac5a443c793fa25341c3833f017e17648e483dd07b644821e1d6c9223e411c88d84df1a550b8e67f8cad16822fdc96c82e28783249c338871b0c4e1b5445f8436877f0dc412a43b79d8209521d5d5e3016909d65f88ca504ea2ce219fc891207d0c5e01a837318b50bb640691c52a750b3601c803d1f190ace3618505258d09ee36186b918de0384372426185da4232111d40904a9087e10f95951fcd087e0c381931c99076e8148ff5030a3a1a0bac0ed297505560aa94f308e640a20aac8cb2051025ea75825480371e246d186e8800f025c00d80350986088c29c81750dda004c0ed940904c60db4a79834b2aae576c8d4851d0dfa1bfc9b287192a1a558c4fe80bb000e140c28385451cc6542c1ac8155027a528426a918282ab2e9c42d819d12c6) (ReplayFast.packedGroup 6 0x5c371824b1be25b7c2f9800d006a31fc1c786030ab2156c6a5828127be10ec00c848b2cae062ca7982c485030c6c133868f0d0e005c371800d07ee5b7c2878dfc802f003497c818d0be60034133824902d200d463f838f0c06352c00b82a727be281c1f9828110ad0a9e1338d4b031a003436f956d0371005e1338249001a05a417b82a9031a00d463f838f0d1e17ec30186050d3a17cc2ac8687002e4f7c18b83f327e610fc209836f06520a9c1884317801a099c1248c7f071e180c2f993df0dbe17ec30288d90cd20af49f9836f26e20a9a188c93110aa18f444441b998fe155c6ec8e111a4621746d54017831a17cc343800d225a005c2a28528802f099c6a5818d0be61a1c006912d0dbe17ec33493f306de367418881b90a52005c133836f001a1b7c63f838f1b4e05a401a803d0d1e15642ad86870a72141428696570ad25c545ea892b0426053494e8d3e862317ec30292eb054e1552140cdd91ab20b6c6d54267831a0dec0c6800d0dbe0a04a0b8266850306341bd8311062e10b400686df05010c5e0c6837b282e003436f8d8f2de600d463f838f0aae5c0c529426798fe0e3c2ab8dd51b7e38246d28de504cd0c467068311001a1a3c34386e3062e0fcc2f985fb0cd61514488828086371a1c2f9818d225a14a218bc3111b1e17ec2f9866f006a082a188c18d214600320c6c18d1c190a06a0b8216842731fc01e801702a634ca105cc7f0aae28ac52983971429063600680e10d1e1a1c0c6816727f2084c00685451a82082a070c50501c1084e28983f70dc50636006818d0026485a0c6c2130d1e1a1c0c686e283ef054c0ac8d48831b003410983f706220a040fb8c7f071e180c2f994f3087606340098c7f071e180c2f994f3087614920c6d6df001a00d463f85570a1e06346fe43118bf6155c2f985591a96091c33796dc850300d4109800d03ee15642ad828101c2595c0c582c485cf181434e834d06da0cc2162cc7f1b3237ec6d58d591afa37441188893287d0a060fb824b001a0fdc63f838f0d1e1a1c28785692e1e55b463f8d991bf634ec69183d9081a1f1a105c035253107de00683f70bf617cc3378921041607da10bcc7f071e155c1734213801a084c2a280e107e60582109c20b0ab2156c00680e12cae1b7ca0b803518fe0e3c2ab93f329925c0c528420b801a00d42828d412531081600b8d328317062c1028db0816302c416241b998fe155c0dc400d801a3832073c0171b0a039c684400d80260034291419b802e36440778d84801b5bbc0068307006a1a3c2ab85f30ab21a1c37091e31be20934918924109323a6ca67828109ce359443a418d910e21cc1cb886882a3054463f400d8d0e1a3c00686e4808b36ac1138dba801b4fe429c800d129617ec2ab85f30ab20634b9094f30cde0114918418d8d8e14e46cc8c7f284a38120a7c14f180a364a0c5c04d008e34d209ecd531ba5003663f8e0507b600d43638c7f1c0a37ec6ac800d1a4502c663f838f1b1901164d783cf006a1b1c63f838f1c0a50146f98d59008a35b201ac0b1027a00d40c68035027a062c058969727c6066a103c1a703cd00d609e80b102ce062c1f9803503ef0384289413d83ee04f410341f7802600d4291418b81624be40c5418da7c606320c5c003016200d4347869b0ab2156c0fb80e10a12085c0c5972109d60f249b8972683ef02c401a8d410b4106e66c08d891a1221746cb40b18d1e1a1c37293f90161066e74c8d94816300d463f868f0d36066c05882071bfe5c842728d551b2a35ac25a853d0996325a058c0130aae1a3c34386e10ab21b940dc91e3246209346f880350a5211349fe80b0837306e401a8c7f071e180c2f9843b162106e60cd80350d1e1a6c2ac855b2d2e5c849ff84e500ea06e4a4b894a83731a6c347972109ca4ffc63f838f0bf6180c2ab942108be35949928ccd12ea325c63e83910b565c3407f8d371a6a34a40fb8d38833700d472589fa828334b469781831a4d00d60a0819b27c600d463f838f0c0617cc36b8545087630b20cdc54d02821a3c2ab85f30ab21a1c37086e523c637c412681652462490424c8e9b29a2533c1408d6512e5053e0ae815b1b0d05067068013006a05042a28c7f071e180c2f9843b0a4d05062a6868f0aae17cc2ac86870dc21b948f18df1049a48c4920849901635344a6782811aca1a1c34786e511822e844ac403582820c442878035025a009c9f185590ab61414b2b80b1153a03e4a7a40b19cde17ec30192eb016211a40e8801501f213146418aa682831a1c188803527c639bc28285390a8a35040cd926f01464c9400a8853155100d601a813d837227ea01ac3110a0a143428785390d1e17ec2f986870a8a350401a813d24de028c2c2825b0e56084c6c796e51ce104f6a9d80358d1e0c442fd85050a8a35042f9868703162b6401a86690dc60dc4b708212806b0c44282868f0bf61a1c29c831724de028c286850f0be600d4028814104b6009c395831a806b0c44343831724de1b7c28285590ab6595c2a2868f0a72028c6a0932510a631fc56c83d9080e1434287803d00c6504400a814f112e558412d820b027a00d218bc3110bf614142a28d410be6149cab683170e5601f458982128623152418894eb0a990c462a6831101f210b418b852686375b94057418b92de50a46b8818b1a85)) (q (ReplayFast.packedGroup 6 0x2914001854d04962b2c29384811bbd0a7692e81c085030dec1bc8333069e4bd2133c5331561097650c8a172b9227fa125c54d2d16153423585390502149c2138481083a10ac216824b04ba290443d8877144a286c52186130c6606e441c88370ffe1fb432d8b210a6e08dc2d185ad147e1b141b989f12b6a0c04931425d8a9a0a04293841d085610b41258833053a20dc3bf825d194633c44d38bee84bb099c151424b891a124c235825d1482184c12588390ffe2c842cd88c10dd10976249848d000617042408c5b04ba05f2140c54d0a72149c2408493091a4a64051828111821ba42cd83ab076f09ec56343ab88d6184c3198657101e1c3c125428587560a121d8c36f06e20ca21d5c1c3235102fe729837a801b003405f42b1801a0ac21d0c00d12510e460068588871f00345ae4389801a4dd2189c00d0625043e006810e819700340654387801a108a1c2c00d1361034e00680d286b30034898433f801a577a191c00d10090c6e00691da862f0034a734315801a5352188c00d29b50a26006828885df00349ee42ed801a4dca173c00d25dd0b8e006937c85c300349c142c5801a4dea159c00d26910a9e006881684bf0034306425d801a1bbc46086c30dd21bac3c482a70b0e121c306813904b2097412f42a7905e2682151c833053a000c41b8ac915661dfc4d38a84853b4e2495c42978c4e4f4a140c83305022b1c5648ab315724e2441b87d510262a12140c26704f714d466342679066235a125d389270e1abc5e7421d8d4a235a10cc5f90c0219a210bd693159106560ca87ea810704bc098802f01060e92109c1cf137d082e3ca91e11399001e9f38006840f0d841bb420586b629e20fbc5390145073e29a8a30818702d4ab6807d0185071629b8932836f06dc0d281ab1f3906560d881c5032906e69c486af0d4a28b2061d2eb016602d414e8029018506560ca8ed8834714dc29a8b76833729ac2998a66823705440cd811b1fc1066e0d281af1d9d063e9c493870d5e27ba0c6c68b05dd062e5578533157d05960a6820682a30d3c0d1414f884a073a0a0ca130ce104f60c1949081cf0acc13d40bb88360e12058c03d1a21027602388d080ff056c3c3407181be210202ac6ef1149014e6808b48806b064442840198c3e12ea00bc3dd05c100367068019002e0034038805500a60144347869b0aae1564b5485191aca26044ba897912fa167c6e48d82802f003400c807100aa014c028868f0d361564b5480170a8a3594b944019806a1a3c00c83731a0e00d400c868f06e6000c3f74063814a255a01ac019006a027403180bb1a9606e2031c0351a9602c400c809d0176039c1b6834b1b5601fc15b96c500c606742a88d991ab237444558d2281cf1a3c34d868705ce0d3470c96c51c7902ee0068c7f071e1a3c2fd86030d361564b7c8df12dea4ffc46c83eb19be078c655829709c2117c6f08c97076231d2058c3710069027601a80190bf617ccb4b809d0cd2006401a969700fe027600696f927fe2762031c00d0ac226f46ee8531001a293201ac09d0032018cb4b96c500690276006801900c65b5c12396f72d2e5ba4b6296eb1395018e2fd85f30cde003438a8dfb0a7e3662022c0fb07e605fa01ac00d0bf617cc3358a588033005c2f98687008a44b401a80191be21514031940b0a8a00347378527281a12046af4063802e17cc3438045225a00d400c816504920272022c035002e00646f885450a72352c1b8814f281639bc6f8800d18fe00f42ac8063281a19ecb82818b1aca367466b95bd1b6900d600c80171be217cc01a8dad299e062c2a281510bf64f4429c956d1a9604f410e80448033003400b85f30bf60064058866b092e5a8c040813081635a5c00685590aae17442ae80b08033005c2a2800d18fe00f42fd85f3027a00d424b866b2506490417184992d465c5ca678225048e05446d880b501ce1a143ab837b002e151409e85390a4e0d2c05d8018808b5b1402240358a8a00d205dc06d1541005e2a692f90a9a005c00696f90bf617cc334807f801a063c52c4017802e17ec2a685f30e5601fa058c20d042d01feb6280b0802f153497c854d0be617ec00685570aba005c98e96f90cd202ec2a68017001a303a00bc0170a9a17ec2f9872b001a15642ab85d11b1e1a1c89686050d3a376419c8219065d005e2a6800d0d1e1a6c2ac855b002e059c737937129ea5c9c03f8e6115b5005e302869d002e55b4a79836d0a3a291a00bc19b06f2005c17683210699005e2a685fb0be61cac0c68d8f03364dc4b93853918fe155c00b851d041605046274017a6e231fc1c78da70aae149c2038205041236646d78d3103ee005a102c00d0175066e2a6818d1b1e31fc1c78da70bf617cc395868f0a72003434d86050ab215742ad8b4b06d64dc4b9382a32ab6300c698819b2e4239c403f843915b5066e302869d0662075418a8d8b1a9a35dc0c1821282832b642258140806b003463f838f280a00d4a91418d801a17ec2ab85f30ab219bc2e84035801a155c2ac8cb10069011663f803d1b32011410240b1801a155c2ac85d114b101b6001817c806b00342ab8559196500660f480b0802f00342ac85570bf617cc33785d11b1e066c63f803d00ce1f4423f8dfa801b00340368021025a099c6a58017001a063401a885e801b3834133868f0d0e) (q (ReplayFast.packedGroup 6 0x5340bc85391b863d9408080c11cfe22b40f091670ea61d543ac872d0e7e24e439c87ab0f9a504c09284a90582206435b87230e4a203c3e982e71de6013c03184ed09720f6420689d5291202b4280847f002218542d4959c85cf53044b39481011610242078821014d03067b28101204603b40bc85391b864ebc85e80c126f225dc0c187531b9a22dc8b3872d099e42dc16086b707d21c8c3e984b913aa089417c90a702d225841c540c1a6e23fcc1ca84cf0202408c076814d02f214e46e18ef305ce07848b387530eaa1cb439c80c1024a2064b2d42e7a17e0e5426890b707d2130c81181330a72371c0c890a9072e0a4c192953b086a4704173439780ee05f21cad02301da05340bc8539293a1ff21c4c63b071251921c5c4f71de50e26779840725d50dce9758ef286b323f43a9435181da037c85d84131de505e60bc81ab1f8105e60ce81af034a3bcc7f981132492026405f8178852f4ac49b888ac84b705340a98fc125623d920fbd3711de507d672f853d1d5506ce32591cb04be3c5c0fa418b8cce153a098c0130046149c7bf4023892213d40118131254a0a840fb81b32531008e011849103161b4c2a641b38c4e191c1ac844c8317429409880230b9e173428789610db20a84176850509224a9414b825b089a4e440cd818b002a06cc0be42978a0a451c3184131a14a008c2e1843d09220a5c95285050e2604c429c835082634a941b9813110ea14cc4364373947214cc5114025912a1532011d0a50922189c33495130a1e143433982b9004a008cb7e844111da0ea21a8c0a30c6103be26a84d3095612b434b85090d86142c2b480e10a0a130c221845f0bee182c1fe912d129e147c88d90bf222a442c7ec8ae5072a03bc4c5803d0f6e1ef449c8351044a019c0a594391f290d4628580e10a1225845078ead2d7602b219bc3510f2105c604781010ea61d54396873f0e921ce46f387fd02e2049420c933c813b45e40f78f452b71011e045804701ca00dc04e94ae85e73bbc1758eca84170bcc10542ed85da3e9218ec0630a910c061759090859f4fe437542a386ea0dec1a79246853b014447b428586965882140d16b1665099e3e491df12f60c6a12ec0630a8d00ae937851d09224a0c35e843d2ad619c4322949907e200ac2eb807d015d036e06d8a250026290c51889f121061e0c1608a0d09e212a49098a3c849f1424070850b059d092e4eb89f1147a080438e420b8416246a0ddc24b1d6606ec790424b835e069475840e381c6112444f42238a06141c6fe41db80c615140cd85070a0637f433980c503b61bc429392830c5e2b2435293310501076e03185450336141c28186730b3637f427680c50de2149c22681db0d4a1b2c413870f0dee0ccc1bb834f11f1076e29b8c8a839f0fdc2ff96b48347058c02c85172cf20fdc2ff419b818a018c0cd81db09da073c56389bf03462aca0e7cadb253a2b7c0e0818f27c64dc41b08285039d085e1ba971d06f5076e031929d018a05f456f82168337066c37786f10a4e118c31841b38ce2524c05f419b818a066c031929d06d205f40da821683371bc45c18526831f0a7456f40c58de2018c28281b303ee066c06289e52c2e063a0d9c0630a0a066c276967b0d5e235c10981a395721abc9c488370faa12a48a58a84833704c403185050de2066c0fb8a40833704c40318505076d0316287850506ca29cc2868563018a230209ad03d03563f32098c1310b72018c2a2850d0a1e19ca098c0630a1e1434282854509da0a846fe86730e36598c2cd86d90dbe1b4c1bc837b06660e240ed8363017e0d8418e859310160b141c586f5094e22fcb3c883923ee04d40d99325002a04c209ac59310161bd441c91f7033604d41338aa48337164c40586f5106e1f5441c91f71a2a12f425c81350336068c1cb92cd14fd068e5438123138504d60d185350a6e04d464041db80c61514282850d0a1e37f433986df06f60ccc1bc834f0bce0a8437881db17060c441b481f704ba08162998a3083b71bc4293413195522ae48f58ac481d30d74102406380c6092c28e813101d2036c9d88a1b144a28344f8862521060d2c1b189d7147a4d848a786210aa6345c4f2824f2c4504c612580e9148204c406d41998026290a098c0131486420c4f88a3d271e275a090c679183d03a600180628107004c53840638496018c111830101d2147454c8a6d0c420294547825306762acc0be862500262a1409186b705861c4482b8ac303fa1af49e181210106316a074c51d002604c407482a306ae05bc0ed8123066e4a4c3cf8751033202942a140e98026189428e8c1115fa2eb405281230e2230cc35e812101d1088e031822306034ec43fb42238496088c03142a38a6e5a042a642238a3a0d2c381868b2b1e088c05541db8a6e15342448bc2826314dc2a6848918e504be8e095212ac503a6098802d2a4204bc0744131aa8a558c04191c101d3388c0d28e2080c7092c28e854d0546018c06dc0130df5018e0be801300c6036c633406382fa004c06d8c39159232945f88b390246018a06dc01306021bfc37e969718b6087c0748131025e076c017802d0d92558cac380da8603541c05542a38a9a11ac28e908305460c045068013148629045128a3d0c660e5c6a243018696025e04b816a85470d2ca0493f9026247745d8424b8496) (ReplayFast.packedGroup 6 0x3fcc07e80b51f8207241bb40b581fa408c0398ff3016a42fc9f18f6502a6000c06f800f033a013c08080b702d2040c28d83590dbe0784860853f217637b485b94df21660f744858233045a41549f6908482070f3c1f48399216d03f607e84c3204601cc7f980b527c63d9400180df033a040c6fa8fc0820702d407e80e1098601cc7f9902327c63d9400180df033a013c0b184d92bda42dc859845107a2227c3ac893c81fb02d485f804f14b902de85480032046037c0ce8945214d02d681190bd02b6000c027853d110a1d5c91280b707be02d205bd023000642f40ad853d110a1d5c912875512721d4c39680731fe642fc06f819d009e370c85d94eb1cfe022c05480a710de520431082510c86201c1ed80b58f220206261807480fb14f40ad83df0f2248941524073816e05b40e88e6f00e501e63aa893c80e7408c7b2816d0ff2037c0ce893d02da1fe40ce808f1eca040c3a9874902e501be0ce893c80a30fcc1f783e901f9011e0f7945e801f003c9d98050801f003c7b2805100de42f40ae80471fe6067402781c90396408c7e090bf1de6132c29e80df05a601cc85d873f29d61d4c45681e0801f011c7f98081001d01be0408085009e146c0238ff300a2408c9f18f6500de3f04080819d03da072c77980df00f2038485482d703224f3203cd023008e3fcc0378fc100a242fc9f18f6502b20204042819d009e01d429f90bb29d639fc4568359022101be0238ff300f2044c2b54047a04601bc023807d016310b485f407d81623bcc005805102b201bc023816d044a01f402790bb269a01d42618b0f015e42fc5788027086202b4a1c87df217a42c43c840b1a6e201ba056c42d086242ec0ba90b280df011c203816d00a2067473f902311ba0564a70884c808f05b403c8051044a01f4042819d009e01bc0058ef32046056406f8047093a02d42218e7f11ba520401b80770e621cbc29e8685217e42f497c80ac808f408c0ac816d044a01f485d80b1016a408c73f88dd008d02c61ec948f216501be8118079009e216485d8051044a020403e806f033a14fc975816d11b6056402788591cfe317401b90bb28320784440840d0eae52bc40e90b308ea43041d385c5149502b6a6f8f652166040c9b14079a046055c85b804d00a208940ce815903f239fc46d803701ca01e453490ba80f30674042806f00fa02041128051216e02c40ab8ff303f239fc46d80e5006e013402784a5040a430412385c520aa01e41ea83d1217a55fc859407981ca00dc0ac94af0e4214f439e90bd00f202b2102c05102b20134112819d07ae47920fcc0b100fa02d20abc157016242dc03e932d204639fc07280371f820144112819d09a207e40e58ef308a252043988743173a01cc85e93e31ec907e602881ed85ee38d20abc05105ee38ca095c04d007a0f44a5740b1a17e408c0588e7f006e101c85b804d00a20894040819d02b2039409590bb084e42cc1e888b31fe6003c7b288ad149104ae0728037216e01341e98dcb0a7e5582058c407216e01442168431217642cc811815901da111c02683d9007a089438687b5125e0204042804f297e558405884ee80a3020403e8085214e04ac122824d210a415486081ed20460a4c0a080512176055c85b81f9080e42fc21890b3162e0dfc1cd87b10f521d8c3da8215289609dc2218dc10c1d07e685d824d0282091482a807d010a02040959085044a01f49968ff3040a03b401d804b0e1a1cb46e7837282af429c12682930282091482a803b00fa0214040812b210a012c8118051217603b41128157033a000c8f24157829a056c0a98fc1217a51c47b2405185260214027805102ae42fa028d0a7052607fc042804f033a408c0289335217d01462218245049a2c5c859814120aa00ec03e8085010204ac842804b218208940278653089a4cb402892eb1fe63bcc98587310f4e1ee4342944b0b6605340ad90b70d8e3f0447d90bc8283430402783e107ba0f5c85d90b3216e07e49f4838302810a4e8538293053b408c4568ec111b90a4e853824d21820a4c1f083dd07ae42ec85990b729be42fa149c19d044a429c03e8085010204ac842804b048a415401d90231cfe03948f29023040b05340a98fc101c739bc7b240ada5f23d9203bc0df13b6221202dc53517b9013e02790be80a3039406f83731cfd013e0278fc10a72014485e85451cde408c85d8f6502f203b40a980ad00b61fe41028ef300ee136485b83d301c61c7a102c1c7052d016e0568051217a408c0278fc11cde3d940a98545217603b40bc853903c21d4c3ac87b50f9a016c28184d9216e111ca5f94bd28ca218485940ad8986016e02890bd0a8a42ec0278fc11cde3d9403b8ef328ee1fe429c902301da05e40a981e10eb21f3402d809101e20814056405b809e3f0402890bd0a8a42ec7378f6500ee3bcca3b87f90a72408c07681791fe6054c0f087551272058c73f891f28320fbc203805b074902b69759495080e51b48594077a046013c7e0816300ee51ec7f9407782a6060c5874051809e3f0402884ed00c5013e29c8133204642fc0bc80ad2176151485e84cb0716018c027801f053a50ac44d8e7f00ee064c14990a8871742fc05690bb0a8a42f42658063053a21d2056c38b015a42fc17d806287174be405642e79ece42da060d3e31fe502b681180ed217e))))) (q (q (q (ReplayFast.packedGroup 6 0x429c71a8ef301120bac0688299210901ce03790bd002e3fcc9f18f6500a239fc0728031001e096c0bc80731de6026443390b700fa3f0408084d1115d01f600780171fe601bc9a790bc80e7014473f8031002e3fcc03790bd001e096c0bc808b00e63f04089936d216e1144424407380a239fc203806f217a005c7f993e31eca0394018800f04b605e4027810100e6130c457407381160fcc289873708862122028d0bf0062005c7f98179001e013ca7590bb008714fc4e04031802e3fcc03790bd001e05e402790bf27c63d94456819129d64dc485490bb1de6112c29f8aab08e22b3400487ee802f01bc85e816d002e4be4578401782da01bc85e800f04b605e4027803100e605a40218fc10212005c288851b2bda35e426183f3216642dc028813721760dfc992874508861eeca43401780e6010c7e08109009201bc85e8169006201f4007825b02f2013c36f90c10282005c0b084c3026e1d142ed9055048a2584a5c8ef2802f00c4039806f217a1b7c860817907e60fbc0ec83e9217642cc85b800f009e27049b889c51de6183c23b944d002e1cc2021c06f217a003c6e38043012101ce03790bd001e01fc7e092b101223d9403980e1253901fe03e90a705d200c403790bd02f2370c97c8f6500e60ccc9b88ef302e224f2039d0a700fa05e485482d7027900c603790bd001e013c73f803102ce4ac47e08073214e01fc040851280ff01bc85e83cf07e60fdc85d87f1218101ce007806f217a00c49588fc1021239fc12d8179009e02c404283cf07e60fdc1f4807321764304a099463046608b42619055210a02742884031806239fc03e816d00de42f4007825b02f202b47e0807f01620fcc85d9193123d02c603790bd009e02040b0407fa14e05e47b28e7f001e096c03e8037015a3f0403f80312166464ca4d8393289e012439d868505f22622056cf65006201bc85e800f009e371c0b180910086429c056851301c20dea056c07d02da01bc85e83f307ee0fa485d90c1216e247c1418728812301bc85e8163009e276428d83f32699010e0b186dd067d00c673f90bf00de42f40bc800f009e371c1f780311f82058caf6851301c20dec021852322d60c4a018c06f217a003c12d8179009e00c428884c3012100c603790bd07de01f4007825b02f2013c04082f502c221fc8538f6505d642148c9949b080e55fc1d2886500610246046874a81030424007825b02f2130c039813680ff01fc03ec0e501be01f203fc06f217a4be403f40738e7e01ca03fc179146a3d9203ec1f71cfd01ce3a9811080df003c03784c309963f04a9880730ff222b409380bf061101ce007853d02f2013c4e0406f8a7a013c0bc800f1382013c0bc853d001e2aec276806f1f8201cc16789d880e742fc0278f650ff222b49b894eb1de60b4c85d406fa17e003c027829725623bcc7b287f9115a064408994eb132e42a485d832100fa42ba007c04f1b8e067481180731de601bc7e08049029a003c85e80811cfe00dc07280ad217602447f98099217e14f426580b110b20e34351842b083a109c32490b304be0f6c14a807f0f220a743ef81ad0e4102c600790bd00de408c29e804f09c601d2048c0731de602b485d9023010239fc07280911272003c85e806f1f8205340ce804f02120614426840710b242dc4749442815b003c85e83df204615040408e7f01ca01bc7e0819d009e132c001807e8103003c85e9023015a42ec2a08080815b01cc77980ad001e42f40378fc1099a42dc02780b110b102060278081015b01cc77992eb016a1d1c3f08745001e42f4811806f1f820534024804f217e02b429e80650f2102d60398ef301e201bc7e090230d9a39c47f9409180e63bcc05a80910eaa003c85e902300de3f040a6819d217e50ac85d80ed296902d63aa90231cfe0394001902300de3f040a6819d03bd003e81180b5269a01bc7e080731de6003c209816702d2429c05b82e9215d02de7b280731de6408c0ce804f03963fcc3fc90bf016e2164203842d1cfe03944268079927201e205bc06f1f82067485b84d116b20b6482a823b05d6421205ac06f1f8201cc779800f033a013c6e380b72176104c0b381691eca429c05a82e9215e0bac842829901821ff426890b6818303d442c838d08ae189c68740b59eca429c0398ef320461cfc3a980c101ca02d2060c06f1f8201cc779902305d24de485781cb1fe502de811806f1f8205340398ef3001e067407680b71eca03040e590af05d2429c0b480e30ffa1d1439f87cd0ea6078445680f107120b9a071c04f010103060378fc1016e3d9401c902301da0534024804f1fe61fe49bc88b71b9a1d5c85b84c307d20584853881d05d6430475a9084816f03040b3902300de3f040a6819d009e02dc73f89872832130c206887f216502de0378fc100e63bcc811800f01e225847b383ef216e42cc268947508ce1b32037c06f01c502d673f8091285642fa037d023009e047403780ed01ca42ec73f81ff016a42f4ae2853d193902d6811800f02c60d42037c0b500e63bcc0e38ff32046060c03740b5a046054c08e80731de6071c7f9819d009e1d543ab8739244a1e9405a90bd2b8a14f4b3a90bf13ba42dca4784070862506473f40b580e63bcc0e38ff320461ce43d281cd001e013c0b18413217614fc0f18cdf00ea03841bb407380e6) (ReplayFast.packedGroup 6 0x9d4521408180aa420c04086330ca6027c0748171235a06b45618b93108e0ab4128811f0a6e14d48cf827f19c6321c4828cc4813f0154009809d2d9a420c1a58ee519ee02041b0825924fa4774382914f057e0b2c45c81bb2a7617c40bd809f0552052406d8281147a048c0e840db8b4e1df43df409d810201541a59083013a036c93e82bf022605265428beb06ba336a089c5392cea32d438e82010a6229b206dd08300aa05c465a409d8102004cb284081869645ac009809d13b202040018a42813b0d8c38280630006027406d408180aa13cc001824a80ab020402a87830226000c0dc41138f061bb400184630821020602a8783069629048b595431749015602a80810226052400680628293020408981bb21060d2c3b2820d00aa0524381868b2b1e01a41a586250006099c38190830d1207640e5812303a229b429b8b1883b3189400986ed164a191c2448dad12920ae418a961b0bad07461a096151c52029463041cba1060d2c38186830f0a2bb45f5826d177105266518bef19ca048cb0a8b3682270d2cb108707281254ec5468a40810323c404080031481020647881b880ab0d2c3b280130dda420c0d9820d0a72036c001967b10a618c41db8b250c8e122406782850c4a1c0c13382bb05720c5433493a903761a2c2328461260e182c0608da3073a01541d881130292257402d84550246287c2d884b3205a3d2411383d90101016e02d8a8483774be4031417181d205c20dcc30319b906ce0cd87ee835b004c59c8b33166e05c68d688471a2a4e2c98081712cea01a20b8c34b1dca0094ac68b0c821305c407085090a161b7c05793e10211066e0018d06824319c42a782bb0572039a012c069004a004c0908069944a000c5598bcf00d22dfc320835f0336004c65383450d620d9c58e419b80062acc0348b7f06be19045e78ca50336329c0c28b1c833701a45bf8ca5179e420c64f819b126a328a0cdd08300062acc0cd87032c421a2c0d68531193906b664f819b000654a45e7851d041a314c58e958f23a5066e0348b7f06660d2c6538bcf163a1ac42db4069944a01a40018ab280d328941ae819b194606b493e8bcf0d1601a465386b108a654420d6c35d06660d2c65386db179d066e1ae82590c920d843e482b7163a4dc414f80ef847609a2034cbcf00261c0c8418ca51946327c17e8994804b307c1858ca70242009458e833d2ce6079435684a1193d00961638b7f2a564c82006c1bb0a0e140c03480e3001e0094244854502061fdc1b1837921fa093411f960f213e003407740258366066c03485070a06289435484ed0212166c3658827104a1c3c2e99089141a2e0c012419b813a2912034c505013a06cc276819b00d227c20cdca451482209c38781b881df09e44f2409d83762894281850509da1e0c841832701de0a14382834f03360274521419b81de06ec382836300ae1fda077c1bb21060d2c3c185070a0614142a2819b1486072c0d689e501de081a0e5c0e30c4a0424a3785ca835b26fc1af8a25064e140c28284ed0fee015c04ec1ad133202720ddd6650367141452141ad942a295c1d685d114a6167cb1d419b86c60d2c6098376830b1aac7444057878a015a06ac45f01a9060630085f901ea0a9a0bfc163024d00968eb89e4803f007c0124073803e01ca0bcc01f04b905d600f831c82e7007c0ed4171803e093a0b6c01f0445057600f819a80c7007c03140c5803e0312003c01f000d011600f804482af007c2454141803e1252099c01f091d015600f80548197007c0654127803e32f2088c01f0bc1043e00f8fae8217007c7c54109803e19ca081c01f1d3503f600f817e81f3007c70040ef803e398a073c01f1129038e00f8dfc8183007c6f440b7803e3712019c01f0065021e00f8086815f007c46040979fae3ec42a08fd480d70c5c0bd401f815e007caab4021812e088200fc06b0042007c05780b186c60602057c58500d721f4035801f015e02c205ac075158102c617d8c5a815b424417590c8813b4f1c8d64091a07a06947ff4085886606ac4f540578d8a192c8e592d12b6609041fb80570a0e02444318087249e117c079871a80af015c4cf816325a2543c362864b2b664b441fb91cb0482015c4cf8163010e16e436c8085013a1214209913b26fe17f44b4840505c60b1401982c90ae1027622f95330c0e0cfa02bd2d107ee472c12086c50c9656cc02b950f010e1b7c26a86970d12110c261809d090a104c07c948301ce147c0e0810f082d015e26a868925a20fdc32584c30afa059c056845f257a530c2fb8056815b200434492d10afa02b49ec95fd0cc20eb42618057a196147c7ca910b222a395c7ec83d106fe015a056c6970d124b448e5864b2b0e231c1fe862b08d2097c14a81b2813b1a24077846081234b441fb91cb04821b1432595b30a0a45b428392cf10c61d34043845f08c2530c2fb80c912924ce4344857a810b0f1493c4081881a0e8a03fc64f10d501f681481a51fe901ce3768625064501be00a92b10375014617684db2539013e085921c80874fa4323920e806317fcb3c4017a6e202aa007d023002e42ec0188179001e013c0214017802e3fcc03790bd001e01449a78fc080a301cc03790bd002e3fcc9f18f6507e6014473f80e5006205e4007804f026624f43aa8359127201ec0b494c10152)) (q (ReplayFast.packedGroup 6 0x6240f9405980b2130c0028fc9007a3dec080814b00be04dc39f87532066019cb6a8e9280cf53ac877405fa06600140d58fc880b300f4010805880bb00147e4803d1ef604040d493cc80b343bca758e9300b2439ca6f90e329d63a4c81980e507e6036c0b0805d005e43c202ed0c9007a3dec0028fc900920f7411c817a80b340cc0028fc9035600f47bd810109a206fca2c404f8d9a1d0449c884d080e1482026c7dd0a4500f6819803d0a7a4be4876403da5f20042017c0051f92524c75a80ac802305d4002861721da3f2481981ab029a2b0403a84e321de004487594df2d2e438c74983db01ca0cda008c0051f9206ac8768617029a03b41ef8336800b00440178005007a54c40ba8074807b00140178011007a00840b5854d00ce57c405a403d800a05d40178a3a800b00bc00280112066013c07493f1146e3dec02f8ffc805f40cc29e90ed0a7e43ac1f980110a7207b2002c0112066001429f853d21d643bc876816301b50016008805d206600148768163009e03a4017915b05ea144c41583ef07e60fdc87390e321d643c4026803d146e050c0f78ffd005a20b403b8237045a3bf4854828d212100be00290ed2066034c017805907d203a40b180112066376c9f88a3702865abc05c8f7b1ffa045408b82e3023e13044bb889926ee0824929402fa066034c00290ed01d2013c0b1801100ba439c02680f521d60f4c9f88a37028607bc7bd8ffd005e0784280803900ee1d4c3ac8407295e3bf43da87cd2afa089423e90e306fe10341da8e930b4a25841fb90f081eb00140fb90ec81d30044819819d034a4b5c7fe40d381da034c875404f802228dc0ed400589da05d4819815b09da004402e81e313b24fc4af790ef009e439c1ea84c913ba1f643ef87b50f9a0ee41d9837d1bee0014875404fa4e2207c71f932b27de1302008c04f002203a473795ee81d340cc02790ed0a7a054c64e4011a066013c876853d02a6130c02e8011080e03a48758429084e244c51d40e982b603b427d81e305e10046008948f21cd0046819804f21da056c29e8153098601741ea87910fb21f6c3da893913160ecc871837d002203a487583ed074a40cc2038429084e3a4c4898c6c81d3130c02e804f21da0f54819815b02a614f43c887d90f6a0ee41d9837d1316438c3ef87cd000b03b4002847d08f61694203957b21e1019e0e392b126e20952027c4d921ce058c0a984c3206607e40f780e90a7e43ac87783f30a3603d4095804f07a20764871404f833a01340b19033009e43c436f80f92192003c0018b22809f06741f9804d02c640cc03390c9009e01147bd8021001e08dc5244067833a000c033412b81ca072c74940678472013402e903300ce2c8c3de90a9077203ec4e9857f212103d60a98163206607bc074853f21d60fcc8778ddb00a20b4429140e982a632740f18cdf0a12017481980e921d607940ce81ff1ffa076c03b8efd01ea073409580eb215203f607e8374825703a4875816300ba40cc0ff81db02a6136487381f9193a078c0f2819d1ffa01dc77e8413044a03d466f804d295e04ac87783d721c643c4213810b0b1d07fe0a981e501d243ac02e9033038e3bf487793e329d615cc7bd41e5a0662b040d2934f1ff903a60a98c9d03c6337c28481f909b2439c0b184c300ba40cc6ed80ed03ca08940748ac12be206c40d2861921be3ff400782e10cee1792074c4c309b2439c0ce800301d107e601c8e6f1ef507961e9804d03fd054e261805d206614e40f290eb0a9a03b426c90e7009a0f4c0fc8f7b0072054c10281ffaac2019c20387bd03fd081681981f91ef6054c0f2854d09b2439c281816321d614e42618225010e081410380e92be206c40d2861921be3ff40078677046a4322103c1e50a9a4d3c0ed4205a06607e47bd815303ca153426c90e721d614e4261819d01d2076c12a81c901ee0dda074c3d300ba40cc07485010ea6101c3da81ffa97e521c871837d2af907e60f292f90a9907de2a290ee83df40cc0ac81532192013c7bd40d381ca037c0f78e932e6a3bf202ec05d01a607960e890ee81a7017422190eb0a9a111c0f2405d80ba034c03a805d206614fc29e90eb21da0fcc0f6c1630a25034e02e8e6f2066034c29f852f21d600844df40d3a0662b040d285151ff90176819805d01a643b429e8ac12be206c40d290df1ffa19dc10b40d380ba110c6ed84d921ce111c22890eb1dfa0fcc069405d888640cc09d805d0a7e14f487590ef21da0fcc0f6851b1dfa1f5c716405d827606748198e6f1ef6054c01c8443193a078c66f805d09b207b48738efd088e071c875816b03de03d42098e2d03c208940858759123243c202ec6c3088657bc87781f700ba3c5471f928083ef439c2708447095637dc87541ef9bb603ac07280df21523a4c77e92eb1b82107c217828883135a5c0c441ed888611440f2d6af21cd076e737816a83b3109cabf916b0a5107462a28062839703b406f90ef21d650b477e41ad8a7e43bca7590ea83530474864925304760c020bdd0332192056401c86850eae01ec0b18fc91cf206a4aec90df28920a64180417180062b3a0a4c4072635047e36086c50a2d044e26192250f2103a6076893681b70fcc99d409f801a05d204ec50502e90016076844700090206195800680d301a4040834b00260274b668ee52106) (q (ReplayFast.packedGroup 6 0xc19d82530616008418c40bd8026319a056cf1d034e3ae2021c5c703822b0200bc017002900ee01c8037015a0b3471b80bd007200ec0568f55059a040c2b6856f006e38dc4fc80cf0ce219ac1f68042820700e401d80ad1eaa00dc71b82cd04123d7c08189f92636033c1d38f970b2a23347c74103806e00e40568e37017a0b32067c039007602b47aa80371c6e0b344d193e926362caa05ec4311f2902b651d80ad006e39bc7208003158206ac72f40ad947639bc0018ac126e20702051c9a7137d0286001812e813707044df409583aa046c560406b8c4e10ea02ad6cb13b1014e093854a808f011c02a82b700a653c40084053812a011c03582b90576014c0b38f67024e1184208405380a60154aed409580a601ac02a82b90576152ca5b95da808f014c02a95db00d64f8c023836d00aa00440ea4053808e0db4a79937103aa55b402a80cf27221042023c06b00aa0ae4029816701c6049c1f783f70bfe0254023956c812b01ac02a805327c62a6a035c00700aa152439389d880ab01ac02a85390a45015600389d900d60154031816d01460574565407382fe074a035c003014201cc001809b069601ac04a40a18136000c0358635015a09ca04dc06b013601a4772956d02e1026e0358263000601ac3848073819e1042035c05500064be40318ac10b8e015400192f900c62b0403582b72d2e538c0398ce9082101ce02a800703ea087c05580a1143a0dc4201406ba7c6018c47793e300c6001c4ec93e30b8e199432f810d000601aa02ac2b70576067402a92b1031d015602a819d056e53cca78890d06da095202ac19d00aa0054958805502360db40b5405580aa067415b82bb01a2208c0148027013601cc2914055833a0adc15d806302da040c1b68055017a0054a1780d10fc61c2205ec2bb1cde5564a5180bc80ab0674031816d00aa18c2081c19d00c605b40ae8545000e0adc08194f329e24f8c0ca8055015a071202acd9f0ca6118c0be80550a4d040e0ce811b036a068c41140f9800e0de207acac10a562af2074d2a70691039e16b89f081b704c4183830501b6040ca49817881b70c1c08181208047004c011852681af018c0fa8ac080b718c455c80db04f6034c06b8ccb0dda01a42318c29004a016c109833b02de094c16f831881b72ae406d80d717ad036e55c806918520d5c06995af00b5035e10980d7068e034a06bc0d7076e2ae406d835d2a21036e358805a81af18c43f7848902ba152a069ca6d0a6a2ca2065c353058e12c202bc3c500ae138a05bc00d0a9102be51d85c70e4e04cc29240ad869605f2046c1b5137d00be1a6802e80ef035c32382a680cf1a2c53d40658d564cca021c4290085017e30481808037055c00d405d82b219f2027c0b7019501361798ef8800f017415d82b9000e0134027819a80bb0aec15c8007009a013c3f74059a2e60a6a026c0e700c6062c374400785720aec02c801f057602bc2e68059043217fc183836f06e2013c15082b700260134194832d0d161a4c34f811928f605041c788a7000e1a0429180531c3626fa026c371009901661838371009e0ae40098103024e04cc2948990809f0ae415d86c302ae013c05785cd298e01641f384e080b31b0c15d82b902ae013c18381410d160adc05783bd22e61734a63836f06e2249c15581310986004c10c832900b201740eb86591a9e0c3c1ad8b6080bb1b1c1c0895b21b240ac86d9061211e43740ad80ed007608cc02594c480b3016492b84e480b3000c1058d4f1475013e15d82b902ae1ba408594cb056e59042e686630cce19740c686c3124e0aac09882a10dd61e2409c813b054e013c30584650821013e15881fb0182254a026c013005d011e3138436807b09840bb402f84160012010cac902de30e2008d37119a1001600290ed002214f48194011802200160028fc9007a3dec080814b1bae013429c903301a6017c017802122ce07843a987550e7e1ce43fe8125098612a435b82c105f24e9c864877b29260b7411990f08043008402390e68043013401e802121d61e2c017806500be40cc0698539000a3f247bd81010296111c268863b026e3bf43a292eb0f9a13f2023c03d02d61e2ca79802f001e08a411b822f212243c40239068805f013481980d30a7200147e4803d1ef6052c01c8049009e3bf402c802121d600bc342875702c9016602f804d2066034c29c80051f9200f47bd814b0072012402c94ae809f01340278059805e07dc875402f80be013481980d30a7200147e4803d1ef6052c1e983e107b2439c87890e3070601640f087530e7e1ff4261802e80b300f43c5941b0441013e02f804d2066034c29c80051f9200f47bd814b00720124a57803d26e21e2a026c0051f9201340d59032809b013c0028fc9007a3dec02683ef07d2439c02c84d10ff9016687190eb000a3f243a287bb28e9013602c8ffd009e43ac81980ed000a3f2401e8f7b0202052c026878b035a02d4261949e809b013c875903301da43bc026852305a205a402e4059a06600f47bd8183009e43ac07680051f9204040a5805909861ccc09b4059809e05840028fc9206600f47bd90eb01da43241759091027a08ec929404fa0660164033812b1ffa00147e4819f21de5a5c749808d007a3dec0a5804f0986456c28891930152101c29493cf1629019e7fe803d1ef6) (ReplayFast.packedGroup 6 0xaa4108823d05162024016803506c64dacb8e8ee900da23ac15e803f1cd603ec09f808b04de099483d8fb9034e21240388643088a1db2036c36d0516202401a936b2e3a3ba41b18211000201f4002834f000e01b45f882d706863d5408f92b1034e3ee2036c2a9035e0bf403c8a74806b0db41458211000201f40ac802b000a0d3c1548035000e01b40ee8b6100f31904ae58251233901b60858bf0806b08f41f288eb057a3ba473580fb0116249483d400180560db400280350616000411e828b10120da40ee802d033a02ac00380b507ca23ac7aa8bcd00f201b2055c14117e10006827807d006a0c2c0ac802b06da00141b782eb1f7202ac1b4819d039207347f680431dd234649a0808f0342037c49280010886114483d80f720f2023426c82b902ea4d4a055c03506160db4002809386ca0a3c77481af02a500d6015807d06da0014049904f05d63ee401a836106ca4ac47aa82d715c500d61758fb905ca36a40ac800515fa0d8c9588f5505ae03a401a8a6115ae03fc08387a32c5e3e9439d884520fa04a425b881a81270dbc1b6828b042201f40ac802b000a0d3c404802d01623d5405a80c906c64dacb8e80ab01250326b898ae2816b001c01f812c81630b5c0748ad70202041491591d6815f039c7aa40aba5623ee40d389be8127001477482d506921e8c3b0809325fe07acaae8eee80031d540008939014e39aa000c00505aa1d5449c875f0126000497f81eb014e557473a409385aa08c4101408d82b23ba47f68043011e06840af892508a2021c83d83e720f101b6774971f1cd5010e7f68ee9127e3d52015c36d005605ac2ee80aa805700ac0ba93e306da098a015c08d2e3a011c1b6834f00da000c00282a900564ac40e093e3008611aca7580d71caa064c7d884cb01ea04e4309801c80db01b41b7836d2e3a024c057800511ca4f8c1b188cf03821bac27180d7159224540c991d0815f4f8c0578363119e010a057d3e3000a171c0a84093821a024c058844e80fb0db4002836f205201f40aa90d7030e064c7fa8e872e3a233ca7593e316e202bc20590d302f227b486a81e7016a0f7c0898756818b05d429e8a3a812b0a3ca17407d86de0314814807d035e0252062c09b137d02be7e290291d8a067cb8e8ff481370d8c0094095ae3a3be2048c24311d50236004825529e605aa03ad371036e1c249b8833301560264471407389b24a72013c02701a101660e3816480330d5432089df0032055a018c3871fb9006e4df809114122432004c031003600242f64057808e341a018c0090335006e004807506da2b040488515024900261b680090192006c02b813b03a5006e018800906da032404a80f306e2006c4ec405781222b0200dd357003500c600480e113b100260048031018a015a018c03100af0454393403180ae0ae415d82b7000e011c004836d0062058c0464031824e3d9ca8780311046046c2f580a280130454001872700120db4b658a41057201cc02bc37106da011c057811500ae282404d4057856e4c5402b8058815f0ae40038047019203ac09d8115015e043cb6540eb85760adcb8d804706da24344df40c986da03ac0648ac102ca2432075c371029e2762064c0031475031600481b880bb14e432989bf008e003c062904701d6036c86b823500ba056497e81e710621d642e9877723ae0aba034c025017a04d484488390f86101c4df8069019229b209ac0bd153205cc9c840c988d6122436880a280ff0ad4064807e8147104409b8aa5026a20dc3bf8a8102da028c556416d82ea14143184135954a26fc96e8a66824b049409a416581324762076c0ed03be1d5449c808b109211bca6040fd8576191c0bc81cf01f90586047807082170d0c19a810a82b71a949c4959f2c9903660708726805f096406c4013802600ba057c013015d055e009883482a7004c4f941518026256a0a6c0130671052e009888c8283004c532413980262afa09bc013155d04ce0098a5e823f004c56a410b80263122081c0131489032e00989e0817b004c56540b3802633ca052c0130a49020e66a81a50105024604881b1037a3f9a050c0130a4d014e029854880d3004c9ed402b8666086c472402180262b2c0658a8e8027040c05e8013004202cc08580a100d205f40528a8f18662bf40158179186e13b4099871d023e054415481fd03624dc4b67402b80d22bf4023802b004a2eb43888c10823f4eb498040b383a2042c034817d017a047c57d40a1a4ca06ec28e86bd0c5202f405095ab0166316a02dc19d0a6a016a099c069001e04cc619862924ca1af40dd851d014209ca099c02100d218442d386a712e220443d9899b0ac904be56486a50c261bcc41b877f137e2a14095c9a7004904960e181b11f6104869a78174823f4be40dd854882330f7ca8041178486510447581f105dd045629181038206042e00180bc82070084034969300d200840ee85311861033e05b9298817b02940348a02814b07740104083835638e2010c013014a00847728cdf019e0662010c01314860ccc052806900262fc400180210a3a337c05e8c390586094c0128ac90246065a010c069000605f4009802117e2499401281231e56004473787f301062a4c49d8ad0819f000cb2840a580d202940098c38814b029405ec013167102960098a43017a004c052802517e2)))) (q (q (ReplayFast.packedGroup 6 0x5a7c41885d3106e0b048eb967b005a0f2c02e4035817a0d0c069402b813a0042010c011013a26fc00880bd00322a144d588370efe0b04b3d80d3004208045614021868a5a62008c01102a60082008cac1002214b40514011836602f454289bf255220dc3f688391a2a00445368ac525a20f142cd92cd082a2b0c93c8ac880232b0405e8a85137e4aa441885d323ae20e468a88370dde15f495a91cf094e0d3c015941f14da096403f864f00c61b0c02488ff15861aec44c82cb15c2030402783bb070a029401a94fb13ee0042024c00700920134b8493f480c702f495488370efe04acb284061817a1ac43578a8280bb4b2c05e401980ba006202dc0690031015e9d8801880ab036c00c405381f20062011c023003101360848018809704c400c404997b20062003c0070031011e3368018807f194c01f40458ca61e62021c65307c901065c1801880770c6c00c40298052006201cc649003100de3118018806b194c252402d80b629e2015c53114f1009e0a2814700f6009a014c00706f1006e0ce806e8033009452080030606006c00c827a803f00a41bd40199482007c59b8bef01664b7441b877f068e006416096990b06080402085c919c9007e00d85371911006e00d8a408017002c1bb401b8006006400d809d076d006e00180b319e2222c5444019803228ec0018ac0803306740dc400b800e000401482490032027c002801b022a43f400f800b240a3e5493b89f105b641fa00fc00514060534187830d1029006e00c809f022a00042b090fc8033341c01482490032006c1838052803700a4a828019822a018c0b481d10002092453980f3003e1d3a005c0012c91001e00580070056006405280548017001c0158009003202944ec800b0e4d00660238007000200ac004801b056e27940168035006e04ec071839f010200645014037803600d4a9f82b705760004afa403580560452016c0570057006c00080130dde00d40158037193603f405081d3064a0c42015c035005a011c04f82b902c625040718f3107de0fdc2ff806b014200aa01bc047013e4a6201ac02d00360adc15c8001091205fc98a402d808e018c9d880ce8037011c000801a8057058c029402980020dd2005c001008a0dd2000c09b008600a4000800b0d662612005c36d000a01f40158029033a002c95880e71e85002e0d7819d000200a445a8243005601f41b680051dc634f47778159045600b41b092b1041e3aec16b80371e1a002c06e803512bd00de02886bb04e100b603e8001005222d4777822b1dc6056469e824300560db400280372562083c75d82d72a1a002c0168fa51e1900de06e811712bd002e01c800b10763c442b68f0307b612d44db4031833a063a014c001048600ec0248d6f0062067401481c1006301f4024804d1f7e08ac0258fb1006239040728037007609f4000824300560db400281df15e61d543ab83cf12721ce40308ecb01162124a60846d080e3f54a718fdb12860f747e993231f9d01867d8971d0c323e8c4648f1f02ce03147eb402981e60af406880770052095a026c03b26720002024c03b00024ce403e8049045608e40308079007600c4000802b214239d4a71909b009a34747778e7901161d5449c94890152052484c404d80fa0124115803b047242846de8001048603cc15e94fd013601da024c079006201f4000804904124c741758e75009a067c68e971d1fe101360728db900560db4002836f1cf21d4c3aa872d12720134777808b12ce5204a6080a72d4a190c1fd82650bde1c5c151404dae3a4dac009404980f200ec018807d0002090c015804d007e1e6415e861901f6012413e82eb267239d484d8d1d1dde00dc0768879124642642b690a0809b01e4024803b006201f413e8001048600ac1b680050576188c17593391cea00dc072804d1cf22bcc3aa83cf0e72021c4588f5f02ce42741ef83e32136538c850404d9b7a067403b8d1c807700c403e800100560dbc13b828b051e01c4036827d00760132038c27d1f623b2c720808b038201c201dc1a700e20bac0458e74806301f413e802b06de03dc03c803b04ee0a44143828b051e0134046803105d6069c0b094f31fe100c6005827d1f7e3f541158c911ade037c0ef80710eb20224a5d80311f9d023613e808d1ade0acc1c8932d01120054038408d85d6069c6de807101120e4201dc079000200ac03e836d000a0dbc048808f011a4ce4026803b247e045a01dc0df000e024c17581a7213639e43aa87570e7222c47af92f902f242742a0803b19be0bfc08c4093801609f47df822b0126025c97c8f1f29e60b5c7d180150279024e7ea93b70c46157c32981e910f21d5c7e787b90ada3f6c33483e10c8e16bc78a83ae811f026c04a408d81ee336498e407980020dbc036c8b5138d000603e800120260db400282d5005627c2000c02b00fa0db4002800105aa27c2021c02b137d00d60ce8d3d06d20a441d0400186da0014000836101250006000904f00fa01b403c8799006a067403e815900560db400281c9039a3fb40218ee91a32023c0d089250886114483d890720f213640ba4079806a0674015807d06da001415d82b900f207240e6808c80f30004827806d00f900d6000904f00fa00d4036c2eb1f7100d603e802b06da001495880ae800300046d4807d02b200ac1b68005069e) (ReplayFast.packedGroup 4 0x3a005c01b0426006c009801913ca008400581750a1e14340a5800f14e62a7c1548371008603340638067098200f405c8a370662180430580d508d60d6c00e40198042006c10980191409008600d9298801f279400782ad13ad006e00d802100260d8c04e8a3b022a036400540218022040c4d289f08037040c52189d70c66006c04f89f1030a15840ad8ba5022228fa00dc011020608745214019802634340a1816302e9005641986f4801b0674000c0111afe01240ba80110002393c00980a10022000408d801b023a0054024804d253a01cc00696b900320cbc1b5802480330c7c0b5400180024ac40104001a6e2012400c81d10ede000402481d1016d00660009371009205e462d800c80034dc40248011004e00bc01a8083003206dc03a8001139e09ac065815d12010066009803500220124000836106d6152c0ae89cf010a316c4f8801905fa008c099402f804e012494e8178804f004c505802f009e01441b0802680a301240e889010021013e9718034809b1a2c0284049802204545e2402f8c02182c017825900be117a01ac1b503a60042012c0130022000401a80bf00362f0c0918024806b14dc008402d800e0dda015c1910159008656f80108033279415680ca8023004402d80bd025e00ac0108a85006a02f4008801900c2)) (q (ReplayFast.packedGroup 3 0x495c09240078206002c00382128017001c68389d70016001c009836300520bdc0168333003220cc30f8015106e1fb45188a430a66003c36740198026002c1b1805300460152007ca1b09da015a003c00b000e003c009836313e2006402583771476045406c40198016290c4eb9137068620dc418877f0fda174c3fd8065082a475c51e81fd0b36279401b8577007602ec023400f8016003c51d804b14865994005800f1476012c521801113ae0d7400c89e50c8206144f84019800e00e402083610b76030c077400f8a620042005c01b1a0e006c009800b06c6084a005c0190036002c007803f008a145c0ba400f8032) (q (ReplayFast.packedGroup 2 0x3c412a40058006000400280150642004a002c01f000a000c7378ec1001500160018011000a000408a8a8d1cb64dc40159046801b0d84004400b800e005c0084009801e00340ce80190012002c1ba4019801a02fc0ce800b0019003e0ce800f0019005600180110002243400880590249003e09081248017) (ReplayFast.packedGroup 1 0x700060024002801100024704a90810d006602640e040099cde00160098003000a00440008009001a048419081c10062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33230 : (runProg 6 (evenMask 217) (s33230,get4 s33230 0) p33230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R (R Z7387 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z882,(R (R Z4816 u78 78) u106 106),Z882,Z882⟩,⟨(R u117 Z1907 117),(R Z5406 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6682,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4023 u78 78),(R (R Z7566 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1153,(R Z4941 u90 90),Z1153,Z1153⟩,⟨Z2058,Z5720,Z2058,Z2058⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z6829,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u90 90),(R Z7799 u46 46),(R u1 Z389 1)⟩,⟨Z1410,(R Z5109 u86 86),Z1410,Z1410⟩,⟨Z2268,Z5954,Z2268,Z2268⟩,⟨(R Z3205 u128 128),(R (R Z7008 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4612,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1668 1),(R Z5270 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u59 59),(R Z6294 u80 80),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3568,(R Z7141 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R (R Z7430 u46 46) u80 80),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R Z4856 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1955,(R Z5544 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2763 53),Z6732,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4092 u45 45) u109 109),(R (R Z7632 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1178,Z4998,Z1178,Z1178⟩,⟨Z2080,(R (R (R Z5763 u45 45) u106 106) u109 109),Z2080,Z2080⟩,⟨(R u121 Z2945 121),Z6857,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z453,(R Z4303 u90 90),(R (R Z7848 u64 64) u128 128),Z453⟩,⟨Z1476,(R (R Z5151 u86 86) u106 106),Z1476,Z1476⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6025 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3355,(R Z7053 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z707,Z4654,Z707,Z707⟩,⟨Z1744,Z5298,Z1744,Z1744⟩,⟨Z2669,Z6362,Z2669,Z2669⟩,⟨Z3596,(R Z7184 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z5568,Z1976,Z1976⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z6763 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z306,(R (R (R Z4158 u45 45) u86 86) u109 109),(R (R Z7687 u64 64) u128 128),Z306⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5029 u45 45) u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2162 u46 46),(R Z5784 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3027 121),Z6903,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z541,(R (R Z4481 u45 45) u109 109),Z541,Z541⟩,⟨Z1517,(R Z5174 u86 86),Z1517,Z1517⟩,⟨Z2472,Z6106,Z2472,Z2472⟩,⟨Z3424,(R Z7080 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u47 Z723 47),(R Z4744 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1803,(R (R Z5363 u90 90) u106 106),Z1803,Z1803⟩,⟨Z2701,Z6486,Z2701,Z2701⟩,⟨Z3674,(R (R Z7237 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3994 u78 78),Z7522,(R u4 Z153 4)⟩,⟨(R Z1070 u86 86),(R (R Z4905 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u111 111),(R (R Z5681 u45 45) u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2897,Z6793,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),Z4212,Z7746,(R u4 Z340 4)⟩,⟨Z1313,(R Z5066 u86 86),Z1313,Z1313⟩,⟨(R Z2236 u111 111),(R (R Z5821 u45 45) u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3099 u128 128),(R (R Z6942 u46 46) u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4566 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1581 96),(R (R Z5227 u45 45) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,Z6188,Z2576,Z2576⟩,⟨Z3491,Z7108,Z3491,Z3491⟩⟩,⟨⟨Z780,(R (R Z4766 u78 78) u86 86),Z780,Z780⟩,⟨(R u4 Z1837 4),(R Z5385 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6602,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3732,(R Z7298 u80 80),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R Z7398 u80 80),(R u1 Z9 1)⟩,⟨(R Z913 u86 86),(R Z4822 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1928,(R Z5412 u90 90),Z1928,Z1928⟩,⟨(R u117 Z2750 117),(R Z6694 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,(R Z4032 u78 78),Z7579,Z175⟩,⟨Z1158,(R Z4948 u90 90),Z1158,Z1158⟩,⟨Z2064,(R (R Z5728 u45 45) u109 109),Z2064,Z2064⟩,⟨(R u121 Z2933 121),Z6839,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4278 u90 90),(R (R Z7807 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5127 u86 86),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2276,(R Z5970 u80 80),Z2276,Z2276⟩,⟨Z3209,(R Z7023 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z657,(R (R Z4626 u45 45) u109 109),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5278,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6310 u80 80),Z2646,Z2646⟩,⟨Z3575,(R Z7148 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z4862 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R (R Z5551 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u117 Z2784 117),Z6738,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z250,Z4102,(R (R Z7651 u64 64) u128 128),Z250⟩,⟨Z1182,(R (R Z5004 u45 45) u109 109),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5768 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z466,(R Z4382 u106 106),Z466,Z466⟩,⟨Z1495,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1495,Z1495⟩,⟨(R (R Z2400 u78 78) u106 106),Z6034,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3375,Z7062,Z3375,Z3375⟩⟩,⟨⟨Z711,Z4674,Z711,Z711⟩,⟨(R Z1762 u106 106),(R Z5329 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,(R (R Z6397 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3632,(R Z7192 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4884 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,Z5584,Z1984,Z1984⟩,⟨(R u117 Z2836 117),Z6773,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z317,(R Z4166 u86 86),(R (R Z7696 u64 64) u128 128),Z317⟩,⟨(R u121 Z1279 121),(R (R Z5033 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2194 47),(R (R Z5793 u45 45) u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3072,(R Z6913 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z546,Z4506,Z546,Z546⟩,⟨(R Z1521 u32 32),(R Z5184 u86 86),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6126,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3441,Z7085,Z3441,Z3441⟩⟩,⟨⟨Z743,(R (R Z4751 u78 78) u86 86),Z743,Z743⟩,⟨Z1814,(R Z5369 u90 90),Z1814,Z1814⟩,⟨Z2706,Z6494,Z2706,Z2706⟩,⟨Z3690,(R (R Z7256 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4004 u78 78),(R (R Z7530 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1088,(R (R Z4911 u86 86) u106 106),Z1088,Z1088⟩,⟨(R Z2029 u111 111),(R (R Z5685 u45 45) u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2906 u128 128),(R Z6802 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4220,Z7757,(R u4 Z347 4)⟩,⟨(R u27 Z1347 27),(R (R (R Z5078 u86 86) u90 90) u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2240 u111 111),(R (R Z5826 u45 45) u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3103 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4578 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5232,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2598,Z6214,Z2598,Z2598⟩,⟨Z3531,Z7122,Z3531,Z3531⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4785 u78 78) u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R (R (R Z5390 u45 45) u90 90) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,Z7309,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R Z7402 u80 80),(R u1 Z14 1)⟩,⟨Z917,(R Z4843 u78 78),Z917,Z917⟩,⟨(R Z1945 u46 46),(R (R Z5524 u45 45) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2754 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4054,(R (R Z7596 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1164,Z4975,Z1164,Z1164⟩,⟨Z2070,Z5736,Z2070,Z2070⟩,⟨(R u121 Z2937 121),Z6846,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4289 u90 90),(R (R Z7822 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1461,(R Z5133 u86 86),Z1461,Z1461⟩,⟨(R Z2289 u106 106),Z5990,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3333,(R (R Z7036 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z664,(R (R Z4632 u45 45) u109 109),Z664,Z664⟩,⟨Z1720,(R (R Z5285 u45 45) u109 109),Z1720,Z1720⟩,⟨Z2660,(R Z6326 u80 80),Z2660,Z2660⟩,⟨Z3583,(R (R Z7162 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R Z7451 u80 80),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1968,(R (R Z5559 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6743,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4133 u86 86),Z7662,(R Z277 u86 86)⟩,⟨(R Z1208 u32 32),(R Z5012 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,(R Z5774 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2953 57),Z6885,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4392 u45 45) u109 109),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1499,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1499,Z1499⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6050,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3385,(R Z7069 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u47 Z715 47),Z4686,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1782,(R Z5334 u90 90),Z1782,Z1782⟩,⟨Z2690,Z6422,Z2690,Z2690⟩,⟨Z3639,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3977 u78 78) u86 86),Z7501,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4889 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z1995 47),(R Z5663 u106 106),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2857 u127 127),(R Z6783 u80 80),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z328,(R Z4174 u86 86),(R (R Z7704 u64 64) u128 128),Z328⟩,⟨Z1294,Z5044,Z1294,Z1294⟩,⟨(R u47 Z2207 47),Z5803,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R Z3076 u59 59),(R Z6928 u46 46),(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4524 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1564 27),(R (R Z5198 u90 90) u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2507,Z6146,Z2507,Z2507⟩,⟨Z3456,Z7090,Z3456,Z3456⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4757 u78 78) u86 86),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u4 Z1822 4),(R (R Z5375 u90 90) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,(R (R Z6530 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3696,(R Z7274 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4010 u78 78) u106 106),(R (R Z7538 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1098,(R Z4918 u86 86),Z1098,Z1098⟩,⟨Z2033,(R Z5708 u106 106),Z2033,Z2033⟩,⟨(R Z2910 u128 128),Z6810,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4225,(R (R Z7768 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R (R u27 Z1364 27) u59 59),(R (R Z5082 u86 86) u90 90),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2245,(R (R Z5832 u45 45) u109 109),Z2245,Z2245⟩,⟨Z3158,Z6976,Z3158,Z3158⟩⟩,⟨⟨Z620,(R (R Z4590 u45 45) u109 109),Z620,Z620⟩,⟨(R u96 Z1643 96),Z5253,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2606,(R Z6234 u80 80),Z2606,Z2606⟩,⟨Z3540,Z7128,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R (R (R Z5394 u45 45) u90 90) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z6638 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3782,(R (R Z7331 u64 64) u128 128),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R Z7419 u46 46) u80 80),(R u65 Z20 65)⟩,⟨Z956,(R Z4850 u78 78),Z956,Z956⟩,⟨(R Z1950 u46 46),(R (R Z5534 u45 45) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2759 53),Z6719,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4081 u106 106),(R (R Z7611 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1172,(R (R Z4994 u45 45) u109 109),Z1172,Z1172⟩,⟨Z2076,(R Z5758 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2941 121),Z6851,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u90 90),(R (R Z7836 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),(R (R (R Z5140 u45 45) u86 86) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2293,Z6006,Z2293,Z2293⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4638 u45 45) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1734,(R (R Z5289 u45 45) u109 109),Z1734,Z1734⟩,⟨Z2665,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2665,Z2665⟩,⟨Z3591,(R Z7173 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R (R Z7457 u46 46) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4874 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,(R (R Z5563 u45 45) u109 109),Z1972,Z1972⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6748,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z301,(R Z4143 u86 86),(R Z7674 u46 46),Z301⟩,⟨(R u96 Z1226 96),(R (R Z5021 u45 45) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2157 u46 46),(R Z5779 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2973 121),(R Z6897 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z523,Z4404,Z523,Z523⟩,⟨Z1507,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1507,Z1507⟩,⟨Z2454,Z6082,Z2454,Z2454⟩,⟨Z3413,(R Z7074 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z719,Z4722,Z719,Z719⟩,⟨Z1790,(R (R (R Z5355 u45 45) u90 90) u109 109),Z1790,Z1790⟩,⟨Z2697,(R (R Z6445 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3645,(R (R Z7214 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3985 u78 78) u90 90),Z7514,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R Z4895 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R (R Z5672 u45 45) u109 109),Z2013,Z2013⟩,⟨(R Z2881 u64 64),(R Z6788 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z333,(R Z4189 u90 90),Z7735,Z333⟩,⟨Z1302,(R Z5059 u86 86),Z1302,Z1302⟩,⟨Z2224,(R (R Z5817 u45 45) u109 109),Z2224,Z2224⟩,⟨Z3092,(R Z6936 u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z563 4),(R Z4556 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 Z1570 27),(R Z5203 u90 90),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z7098,Z3472,Z3472⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4761 u78 78) u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1831 4),(R (R Z5379 u90 90) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,(R (R Z6566 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3725,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7551 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1134,(R (R Z4929 u45 45) u109 109),Z1134,Z1134⟩,⟨Z2047,(R Z5715 u106 106),Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z6819,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4234,(R Z7787 u46 46),(R u68 Z373 68)⟩,⟨(R u27 Z1396 27),(R Z5104 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2261,Z5839,Z2261,Z2261⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6991 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4600,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5260 u45 45) u109 109),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2610,Z6270,Z2610,Z2610⟩,⟨Z3550,Z7135,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4795 u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5401 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2741 117),(R (R Z6669 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3789,Z7357,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R (R Z7391 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z885,(R (R (R Z4818 u45 45) u78 78) u109 109),Z885,Z885⟩,⟨(R u117 Z1909 117),(R Z5408 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4025 u78 78),Z7569,(R u68 Z172 68)⟩,⟨Z1155,(R (R Z4942 u90 90) u106 106),Z1155,Z1155⟩,⟨Z2059,Z5723,Z2059,Z2059⟩,⟨(R u121 Z2930 121),Z6831,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4270 u90 90),Z7801,(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),(R Z5111 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,Z5958,Z2273,Z2273⟩,⟨(R Z3206 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z653,(R (R Z4621 u45 45) u109 109),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5271 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u59 59),(R Z6298 u80 80),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3569,Z7143,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R Z4857 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,(R Z5545 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2780 117),(R Z6733 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z228,Z4096,Z7633,Z228⟩,⟨Z1179,Z4999,Z1179,Z1179⟩,⟨Z2081,(R (R (R Z5764 u45 45) u106 106) u109 109),Z2081,Z2081⟩,⟨Z2946,Z6861,Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4306 u90 90),(R (R (R Z7851 u46 46) u64 64) u128 128),Z459⟩,⟨Z1479,(R (R Z5152 u86 86) u106 106),Z1479,Z1479⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6026 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩,⟨⟨Z708,Z4657,Z708,Z708⟩,⟨Z1750,Z5300,Z1750,Z1750⟩,⟨Z2671,Z6372,Z2671,Z2671⟩,⟨Z3601,(R (R Z7187 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z5570,Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z6764 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z310,(R (R (R Z4160 u45 45) u86 86) u109 109),Z7689,Z310⟩,⟨(R u57 Z1242 57),(R (R Z5030 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R (R Z5789 u45 45) u109 109),Z2189,Z2189⟩,⟨(R u121 Z3028 121),Z6904,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4482 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,(R Z5176 u86 86),Z1518,Z1518⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6110 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3425,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u47 Z724 47),(R Z4745 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1805,(R (R (R Z5365 u45 45) u90 90) u109 109),Z1805,Z1805⟩,⟨Z2703,(R (R Z6489 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3675,(R Z7244 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3996 u78 78),Z7523,(R u4 Z154 4)⟩,⟨Z1077,(R Z4907 u86 86),Z1077,Z1077⟩,⟨Z2026,(R (R Z5682 u45 45) u109 109),Z2026,Z2026⟩,⟨Z2898,Z6795,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z341 4),(R Z4213 u106 106),(R (R Z7747 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1314,(R (R Z5074 u86 86) u90 90),Z1314,Z1314⟩,⟨(R Z2237 u111 111),(R (R Z5823 u45 45) u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3100 u128 128),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4567 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1582 96),Z5228,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2581,Z6190,Z2581,Z2581⟩,⟨Z3505,(R Z7114 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4768 u78 78) u90 90),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1838 4),(R Z5386 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6606,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R Z7301 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R Z7399 u80 80),(R u1 Z11 1)⟩,⟨(R Z914 u90 90),(R Z4824 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1931,(R Z5413 u90 90),Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4038 u78 78),(R Z7584 u46 46),(R u1 Z176 1)⟩,⟨Z1160,(R Z4950 u90 90),Z1160,Z1160⟩,⟨Z2065,(R (R Z5729 u45 45) u109 109),Z2065,Z2065⟩,⟨(R u121 Z2934 121),Z6840,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4281 u45 45) u90 90) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1447,(R Z5129 u86 86),Z1447,Z1447⟩,⟨Z2278,Z5974,Z2278,Z2278⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z7026 u64 64) u128 128),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z658,(R (R Z4628 u45 45) u109 109),Z658,Z658⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6314 u80 80),Z2649,Z2649⟩,⟨Z3577,Z7150,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7444 u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z4864 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,Z5552,Z1964,Z1964⟩,⟨(R u117 Z2785 117),Z6739,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,(R Z4122 u86 86),Z7652,Z251⟩,⟨Z1185,Z5005,Z1185,Z1185⟩,⟨(R u121 Z2123 121),(R Z5769 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4384 u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1496,(R Z5158 u86 86),Z1496,Z1496⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6036,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3380,(R Z7064 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u47 Z712 47),Z4678,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1763 u106 106),(R (R Z5330 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,(R (R Z6398 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3633,(R Z7193 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3942 u45 45) u109 109),Z7492,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4885 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u47 Z1986 47),Z5654,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2844 117),(R Z6775 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z321,(R Z4170 u86 86),Z7697,Z321⟩,⟨(R u121 Z1280 121),(R (R Z5034 u45 45) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2196 47),(R (R Z5794 u45 45) u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R (R Z3073 u59 59) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1530 96),(R Z5190 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z6130,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3445,Z7086,Z3445,Z3445⟩⟩,⟨⟨Z745,(R (R (R Z4752 u78 78) u86 86) u90 90),Z745,Z745⟩,⟨Z1815,(R Z5370 u90 90),Z1815,Z1815⟩,⟨Z2707,Z6501,Z2707,Z2707⟩,⟨Z3691,(R Z7261 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4005 u78 78),Z7531,(R u68 Z160 68)⟩,⟨Z1090,(R Z4912 u86 86),Z1090,Z1090⟩,⟨Z2030,Z5693,Z2030,Z2030⟩,⟨(R Z2907 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4221 u45 45) u109 109),(R (R Z7758 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u27 Z1349 27),(R (R Z5079 u86 86) u90 90),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2241 u111 111),(R (R Z5828 u45 45) u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3104 u128 128),Z6962,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4579 u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1633 96),(R Z5248 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2600,(R Z6218 u46 46),Z2600,Z2600⟩,⟨Z3534,Z7123,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R Z4787 u78 78) u90 90),Z811,Z811⟩,⟨(R u68 Z1854 68),(R (R (R Z5391 u45 45) u90 90) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3776,Z7310,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u1 Z15 1)⟩,⟨(R u27 Z935 27),(R Z4844 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1946 u46 46),Z5525,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2755 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4058 u90 90),Z7597,(R u65 Z206 65)⟩,⟨Z1165,Z4976,Z1165,Z1165⟩,⟨Z2071,Z5739,Z2071,Z2071⟩,⟨(R u121 Z2938 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4290 u90 90),(R Z7823 u46 46),(R u65 Z424 65)⟩,⟨(R Z1469 u61 61),(R Z5134 u86 86),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2290 u106 106),Z5994,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3335,(R Z7038 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z666,(R (R Z4633 u45 45) u109 109),Z666,Z666⟩,⟨Z1723,(R (R Z5286 u45 45) u109 109),Z1723,Z1723⟩,⟨Z2661,(R Z6330 u80 80),Z2661,Z2661⟩,⟨Z3585,(R (R Z7166 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4869 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1969,(R (R Z5560 u45 45) u109 109),Z1969,Z1969⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z6744 u46 46),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4134 u86 86),(R (R Z7666 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1213 96),(R (R (R Z5013 u45 45) u106 106) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2145,(R Z5775 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2954 57),(R Z6886 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,Z4394,Z493,Z493⟩,⟨Z1500,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1500,Z1500⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6052,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3386,(R Z7071 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z716,Z4702,Z716,Z716⟩,⟨Z1787,(R Z5336 u90 90),Z1787,Z1787⟩,⟨Z2692,Z6424,Z2692,Z2692⟩,⟨Z3641,Z7202,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3978 u78 78) u86 86),Z7503,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4890 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,(R (R (R Z5664 u45 45) u106 106) u109 109),Z2007,Z2007⟩,⟨Z2859,(R Z6784 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z329,(R Z4178 u86 86),(R (R Z7722 u64 64) u128 128),Z329⟩,⟨Z1296,Z5048,Z1296,Z1296⟩,⟨Z2217,Z5804,Z2217,Z2217⟩,⟨Z3086,(R (R Z6931 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z557 4),Z4530,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5199 u90 90),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R Z7091 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u4 Z1825 4),(R (R Z5376 u90 90) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2714,(R (R Z6532 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3707,(R (R Z7277 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4012 u78 78) u106 106),Z7541,(R u68 Z164 68)⟩,⟨Z1100,(R Z4919 u86 86),Z1100,Z1100⟩,⟨Z2038,(R (R (R Z5709 u45 45) u106 106) u109 109),Z2038,Z2038⟩,⟨(R Z2911 u128 128),(R Z6814 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4226,(R Z7772 u46 46),(R u68 Z366 68)⟩,⟨(R (R u27 Z1365 27) u59 59),(R (R Z5084 u86 86) u90 90),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨Z2254,(R (R Z5833 u45 45) u109 109),Z2254,Z2254⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6981 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4592 u45 45) u109 109),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5254,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2607,Z6246,Z2607,Z2607⟩,⟨Z3543,Z7129,Z3543,Z3543⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4792 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R (R (R Z5395 u45 45) u90 90) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3784,(R (R Z7342 u64 64) u128 128),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1951,Z5535,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6725,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4088,(R (R Z7622 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1174,Z4995,Z1174,Z1174⟩,⟨Z2077,(R Z5759 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2942 121),(R Z6852 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4297 u90 90),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R Z5141 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2294 u106 106),(R Z6013 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4641 u45 45) u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1735,(R (R Z5290 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2666,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2666,Z2666⟩,⟨Z3593,Z7177,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R Z7459 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R (R Z5564 u45 45) u109 109),Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R Z6749 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z302,(R (R Z4149 u86 86) u106 106),(R (R Z7677 u64 64) u128 128),Z302⟩,⟨(R u96 Z1228 96),Z5022,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2158 u46 46),(R Z5780 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2974 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z526,Z4406,Z526,Z526⟩,⟨Z1508,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1508,Z1508⟩,⟨(R u47 Z2459 47),(R (R Z6098 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3415,(R Z7076 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4733 u78 78) u86 86),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1796,(R Z5356 u90 90),Z1796,Z1796⟩,⟨Z2698,(R (R Z6446 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3647,Z7220,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3986 u78 78) u90 90),Z7516,(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z4898 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,Z5674,Z2016,Z2016⟩,⟨(R Z2883 u64 64),(R (R Z6789 u46 46) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4190 u90 90),Z7736,Z334⟩,⟨Z1305,(R Z5061 u86 86),Z1305,Z1305⟩,⟨Z2225,(R (R Z5818 u45 45) u109 109),Z2225,Z2225⟩,⟨Z3093,(R Z6937 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4557 u45 45) u106 106) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5204 u90 90),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6168 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3473,Z7099,Z3473,Z3473⟩⟩,⟨⟨Z762,(R (R Z4763 u78 78) u86 86),Z762,Z762⟩,⟨(R u4 Z1833 4),(R (R Z5380 u90 90) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2718,(R (R Z6568 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3726,(R (R Z7292 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4019 u45 45) u78 78) u109 109),(R (R Z7556 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1135,Z4933,Z1135,Z1135⟩,⟨Z2052,(R (R Z5717 u45 45) u109 109),Z2052,Z2052⟩,⟨(R u57 Z2926 57),Z6823,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4258 u90 90),(R (R Z7790 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u27 Z1397 27),(R (R Z5105 u86 86) u106 106),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2264,Z5841,Z2264,Z2264⟩,⟨(R (R Z3183 u46 46) u61 61),Z6995,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4602,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5261,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2611,(R Z6278 u46 46),Z2611,Z2611⟩,⟨Z3563,(R (R Z7136 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z859,(R (R Z4797 u78 78) u90 90),Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5403 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3792,(R Z7358 u46 46),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z888,(R Z4819 u78 78),Z888,Z888⟩,⟨(R u117 Z1913 117),(R Z5409 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4026 u78 78),(R (R Z7577 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1156,(R (R (R Z4944 u45 45) u90 90) u109 109),Z1156,Z1156⟩,⟨Z2060,(R (R Z5725 u45 45) u109 109),Z2060,Z2060⟩,⟨(R u121 Z2931 121),Z6834,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4274 u90 90) u106 106),(R (R Z7802 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u96 Z1438 96),(R Z5112 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,Z5962,Z2274,Z2274⟩,⟨(R Z3207 u128 128),(R Z7018 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z654,(R (R Z4622 u45 45) u109 109),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5275 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2639 u59 59),(R Z6302 u80 80),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3570,(R (R Z7144 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R Z7434 u80 80),(R u65 Z27 65)⟩,⟨Z970,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),Z970,Z970⟩,⟨Z1959,(R Z5547 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2781 117),Z6734,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z248,Z4097,Z7635,Z248⟩,⟨Z1180,(R Z5002 u106 106),Z1180,Z1180⟩,⟨Z2082,(R (R (R Z5765 u45 45) u106 106) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2947 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,Z4374,Z461,Z461⟩,⟨Z1481,(R (R Z5153 u86 86) u106 106),Z1481,Z1481⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6028 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩,⟨⟨(R u47 Z709 47),Z4660,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R Z1760 u106 106),Z5303,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,(R Z6386 u46 46),Z2673,Z2673⟩,⟨Z3613,(R Z7188 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1981,Z5573,Z1981,Z1981⟩,⟨(R u117 Z2833 117),Z6768,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z315,(R Z4161 u86 86),Z7691,Z315⟩,⟨(R u57 Z1245 57),(R (R Z5031 u45 45) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2190 47),(R (R Z5790 u45 45) u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z3039 121),Z6906,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4490,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1519,(R Z5179 u86 86),Z1519,Z1519⟩,⟨Z2491,Z6114,Z2491,Z2491⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩,⟨⟨(R u47 Z725 47),(R Z4747 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1808,(R Z5367 u90 90),Z1808,Z1808⟩,⟨Z2704,(R (R Z6490 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3677,(R (R Z7247 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4001 u78 78),Z7525,(R u4 Z157 4)⟩,⟨Z1084,(R Z4909 u86 86),Z1084,Z1084⟩,⟨(R Z2027 u111 111),(R (R Z5683 u45 45) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2901,Z6796,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),(R Z4214 u106 106),Z7748,(R u4 Z345 4)⟩,⟨(R u27 Z1343 27),(R (R Z5076 u86 86) u90 90),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R Z2238 u111 111),(R (R Z5824 u45 45) u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3101 u128 128),Z6946,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4570 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1587 96),Z5229,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3527,(R (R Z7117 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u68 Z1848 68),(R Z5387 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z6614 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3762,(R (R Z7303 u46 46) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7400 u80 80),(R u1 Z12 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4841 u45 45) u78 78) u109 109),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1937,(R Z5522 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2752 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4042 u78 78),(R (R Z7587 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1161,(R Z4969 u106 106),Z1161,Z1161⟩,⟨Z2067,(R (R Z5730 u45 45) u109 109),Z2067,Z2067⟩,⟨(R u121 Z2935 121),Z6842,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4282 u45 45) u90 90) u109 109),(R (R Z7817 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1449,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1449,Z1449⟩,⟨Z2285,Z5978,Z2285,Z2285⟩,⟨Z3323,(R (R Z7030 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z660,(R (R Z4629 u45 45) u109 109),Z660,Z660⟩,⟨Z1706,Z5281,Z1706,Z1706⟩,⟨Z2658,(R Z6318 u80 80),Z2658,Z2658⟩,⟨Z3579,(R (R Z7151 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7445 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z4865 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,Z5555,Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z6740,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z254,(R (R Z4125 u86 86) u90 90),Z7658,Z254⟩,⟨Z1186,Z5009,Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z5770 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4389 u45 45) u109 109),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1497,(R Z5161 u86 86),Z1497,Z1497⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6038,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3382,(R (R Z7067 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z713,Z4682,Z713,Z713⟩,⟨(R Z1764 u106 106),(R (R (R Z5332 u45 45) u90 90) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2683,(R (R Z6400 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3635,(R Z7197 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3967,Z7499,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4886 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u47 Z1988 47),(R (R Z5655 u45 45) u109 109),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2845 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z322,(R Z4172 u86 86),Z7699,Z322⟩,⟨(R (R Z1282 u90 90) u91 91),Z5038,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z6917 u80 80),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4521 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5194 u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6134,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3446,Z7087,Z3446,Z3446⟩⟩,⟨⟨Z748,(R (R Z4754 u78 78) u86 86),Z748,Z748⟩,⟨Z1816,(R (R Z5373 u90 90) u106 106),Z1816,Z1816⟩,⟨Z2709,Z6508,Z2709,Z2709⟩,⟨Z3692,(R (R Z7264 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4008 u78 78),Z7533,(R u68 Z161 68)⟩,⟨Z1093,(R (R (R Z4913 u45 45) u86 86) u109 109),Z1093,Z1093⟩,⟨Z2031,Z5694,Z2031,Z2031⟩,⟨Z2908,Z6808,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4222 u45 45) u109 109),(R (R Z7762 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u27 Z1358 27),(R (R (R (R Z5080 u45 45) u86 86) u90 90) u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,(R (R Z5829 u45 45) u109 109),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6966,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,(R Z4582 u106 106),Z599,Z599⟩,⟨(R u96 Z1634 96),(R (R Z5250 u45 45) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2602,(R (R Z6230 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3538,(R Z7124 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4788 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R (R (R Z5392 u45 45) u90 90) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z6630,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,(R (R Z7319 u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7413 u80 80),(R u1 Z16 1)⟩,⟨Z940,(R Z4845 u78 78),Z940,Z940⟩,⟨(R Z1948 u46 46),Z5526,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2757 53),(R Z6716 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4066,Z7603,(R u65 Z207 65)⟩,⟨Z1167,Z4977,Z1167,Z1167⟩,⟨Z2072,(R (R (R Z5753 u45 45) u106 106) u109 109),Z2072,Z2072⟩,⟨(R u121 Z2939 121),Z6848,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u90 90),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1470 u61 61),(R (R Z5138 u86 86) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2291 u106 106),Z6000,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3337,Z7039,Z3337,Z3337⟩⟩,⟨⟨Z669,(R (R Z4634 u45 45) u109 109),Z669,Z669⟩,⟨Z1726,(R (R Z5287 u45 45) u109 109),Z1726,Z1726⟩,⟨Z2662,(R (R Z6334 u46 46) u80 80),Z2662,Z2662⟩,⟨Z3586,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R Z7453 u80 80),Z35⟩,⟨(R u4 Z987 4),(R Z4871 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,(R (R Z5561 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6746,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4141 u86 86),Z7671,(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z5014 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2151,(R Z5776 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z6888,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4398,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1505,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1505,Z1505⟩,⟨(R u63 (R u47 Z2420 47) 63),Z6074,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3388,(R Z7072 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z717,Z4704,Z717,Z717⟩,⟨Z1788,(R Z5338 u90 90),Z1788,Z1788⟩,⟨Z2693,Z6430,Z2693,Z2693⟩,⟨Z3642,Z7203,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3982 u78 78),(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4891 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,(R Z5665 u106 106),Z2009,Z2009⟩,⟨Z2878,(R Z6785 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z330,(R Z4181 u86 86),(R (R Z7726 u64 64) u128 128),Z330⟩,⟨Z1299,Z5054,Z1299,Z1299⟩,⟨Z2219,Z5807,Z2219,Z2219⟩,⟨Z3087,(R Z6934 u80 80),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z560 4),Z4543,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u63 Z1568 63),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6154 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R (R Z7094 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4759 u78 78) u86 86),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u4 Z1827 4),(R (R Z5377 u90 90) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,(R Z6554 u46 46),Z2715,Z2715⟩,⟨Z3710,(R (R Z7282 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4016 u78 78),(R Z7542 u46 46),(R u68 Z165 68)⟩,⟨Z1101,(R Z4921 u90 90),Z1101,Z1101⟩,⟨Z2042,(R Z5710 u106 106),Z2042,Z2042⟩,⟨(R u57 Z2916 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4229,(R (R Z7775 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z5085 u86 86) u90 90),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2258,(R (R Z5835 u45 45) u109 109),Z2258,Z2258⟩,⟨(R (R Z3180 u61 61) u64 64),Z6986,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z637,Z4596,Z637,Z637⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5258 u106 106),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2608,Z6254,Z2608,Z2608⟩,⟨Z3545,Z7131,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4793 u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),(R Z5397 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3786,(R (R Z7352 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R Z7423 u80 80),(R u65 Z22 65)⟩,⟨Z966,(R Z4852 u78 78),Z966,Z966⟩,⟨Z1952,Z5536,Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z6726,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4089 u45 45) u109 109),(R (R Z7626 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1176,Z4996,Z1176,Z1176⟩,⟨Z2078,(R (R (R Z5761 u45 45) u106 106) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2943 121),Z6854,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R Z4298 u90 90),(R (R Z7842 u64 64) u128 128),Z440⟩,⟨Z1474,(R (R (R (R Z5149 u45 45) u86 86) u106 106) u109 109),Z1474,Z1474⟩,⟨Z2388,(R Z6014 u46 46),Z2388,Z2388⟩,⟨Z3352,(R Z7049 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z705,(R (R Z4642 u45 45) u109 109),Z705,Z705⟩,⟨Z1736,Z5292,Z1736,Z1736⟩,⟨Z2667,Z6350,Z2667,Z2667⟩,⟨Z3594,Z7178,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4877 u45 45) u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,Z5566,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z6750,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z303,(R (R Z4150 u86 86) u106 106),(R (R Z7681 u64 64) u128 128),Z303⟩,⟨(R Z1231 u86 86),Z5025,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2159 u46 46),(R Z5781 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2977 121),Z6901,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z532,Z4413,Z532,Z532⟩,⟨Z1509,(R Z5172 u86 86),Z1509,Z1509⟩,⟨(R u47 Z2461 47),(R (R Z6100 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3417,(R Z7077 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u47 Z721 47),(R Z4737 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1799,(R Z5359 u90 90),Z1799,Z1799⟩,⟨Z2699,(R (R Z6448 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3651,(R Z7223 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3987 u78 78) u90 90),Z7517,(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z4899 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,Z5676,Z2022,Z2022⟩,⟨Z2892,(R Z6791 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z335 4),Z4198,Z7739,(R u4 Z335 4)⟩,⟨Z1310,(R (R Z5063 u86 86) u106 106),Z1310,Z1310⟩,⟨Z2230,(R (R Z5819 u45 45) u109 109),Z2230,Z2230⟩,⟨Z3094,(R Z6940 u80 80),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4558 u45 45) u106 106) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5223,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6174 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,(R Z7103 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z773,(R (R Z4764 u78 78) u86 86),Z773,Z773⟩,⟨(R u4 Z1834 4),(R (R (R Z5382 u45 45) u90 90) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6594,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3727,(R Z7296 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z7560 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1137,(R Z4938 u90 90),Z1137,Z1137⟩,⟨Z2055,Z5718,Z2055,Z2055⟩,⟨(R u57 Z2927 57),(R Z6825 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4260 u90 90),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z384 u80 80)⟩,⟨(R u27 Z1398 27),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2266,Z5843,Z2266,Z2266⟩,⟨Z3203,(R (R Z7000 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4604,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1659,(R Z5268 u106 106),Z1659,Z1659⟩,⟨Z2613,(R (R Z6290 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3564,Z7137,Z3564,Z3564⟩⟩,⟨⟨Z864,(R Z4814 u78 78),Z864,Z864⟩,⟨(R u117 Z1900 117),(R Z5404 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3795,(R (R Z7361 u64 64) u128 128),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3808,(R (R Z7397 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4820 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1924,(R Z5410 u90 90),Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4028 u78 78),Z7578,(R u68 Z174 68)⟩,⟨Z1157,(R Z4946 u90 90),Z1157,Z1157⟩,⟨Z2061,(R (R Z5726 u45 45) u109 109),Z2061,Z2061⟩,⟨(R u121 Z2932 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4275 u90 90) u106 106),(R Z7804 u46 46),(R u1 Z396 1)⟩,⟨(R u96 Z1439 96),(R Z5113 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z5966,Z2275,Z2275⟩,⟨(R Z3208 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z655,(R (R Z4625 u45 45) u109 109),Z655,Z655⟩,⟨(R u65 Z1694 65),(R (R Z5277 u45 45) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z6306 u80 80),Z2645,Z2645⟩,⟨Z3574,Z7145,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7439 u80 80),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4861 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,(R Z5548 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2782 117),Z6737,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z249,Z4098,(R (R Z7642 u64 64) u128 128),Z249⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨Z2083,(R (R (R Z5766 u45 45) u106 106) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z462,Z4378,Z462,Z462⟩,⟨Z1485,(R (R Z5155 u86 86) u106 106),Z1485,Z1485⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6030,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨Z710,Z4663,Z710,Z710⟩,⟨Z1761,(R Z5328 u90 90),Z1761,Z1761⟩,⟨Z2677,Z6394,Z2677,Z2677⟩,⟨Z3620,(R Z7191 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4883 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 Z1982 47),Z5582,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2835 117),Z6769,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z316,(R Z4165 u86 86),Z7695,Z316⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5032 u45 45) u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2193,(R (R Z5792 u45 45) u109 109),Z2193,Z2193⟩,⟨Z3052,Z6908,Z3052,Z3052⟩⟩,⟨⟨(R Z545 u91 91),Z4498,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1520,(R Z5183 u86 86),Z1520,Z1520⟩,⟨(R (R Z2502 u80 80) u111 111),Z6122,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3430,Z7084,Z3430,Z3430⟩⟩,⟨⟨Z742,(R Z4748 u78 78),Z742,Z742⟩,⟨Z1813,(R Z5368 u90 90),Z1813,Z1813⟩,⟨Z2705,(R (R Z6492 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3689,Z7251,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4002 u78 78),Z7526,(R u4 Z158 4)⟩,⟨Z1087,(R Z4910 u86 86),Z1087,Z1087⟩,⟨(R Z2028 u111 111),(R (R Z5684 u45 45) u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2904,Z6798,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),Z4218,(R (R Z7753 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u27 Z1346 27),(R (R Z5077 u86 86) u90 90),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2239,(R (R Z5825 u45 45) u109 109),Z2239,Z2239⟩,⟨Z3102,Z6950,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z587 68),(R Z4574 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1593,Z5231,Z1593,Z1593⟩,⟨Z2585,Z6208,Z2585,Z2585⟩,⟨Z3530,Z7120,Z3530,Z3530⟩⟩,⟨⟨(R Z783 u32 32),(R Z4777 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1851 68),(R Z5388 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),Z6622,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R Z7401 u80 80),(R u1 Z13 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4842 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1940,Z5523,Z1940,Z1940⟩,⟨Z2753,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),(R Z4050 u86 86),Z7588,(R u1 Z186 1)⟩,⟨Z1163,(R (R Z4971 u45 45) u109 109),Z1163,Z1163⟩,⟨Z2068,Z5732,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R Z6844 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4285 u90 90),(R Z7819 u46 46),(R u65 Z421 65)⟩,⟨Z1450,(R Z5131 u86 86),Z1450,Z1450⟩,⟨Z2287,Z5986,Z2287,Z2287⟩,⟨Z3331,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z663,(R (R Z4631 u45 45) u109 109),Z663,Z663⟩,⟨Z1712,Z5282,Z1712,Z1712⟩,⟨Z2659,(R Z6322 u80 80),Z2659,Z2659⟩,⟨Z3582,(R (R Z7157 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7449 u46 46) u80 80),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R Z4866 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z5556,Z1966,Z1966⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4126 u86 86) u90 90),(R (R Z7659 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),Z5010,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,(R Z5772 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2952 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4390 u45 45) u109 109),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1498,(R Z5163 u86 86),Z1498,Z1498⟩,⟨(R u47 Z2410 47),(R Z6042 u80 80),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3384,(R Z7068 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u47 Z714 47),Z4683,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1765,(R Z5333 u90 90),Z1765,Z1765⟩,⟨Z2689,Z6402,Z2689,Z2689⟩,⟨Z3637,(R (R Z7198 u46 46) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3974 u78 78),(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4887 u78 78),Z1023,Z1023⟩,⟨Z1990,Z5659,Z1990,Z1990⟩,⟨(R u117 Z2848 117),(R Z6781 u80 80),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,(R Z4173 u86 86),Z7703,Z327⟩,⟨Z1291,Z5042,Z1291,Z1291⟩,⟨(R u47 Z2202 47),Z5800,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R (R Z3075 u59 59) u64 64),Z6923,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4522 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R Z5197 u90 90),Z1553,Z1553⟩,⟨(R (R Z2506 u80 80) u128 128),Z6140,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3454,Z7089,Z3454,Z3454⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4756 u78 78) u86 86),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1818,(R (R (R (R Z5374 u45 45) u90 90) u106 106) u109 109),Z1818,Z1818⟩,⟨Z2710,Z6514,Z2710,Z2710⟩,⟨Z3694,(R (R Z7271 u64 64) u128 128),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4009 u78 78) u106 106),Z7537,(R u68 Z162 68)⟩,⟨Z1096,(R Z4914 u86 86),Z1096,Z1096⟩,⟨Z2032,Z5698,Z2032,Z2032⟩,⟨(R Z2909 u128 128),Z6809,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4224 u45 45) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R (R u27 Z1363 27) u59 59),(R (R Z5081 u86 86) u90 90),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2243,(R (R Z5830 u45 45) u109 109),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z602,(R (R Z4589 u45 45) u109 109),Z602,Z602⟩,⟨(R u96 Z1637 96),Z5252,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2605,(R (R Z6232 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3539,(R (R Z7127 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z5393 u45 45) u90 90) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6634,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3780,(R Z7328 u46 46),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R Z7414 u80 80),(R u1 Z18 1)⟩,⟨Z947,(R (R Z4849 u78 78) u106 106),Z947,Z947⟩,⟨(R Z1949 u46 46),Z5528,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2758 53),Z6718,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4080,(R (R Z7604 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1169,Z4991,Z1169,Z1169⟩,⟨Z2073,(R Z5754 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2940 121),Z6850,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),(R (R Z7832 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1471 u61 61),(R Z5139 u86 86),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2292 u106 106),Z6002,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3339,Z7040,Z3339,Z3339⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4637 u45 45) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1729,(R (R Z5288 u45 45) u109 109),Z1729,Z1729⟩,⟨Z2663,(R Z6342 u80 80),Z2663,Z2663⟩,⟨Z3589,(R (R Z7172 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R Z7456 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4872 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R (R Z5562 u45 45) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2810 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z4142 u86 86),(R (R Z7672 u64 64) u128 128),Z281⟩,⟨(R u96 Z1217 96),(R Z5019 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2152,(R Z5777 u106 106),Z2152,Z2152⟩,⟨(R u57 Z2956 57),Z6896,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z515,Z4402,Z515,Z515⟩,⟨Z1506,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1506,Z1506⟩,⟨(R u63 (R u47 Z2421 47) 63),Z6078,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3390,(R Z7073 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u47 Z718 47),Z4714,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1789,(R (R Z5353 u90 90) u106 106),Z1789,Z1789⟩,⟨Z2694,Z6442,Z2694,Z2694⟩,⟨Z3644,Z7205,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3984 u78 78),Z7512,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4894 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R Z5670 u106 106),Z2010,Z2010⟩,⟨(R Z2880 u64 64),(R Z6787 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z332,(R Z4182 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),Z332⟩,⟨Z1300,(R (R Z5057 u86 86) u90 90),Z1300,Z1300⟩,⟨Z2223,Z5808,Z2223,Z2223⟩,⟨Z3088,(R Z6935 u80 80),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z561 4),(R Z4554 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u63 Z1569 63),(R Z5201 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6165 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,Z7097,Z3471,Z3471⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u4 Z1828 4),(R (R Z5378 u90 90) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,(R (R Z6565 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3713,(R (R Z7286 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R Z7545 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1129,Z4923,Z1129,Z1129⟩,⟨Z2044,(R Z5713 u106 106),Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z6818,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4230,(R Z7783 u46 46),(R u68 Z372 68)⟩,⟨Z1394,(R Z5103 u86 86),Z1394,Z1394⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6990,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z639,Z4599,Z639,Z639⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5259,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2609,Z6258,Z2609,Z2609⟩,⟨Z3548,(R Z7133 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4794 u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R Z5399 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z6666,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3787,Z7354,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R Z7428 u80 80),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R Z4854 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1954,(R (R (R Z5543 u45 45) u106 106) u109 109),Z1954,Z1954⟩,⟨(R u53 Z2762 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4090 u45 45) u109 109),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1177,Z4997,Z1177,Z1177⟩,⟨Z2079,(R (R (R Z5762 u45 45) u106 106) u109 109),Z2079,Z2079⟩,⟨(R u121 Z2944 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z446,(R Z4302 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),Z446⟩,⟨Z1475,(R (R Z5150 u86 86) u106 106),Z1475,Z1475⟩,⟨(R (R Z2395 u106 106) u109 109),Z6022,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3353,(R (R Z7052 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z706,(R (R Z4644 u45 45) u109 109),Z706,Z706⟩,⟨Z1739,Z5294,Z1739,Z1739⟩,⟨Z2668,Z6358,Z2668,Z2668⟩,⟨Z3595,Z7179,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6751,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z304,(R (R (R Z4157 u45 45) u86 86) u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),Z304⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z5783 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z6902 u80 80),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R Z540 u91 91),Z4414,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1510,(R Z5173 u86 86),Z1510,Z1510⟩,⟨(R u47 Z2463 47),Z6102,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3422,(R (R Z7078 u46 46) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z722,(R (R (R Z4743 u45 45) u78 78) u109 109),Z722,Z722⟩,⟨Z1802,(R Z5361 u90 90),Z1802,Z1802⟩,⟨Z2700,(R Z6478 u46 46),Z2700,Z2700⟩,⟨Z3671,(R (R Z7226 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3988 u78 78) u90 90),(R (R Z7521 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4901 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2024 u111 111),(R (R Z5680 u45 45) u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2895,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),Z4205,(R (R Z7740 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1311,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1311,Z1311⟩,⟨Z2235,(R (R Z5820 u45 45) u109 109),Z2235,Z2235⟩,⟨Z3098,(R Z6941 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4559 u45 45) u106 106) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u63 Z1573 63),(R Z5225 u106 106),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2560,Z6184,Z2560,Z2560⟩,⟨Z3489,(R (R Z7106 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4765 u78 78) u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1836 4),(R Z5383 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3729,(R Z7297 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4021 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1151,(R Z4940 u90 90),Z1151,Z1151⟩,⟨Z2056,Z5719,Z2056,Z2056⟩,⟨(R u57 Z2928 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R Z4265 u90 90),(R (R Z7796 u64 64) u128 128),Z387⟩,⟨(R u27 Z1403 27),(R Z5108 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2267,Z5848,Z2267,Z2267⟩,⟨Z3204,Z7007,Z3204,Z3204⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4611,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R (R (R Z5269 u45 45) u106 106) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R (R Z6292 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3566,Z7140,Z3566,Z3566⟩⟩,⟨⟨Z879,(R Z4815 u78 78),Z879,Z879⟩,⟨(R u117 Z1903 117),(R Z5405 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R Z6674 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3799,(R (R Z7369 u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33230 ok33230)
