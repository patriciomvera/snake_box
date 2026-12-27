import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112160789856310) (lf 155653) (lf 155653)) (node (lf 7583703087) (lf 112158239719478) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419557713788998) (lf 1044912086343974924) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304358887615) (lf 114355383959608) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288604689) (lf 927837185984806956) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124557991190806554) (lf 1144016568390123578) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 8560145015501272629268) (lf 843875) (lf 843875)) (lf 3375405)) (node (node (lf 12684845197) (lf 119854284357676) (lf 12684845197) (lf 12684845197)) (node (lf 1459208065340948484) (lf 1144039658134306916) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1663147) (lf 846764694902800416) (lf 1663147) (lf 1663147)) (lf 3490139)) (node (node (lf 88859811120682653817520134) (lf 1026919677798301748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697804) (lf 1022425980218163268) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389599349) (lf 8560145025396877279270) (lf 8389599349) (lf 8389599349)) (lf 98966650126343))) (node (node (node (lf 565253) (lf 102265185501242) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 1035953265466703926) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 1153012773601722382) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 7674728343549600366652) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 98963563118636) (lf 12013756563) (lf 12013756563)) (node (lf 8389107765) (lf 1026932873280389196) (lf 8389107765) (lf 8389107765)) (node (lf 9003074083391570215076) (lf 738672805482364950) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031)) (node (node (lf 122606352326807) (lf 810743594062610478) (lf 122606352326807) (lf 122606352326807)) (node (lf 127008023109831) (lf 124809469067276) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484301) (lf 7010609512704666730528) (lf 16980484301) (lf 16980484301)) (lf 3457383)) (node (node (lf 7046897705) (lf 7896125296833490157620) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 17181728990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 936852081955274800) (lf 8121147447) (lf 8121147447)) (lf 1144013269854748679))) (node (node (node (lf 11476770955) (lf 1035941174596911182) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 8486421110491804434490) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331803290) (lf 1153030365788028942) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 936853182272372798) (lf 3195149) (lf 3195149))) (node (node (lf 14362534034) (lf 927843783054671916) (lf 14362534034) (lf 14362534034)) (node (lf 69823216705583) (lf 1035941171509903438) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 7674701301061115166742) (lf 62129454243881) (lf 62129454243881)) (lf 3440961)) (node (node (lf 1318945) (lf 8043618181331607306286) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 1022431475360464928) (lf 6107553867) (lf 6107553867)) (node (lf 17114718383) (lf 1153035864554209312) (lf 17114718383) (lf 17114718383)) (lf 3539313)) (node (node (lf 837765199679471754) (lf 963869284357554228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 7231844329804901122060) (lf 1728595) (lf 1728595)) (node (lf 1024123) (lf 140750776483888) (lf 1024123) (lf 1024123)) (lf 95668115193900))) (node (node (node (lf 9961448974183116652550) (lf 125354929684580) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279136309) (lf 8412697184591615311930) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202699579551) (lf 7674593213570546450452) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 122059750080592) (lf 3162391) (lf 3162391))) (node (node (lf 10671579275) (lf 1144026463994478636) (lf 10671579275) (lf 10671579275)) (node (lf 4228259873) (lf 1135024762163953750) (lf 4228259873) (lf 4228259873)) (node (lf 909355) (lf 1044919782925008922) (lf 909355) (lf 909355)) (lf 3359055)) (node (node (lf 55528894275619) (lf 9298122879135705120814) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 124808529051704) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 90166127951908) (lf 811091) (lf 811091)) (lf 3391869)) (node (node (lf 34637904994319) (lf 1135006070466347060) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564352149) (lf 1044912086343614476) (lf 14564352149) (lf 14564352149)) (node (lf 141304224653501) (lf 122058407641144) (lf 141304224653501) (lf 141304224653501)) (lf 918829992099020846)))) (node (node (node (node (lf 155659) (lf 125354929586230) (lf 155659) (lf 155659)) (node (lf 7583703081) (lf 113257214492726) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881943) (lf 8559955861018387841038) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773386943) (lf 1044953867785797688) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 1035923578652311596) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 8412643151291691417676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892579) (lf 140747421220884) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 12684796045) (lf 1035953265466703916) (lf 12684796045) (lf 12684796045)) (node (lf 1679557) (lf 1135033558256975974) (lf 1679557) (lf 1679557)) (node (lf 8389533805) (lf 972865486348222496) (lf 8389533805) (lf 8389533805)) (lf 3375457)) (node (node (lf 15436406946) (lf 1144013269854765108) (lf 15436406946) (lf 15436406946)) (node (lf 61028331806791) (lf 124809469526084) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566517) (lf 140752387883046) (lf 8389566517) (lf 8389566517)) (lf 125354929586181))) (node (node (node (lf 581639) (lf 927853684028194892) (lf 581639) (lf 581639)) (node (lf 1482805) (lf 1144039658134208566) (lf 1482805) (lf 1482805)) (node (lf 1777879) (lf 122055320535054) (lf 1777879) (lf 1777879)) (node (lf 3449251) (lf 7969930291925018607676) (lf 3449251) (lf 3449251))) (node (node (lf 10182836929063844724740) (lf 102258474139692) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980091067) (lf 9298194953222417596492) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 82467130572822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522871)) (node (node (lf 105014032031895) (lf 810743598491795502) (lf 105014032031895) (lf 105014032031895)) (node (lf 1777863) (lf 140754333843470) (lf 1777863) (lf 1777863)) (node (lf 7584211023) (lf 8560136014899087638560) (lf 7584211023) (lf 7584211023)) (lf 3359083)) (node (node (lf 3959791659) (lf 918833288083767348) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092016033906830) (lf 666609713886167052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 140750105313328) (lf 7986798679) (lf 7986798679)) (lf 102262098051079))) (node (node (node (lf 13624270987) (lf 1144027565653999694) (lf 13624270987) (lf 13624270987)) (node (lf 1098977826827436180) (lf 7896134307331279798330) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369947) (lf 1153049057485979662) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 122058542121022) (lf 3326221) (lf 3326221))) (node (node (lf 2214797335) (lf 1035930175722176556) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866543) (lf 1144027563506401358) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642281) (lf 882787996511272982) (lf 66528037642281) (lf 66528037642281)) (lf 3195205)) (node (node (lf 1335331) (lf 837765196256067630) (lf 1335331) (lf 1335331)) (node (lf 13893214411) (lf 140752723378208) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510992464) (lf 140748226527264) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539315)) (node (node (lf 26941055082509) (lf 981883682330198068) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1153009474932572172) (lf 6107586627) (lf 6107586627)) (node (lf 2072827) (lf 1044949469739221040) (lf 2072827) (lf 2072827)) (lf 112160789856300))) (node (node (node (lf 113810124955787) (lf 126454441377894) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088606) (lf 936830091722620948) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293463) (lf 1153049061915164752) (lf 3293463) (lf 3293463))) (node (node (lf 14698111123) (lf 113257214492716) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 1026940569324912730) (lf 3825606689) (lf 3825606689)) (node (lf 109412288176133264657432618) (lf 140747823579162) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369)) (node (node (lf 88253503491431971867082756) (lf 1026916380069101614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140365) (lf 8255143992) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023669) (lf 1044925280483508260) (lf 2023669) (lf 2023669)) (lf 3506557)) (node (node (lf 91277957943850287122169870) (lf 963872580610506806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449493) (lf 76971988418572) (lf 16443449493) (lf 16443449493)) (node (lf 1153060609606910140) (lf 936853181466918968) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1135002774213197870)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549069316150) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 1035945568885194806) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 7305586271203111387150) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 17180622904) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5570224147) (lf 1144009971319816236) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 963882478497087564) (lf 1548349) (lf 1548349)) (node (lf 64328745951333) (lf 8559982887014198624278) (lf 64328745951333) (lf 64328745951333)) (lf 3260721)) (node (node (lf 103364428988556) (lf 1144039658134208556) (lf 103364428988556) (lf 103364428988556)) (node (lf 47834057990211) (lf 139646433427568) (lf 47834057990211) (lf 47834057990211)) (node (lf 7315693645) (lf 140748226166816) (lf 7315693645) (lf 7315693645)) (lf 3514795)) (node (node (lf 3288670247) (lf 8043618184630142189620) (lf 3288670247) (lf 3288670247)) (node (lf 12322920480632667160590) (lf 124808529150032) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980549813) (lf 114354578456624) (lf 16980549813) (lf 16980549813)) (lf 119852807585797))) (node (node (node (lf 1006739467) (lf 1035940075085283404) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 1144040757645852726) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388745191374874) (lf 1044913185855307790) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3383707) (lf 972880879779774524) (lf 3383707) (lf 3383707))) (node (node (lf 1220755) (lf 119852807667756) (lf 1220755) (lf 1220755)) (node (lf 4228341815) (lf 1135019264605880396) (lf 4228341815) (lf 4228341815)) (node (lf 135805189808295) (lf 1044917583901753366) (lf 135805189808295) (lf 135805189808295)) (lf 3440955)) (node (node (lf 122608365592731) (lf 963865983540707374) (lf 122608365592731) (lf 122608365592731)) (node (lf 1908933) (lf 1022424877619511318) (lf 1908933) (lf 1908933)) (node (lf 7449927727) (lf 1153025968949411872) (lf 7449927727) (lf 7449927727)) (lf 3260781)) (node (node (lf 3154468875) (lf 8043708256622689763380) (lf 3154468875) (lf 3154468875)) (node (lf 7583965263) (lf 675616913140924428) (lf 7583965263) (lf 7583965263)) (node (lf 17114783959) (lf 1044939574134423600) (lf 17114783959) (lf 17114783959)) (lf 117655261069319))) (node (node (node (lf 1155085) (lf 117658348355670) (lf 1155085) (lf 1155085)) (node (lf 34638441930775) (lf 927843785873408058) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245099727) (lf 7674539170375017906196) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260687) (lf 1153049060707205182) (lf 3260687) (lf 3260687))) (node (node (lf 3825410069) (lf 1144016568389681196) (lf 3825410069) (lf 3825410069)) (node (lf 139650796044462) (lf 981902374027870294) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 999913476552523798) (lf 909421) (lf 909421)) (lf 3211591)) (node (node (lf 11476967587) (lf 7896125293534955274286) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 6644236336) (lf 13893198019) (lf 13893198019)) (node (lf 13577312604388730732592) (lf 882795691481890852) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3424633)) (node (node (lf 90673421238059478307651620) (lf 1026919679140855860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 747674507178983436) (lf 1728707) (lf 1728707)) (node (lf 2072701) (lf 1044953867785797680) (lf 2072701) (lf 2072701)) (lf 125354929586220))) (node (node (node (lf 113261375774858) (lf 139648580960368) (lf 113261375774858) (lf 113261375774858)) (node (lf 8120639513) (lf 9298185936127558189114) (lf 8120639513) (lf 8120639513)) (node (lf 6241853473) (lf 140747420860436) (lf 6241853473) (lf 6241853473)) (node (lf 3244315) (lf 127558247841884) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 981902372551442476) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441185969377509408) (lf 119854821408858) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1941707) (lf 999913476820959258) (lf 1941707) (lf 1941707)) (lf 3473751)) (node (node (lf 15302172834) (lf 1135002771931398190) (lf 15302172834) (lf 15302172834)) (node (lf 100344827939109294114947084) (lf 17180680248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023635) (lf 1044926379994775590) (lf 2023635) (lf 2023635)) (lf 3408255)) (node (node (lf 1071952929991475342) (lf 102262098051126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134154915823764) (lf 8560136003903971360780) (lf 134154915823764) (lf 134154915823764)) (node (lf 14093884496544902529086) (lf 1044939574134423608) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 927840489888661556)))) (node (node (node (node (lf 106663500726410) (lf 963872585442574394) (lf 106663500726410) (lf 106663500726410)) (node (lf 3959840803) (lf 1026940568519524406) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 7231844330904412749838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 7674701321951836094524) (lf 17249059068) (lf 17249059068))) (node (node (lf 10403094675) (lf 927840484519739436) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504365) (lf 981896876469731404) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076771388835266596) (lf 7231844335302459260950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391797)) (node (node (lf 105014166282395) (lf 138546787516460) (lf 105014166282395) (lf 105014166282395)) (node (lf 12027736550504384708614) (lf 124803965386764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315497005) (lf 936836688792453152) (lf 7315497005) (lf 7315497005)) (lf 3457381)) (node (node (lf 3825541157) (lf 837768494790950964) (lf 3825541157) (lf 3825541157)) (node (lf 122609439695047) (lf 124809066020952) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023543) (lf 127550328602672) (lf 2023543) (lf 2023543)) (lf 139646432804871))) (node (node (node (lf 1812062219) (lf 1144026466142371916) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025196665124454420) (lf 138546787582006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245066907) (lf 1153024868229808142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 140750105575484) (lf 3260681) (lf 3260681))) (node (node (lf 10256777027746147745798) (lf 8053506092) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341879) (lf 963883578008715342) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 1044917583901818902) (lf 1908841) (lf 1908841)) (lf 3244351)) (node (node (lf 7010483411371519295630) (lf 1144009971319881774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1663051) (lf 124805307629600) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 7674737335355692335136) (lf 17114718439) (lf 17114718439)) (lf 3441009)) (node (node (lf 12550791339) (lf 9298086853637220974644) (lf 12550791339) (lf 12550791339)) (node (lf 7583965201) (lf 8559964867118130970636) (lf 7583965201) (lf 7583965201)) (node (lf 13872496543863466164280) (lf 122058944577584) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 8053981189))) (node (node (node (lf 13758472331) (lf 119857371611226) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 8486466146488078221370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245034143) (lf 8560009907512451268628) (lf 122610245034143) (lf 122610245034143)) (node (lf 3227925) (lf 999913479773749318) (lf 3227925) (lf 3227925))) (node (node (lf 5973155865) (lf 1026932871938015276) (lf 5973155865) (lf 5973155865)) (node (lf 4228358193) (lf 9371972927815693402198) (lf 4228358193) (lf 4228358193)) (node (lf 892971) (lf 140752387751958) (lf 892971) (lf 892971)) (lf 3391821)) (node (node (lf 12013887651) (lf 9298086850338686091310) (lf 12013887651) (lf 12013887651)) (node (lf 14698504331) (lf 124808529051696) (lf 14698504331) (lf 14698504331)) (node (lf 958515) (lf 140748494602276) (lf 958515) (lf 958515)) (lf 3539321)) (node (node (lf 1433647) (lf 1035926878395613236) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 936825693676109836) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675216444) (lf 17181687856) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 138549069316140))) (node (node (node (lf 5435957263) (lf 810743593928343596) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550665770) (lf 9298194943326812946490) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520221224992) (lf 7674692292762348781588) (lf 193520221224992) (lf 193520221224992)) (lf 3309861)) (node (node (lf 10805797005) (lf 117655797940268) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 1035953266674679908) (lf 13624713411) (lf 13624713411)) (node (lf 1958091) (lf 738678303577374752) (lf 1958091) (lf 1958091)) (lf 3359067)) (node (node (lf 1368103) (lf 918833285130797108) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 124807186972732) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 140748628885542) (lf 1859763) (lf 1859763)) (lf 3539327)) (node (node (lf 3288719405) (lf 927853678659469366) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 882782498953134092) (lf 1761367) (lf 1761367)) (node (lf 141304358953199) (lf 1044942872669356088) (lf 141304358953199) (lf 141304358953199)) (lf 98966650683444))))) (node (node (node (node (node (lf 90119) (lf 113260301500470) (lf 90119) (lf 90119)) (node (lf 3288703017) (lf 1144026463994478646) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419557713788950) (lf 140746884349964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358756543) (lf 122059749982264) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5436088337) (lf 963865983540641836) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559979) (lf 1135009369001230394) (lf 105016045559979) (lf 105016045559979)) (node (lf 811075) (lf 1153025968144105492) (lf 811075) (lf 811075)) (lf 3391789)) (node (node (lf 10805747853) (lf 119854821228588) (lf 10805747853) (lf 10805747853)) (node (lf 1459221259480481796) (lf 1135032458745413732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023323630321834) (lf 855771894291759136) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539291)) (node (node (lf 127005338427555) (lf 98963563135028) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062962225558880396) (lf 1022431477776384068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131109) (lf 1153025969352065062) (lf 8121131109) (lf 8121131109)) (lf 10603642885))) (node (node (node (lf 122887) (lf 102265185566778) (lf 122887) (lf 122887)) (node (lf 12550824099) (lf 125351842578486) (lf 12550824099) (lf 12550824099)) (node (lf 5973401625) (lf 78069084061710) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 8560172059089269456956) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 98964099989548) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 9371972922318135263308) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 105014166282383) (lf 6862999539014284247086) (lf 105014166282383) (lf 105014166282383)) (node (lf 1035945575865442498) (lf 1022405085873045518) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 7674692299359418548256) (lf 1957999) (lf 1957999)) (lf 3539303)) (node (node (lf 1400875) (lf 8043699249423435006004) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 5903597691702104670220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 103360267518000) (lf 8523800679) (lf 8523800679)) (lf 1035930175722176517))) (node (node (node (lf 13624254603) (lf 113260301779022) (lf 13624254603) (lf 13624254603)) (node (lf 846776247694688404) (lf 918836586081779770) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1126020317460381850) (lf 1153040261392826382) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 999913479236878398) (lf 3244301) (lf 3244301))) (node (node (lf 14362591383) (lf 963872580610506796) (lf 14362591383) (lf 14362591383)) (node (lf 69823216672815) (lf 1035941172046774350) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642341) (lf 8560145016600784257046) (lf 66528037642341) (lf 66528037642341)) (lf 3473729)) (node (node (lf 270361) (lf 8412553062806469427246) (lf 270361) (lf 270361)) (node (lf 5302214667) (lf 1022435873407041568) (lf 5302214667) (lf 5302214667)) (node (lf 16040714415) (lf 999917875270189088) (lf 16040714415) (lf 16040714415)) (lf 3359091)) (node (node (lf 26941055131661) (lf 9298122882434240004148) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7674566187574735667212) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 972891874627551280) (lf 1040507) (lf 1040507)) (lf 98966650126380))) (node (node (node (lf 9961593089371192508422) (lf 125354929750116) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825655849) (lf 8486484160886587736122) (lf 3825655849) (lf 3825655849)) (node (lf 140202699514015) (lf 8560036929110215540756) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211543) (lf 140751447752784) (lf 3211543) (lf 3211543))) (node (node (lf 12550660251) (lf 963883575726948396) (lf 12550660251) (lf 12550660251)) (node (lf 4094107697) (lf 1144031961552912470) (lf 4094107697) (lf 4094107697)) (node (lf 811083) (lf 140747823513626) (lf 811083) (lf 811083)) (lf 3408207)) (node (node (lf 29140078370853) (lf 8412697177994545545262) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688525) (lf 118753900298296) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 1044925280483213348) (lf 811059) (lf 811059)) (lf 3416479)) (node (node (lf 34637770743823) (lf 1144013269855305780) (lf 34637770743823) (lf 34637770743823)) (node (lf 14161584277) (lf 140746883989516) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609606975724) (lf 1044938474622779448) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 927837191353778222)))) (node (node (node (node (lf 548875) (lf 126454441230390) (lf 548875) (lf 548875)) (node (lf 7583703057) (lf 113257751363638) (lf 7583703057) (lf 7583703057)) (node (lf 119311441649815) (lf 1153002877996924942) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099734106334) (lf 140751984590904) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5570207763) (lf 95665028186156) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 927853681478058060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859779) (lf 1044957169273602068) (lf 1859779) (lf 1859779)) (lf 3359023)) (node (node (lf 87971266199692) (lf 125351842578476) (lf 87971266199692) (lf 87971266199692)) (node (lf 1876165) (lf 1144040757645934694) (lf 1876165) (lf 1876165)) (node (lf 7584194637) (lf 87967104630816) (lf 7584194637) (lf 7584194637)) (lf 3408225)) (node (node (lf 15436464295) (lf 7527109350565335220276) (lf 15436464295) (lf 15436464295)) (node (lf 44535523106831) (lf 1044959921273897028) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564533) (lf 103358120001584) (lf 7852564533) (lf 7852564533)) (lf 125354929586183))) (node (node (node (lf 204807) (lf 963882481047224396) (lf 204807) (lf 204807)) (node (lf 33538930286629) (lf 126451354222646) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 1044913185855242254) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 936852082760745020) (lf 3482023) (lf 3482023))) (node (node (lf 1243022085866012676) (lf 112155286749228) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980091061) (lf 112158240014412) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798886) (lf 882787994900496406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309881)) (node (node (lf 122606218076311) (lf 837765192095285294) (lf 122606218076311) (lf 122606218076311)) (node (lf 1908935) (lf 1022424877485293588) (lf 1908935) (lf 1908935)) (node (lf 7584210991) (lf 1153024869437767712) (lf 7584210991) (lf 7584210991)) (lf 3391851)) (node (node (lf 3020251147) (lf 9298077846437966217268) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 936853181466918960) (lf 7986798647) (lf 7986798647)) (lf 113257214492677))) (node (node (node (lf 11476885643) (lf 981902377114878038) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319459988) (lf 8412643141396086767674) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 68725718605901) (lf 675621311724306452) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162383) (lf 140750239793214) (lf 3162383) (lf 3162383))) (node (node (lf 3825410071) (lf 102262098051116) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866527) (lf 1135020364117508174) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282160193960349040680) (lf 8560172038198548529174) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227973)) (node (node (lf 2617548835) (lf 9297996778346138517550) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 1022420480512458788) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 140752387833888) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3252619)) (node (node (lf 33538124849165) (lf 981883682867068980) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 738667307924226060) (lf 6107586579) (lf 6107586579)) (node (lf 2089211) (lf 140751447654448) (lf 2089211) (lf 2089211)) (lf 113260301500460))) (node (node (node (lf 113811198828687) (lf 1144040759793533030) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 8486529196882861523002) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530023070) (lf 81370034864148) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326231) (lf 122060286951512) (lf 3326231) (lf 3326231))) (node (node (lf 12550627467) (lf 113257751363628) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969646010416) (lf 1026940569861783642) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1958125) (lf 7674692296060883664922) (lf 1958125) (lf 1958125)) (lf 3359063)) (node (node (lf 88255274378863047984037892) (lf 1035923579323858990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458639373) (lf 14898978872) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007267) (lf 140748494962724) (lf 2007267) (lf 2007267)) (lf 3539325)) (node (node (lf 131403384938639) (lf 981886979388424246) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 1044912086343680012) (lf 16443285653) (lf 16443285653)) (node (lf 1139548161054703804) (lf 972881979022753848) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 98966650142772)))) (node (node (node (node (lf 1204363) (lf 139648580960310) (lf 1204363) (lf 1204363)) (node (lf 3557187619) (lf 117655261069366) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571270) (lf 1153003977508569102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 127558247841848) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3422773267) (lf 98959670804524) (lf 3422773267) (lf 3422773267)) (node (lf 4094124085) (lf 9298122895628379537484) (lf 4094124085) (lf 4094124085)) (node (lf 57731139018789) (lf 6051252714582900473878) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 103364831641740) (lf 126451354222636) (lf 103364831641740) (lf 103364831641740)) (node (lf 56630687948871) (lf 1144052852273938544) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 846764694902865952) (lf 7315693613) (lf 7315693613)) (lf 3375461)) (node (node (lf 3825541159) (lf 8412553066105004310580) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300559) (lf 122059750137936) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007269) (lf 118753161838640) (lf 2007269) (lf 2007269)) (lf 119852807585799))) (node (node (node (lf 1812045835) (lf 112160790151244) (lf 1812045835) (lf 1812045835)) (node (lf 93089501971846011145191444) (lf 8053981238) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765696388745191309338) (lf 140747018272782) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3178761) (lf 1153040264479834172) (lf 3178761) (lf 3178761))) (node (node (lf 1482901) (lf 125351036895276) (lf 1482901) (lf 1482901)) (node (lf 4228341807) (lf 1144026463994839116) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 140747555078166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723)) (node (node (lf 105014031999119) (lf 1026916379263418414) (lf 105014031999119) (lf 105014031999119)) (node (lf 1777873) (lf 1022424877887946778) (lf 1777873) (lf 1777873)) (node (lf 8523735119) (lf 7674728328156437577760) (lf 8523735119) (lf 8523735119)) (lf 3285391)) (node (node (lf 3959775267) (lf 8412643138097551884340) (lf 3959775267) (lf 3959775267)) (node (lf 5436465169) (lf 7231799293808627335180) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 140750239547440) (lf 16577781975) (lf 16577781975)) (lf 1144031961552699397))) (node (node (node (lf 9887652990688889487364) (lf 1144031963700510806) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772698647) (lf 9298086856935755857978) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612375) (lf 8559982885914686996500) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326223) (lf 1153035866970128452) (lf 3326223) (lf 3326223))) (node (node (lf 5972893717) (lf 927853678659469356) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044446) (lf 8486529212276024311894) (lf 139650796044446) (lf 139650796044446)) (node (lf 893027) (lf 1153035863883120662) (lf 893027) (lf 893027)) (lf 3260743)) (node (node (lf 12013838499) (lf 918829989012013102) (lf 12013838499) (lf 12013838499)) (node (lf 14698537163) (lf 15234170928) (lf 14698537163) (lf 14698537163)) (node (lf 974965) (lf 936838887815643172) (lf 974965) (lf 974965)) (lf 3449251)) (node (node (lf 90673421238059478307651596) (lf 9298185932829023305780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728659) (lf 76969572433932) (lf 1728659) (lf 1728659)) (node (lf 68727329366109) (lf 140751984590896) (lf 68727329366109) (lf 68727329366109)) (lf 126454441230380))) (node (node (node (lf 1140973581) (lf 138549069316216) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 9371972912422530613306) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241787937) (lf 936830091722686484) (lf 6241787937) (lf 6241787937)) (node (lf 3277083) (lf 17181687900) (lf 3277083) (lf 3277083))) (node (node (lf 120409073901723) (lf 1026938369496236076) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441184869865881632) (lf 1135026961187209306) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1941675) (lf 1153035864151556122) (lf 1941675) (lf 1941675)) (lf 3490135)) (node (node (lf 125356406513826) (lf 1144009971320356910) (lf 125356406513826) (lf 125356406513826)) (node (lf 114912724082885) (lf 17180876856) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 140748628820006) (lf 2023603) (lf 2023603)) (lf 3441023)) (node (node (lf 1071961176664260750) (lf 102262634922038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 1153024868095590412) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1720444884832141374) (lf 140750239547448) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 963869286907691060)))) (node (node (node (node (lf 106501) (lf 981886983952089146) (lf 106501) (lf 106501)) (node (lf 3959840787) (lf 119854284357686) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 7674566188674247294990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249059068) (lf 855787289467928636) (lf 17249059068) (lf 17249059068))) (node (node (lf 10403111059) (lf 963869282075574316) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 981896877006602316) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 7674566193072293806102) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424565)) (node (node (lf 122606352326811) (lf 139646433361964) (lf 122606352326811) (lf 122606352326811)) (node (lf 15503843527) (lf 1022420478901846028) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623227781164) (lf 87967104696352) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3359079)) (node (node (lf 7046766629) (lf 9297996781644673400884) (lf 7046766629) (lf 7046766629)) (node (lf 122609439694991) (lf 122060287008856) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523817079) (lf 17180327984) (lf 8523817079) (lf 8523817079)) (lf 1026919677798285317))) (node (node (node (lf 2885902347) (lf 963883580558852174) (lf 2885902347) (lf 2885902347)) (node (lf 93091568025198314593222676) (lf 7600977394952135344186) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610245001371) (lf 8560145012202737745934) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 140752388063292) (lf 3293449) (lf 3293449))) (node (node (lf 118208171532435) (lf 138546787041324) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 981897975981359182) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 140747555143702) (lf 62129454243941) (lf 62129454243941)) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 7527109347266800336942) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302231115) (lf 1022420480244023328) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 936836689597956128) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 11745452171) (lf 8043744285419708792884) (lf 11745452171) (lf 11745452171)) (node (lf 12396716465226540220432) (lf 6051252709085342334988) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13872496543863466033208) (lf 1044942872669356080) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 8053981191))) (node (node (node (lf 13691363466) (lf 1135026963469008986) (lf 13691363466) (lf 13691363466)) (node (lf 93696104703966975552176150) (lf 963872582355566650) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 140202699612319) (lf 738671705970737172) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 140752388145222) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 112157702848556) (lf 1269787) (lf 1269787)) (node (lf 4228358177) (lf 1035945569556414550) (lf 4228358177) (lf 4228358177)) (node (lf 909411) (lf 1153049058022850582) (lf 909411) (lf 909411)) (lf 3440973)) (node (node (lf 1351717) (lf 8043744282121173909550) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 15234465840) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 846766893926121508) (lf 974947) (lf 974947)) (lf 3187075)) (node (node (lf 26941189349415) (lf 98964100481076) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569923) (lf 972854491231944716) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050138345532) (lf 140753058463792) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 139648580960300))) (node (node (node (lf 2214731789) (lf 95661135872044) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665754) (lf 9371981919621785370682) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520221159456) (lf 999902481301864468) (lf 193520221159456) (lf 193520221159456)) (lf 3162407)) (node (node (lf 12684894363) (lf 1135024762163740716) (lf 12684894363) (lf 12684894363)) (node (lf 13624729795) (lf 9298194966416557129828) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 7674584212968361459744) (lf 1958059) (lf 1958059)) (lf 3391835)) (node (node (lf 56628540203047) (lf 927840484519755828) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323533) (lf 1044959920737026108) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 999902482509824038) (lf 1728691) (lf 1728691)) (lf 10603560965)) (node (node (lf 62125695688749) (lf 963882476215304246) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 1153029266142167052) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358953183) (lf 140750642249784) (lf 141304358953183) (lf 141304358953183)) (lf 1135006072748081204))))) (node (node (node (node (node (lf 155655) (lf 117658348077110) (lf 155655) (lf 155655)) (node (lf 3288702993) (lf 1026933971449659446) (lf 3288702993) (lf 3288702993)) (node (lf 103367511405016791359471638) (lf 1153049057351761932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310388959) (lf 1044949469739221048) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5436219409) (lf 981880382318559276) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276699) (lf 1144016568390189114) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 8560226080294565445652) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 12684894357) (lf 1135026961187029036) (lf 12684894357) (lf 12684894357)) (node (lf 1459221259950268420) (lf 1144039658134372452) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1941613) (lf 882793492458635296) (lf 1941613) (lf 1941613)) (lf 3342685)) (node (node (lf 11678310562) (lf 98964100005940) (lf 11678310562) (lf 11678310562)) (node (lf 1062963875027648652) (lf 1022435875822960708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121131061) (lf 999913477626265638) (lf 8121131061) (lf 8121131061)) (lf 10603642887))) (node (node (node (lf 188423) (lf 1135009371282964538) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 125352379449398) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 936826793187737614) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 1153029269363392572) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1135006070465789996) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 1035940071998275660) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616103) (lf 7674593214670058078230) (lf 61029942616103) (lf 61029942616103)) (lf 3424567)) (node (node (lf 122606352326799) (lf 8043591159733843034158) (lf 122606352326799) (lf 122606352326799)) (node (lf 1630405) (lf 124804099604494) (lf 1630405) (lf 1630405)) (node (lf 7584211047) (lf 7969840204539308245024) (lf 7584211047) (lf 7584211047)) (lf 3178857)) (node (node (lf 3154485291) (lf 8412634130898297126964) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 639588116121894924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 122058407641136) (lf 8523800663) (lf 8523800663)) (lf 1035930175722176519))) (node (node (node (lf 10403045515) (lf 113260301844558) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319574692) (lf 918836586618650682) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956382669815962) (lf 1044913185855602702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 1153035866567475262) (lf 3260685) (lf 3260685))) (node (node (lf 117658348609682) (lf 981886979388424236) (lf 117658348609682) (lf 117658348609682)) (node (lf 11732696719070832541742) (lf 113257751642190) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 62129454227497) (lf 1153025968278323222) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)) (node (node (lf 270353) (lf 8486340039101441851438) (lf 270353) (lf 270353)) (node (lf 6107521091) (lf 124805307924512) (lf 6107521091) (lf 6107521091)) (node (lf 62129856913457) (lf 122056528855072) (lf 62129856913457) (lf 62129856913457)) (lf 3391859)) (node (node (lf 24741897609229) (lf 9371909858729212428340) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 720652912367501324) (lf 5839151171) (lf 5839151171)) (node (lf 1007707) (lf 114355383959600) (lf 1007707) (lf 1007707)) (lf 10603642924))) (node (node (node (lf 81605370723237347941498886) (lf 1144039660281905252) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825655833) (lf 981886980865081402) (lf 3825655833) (lf 3825655833)) (node (lf 1144036915530088654) (lf 81367618945044) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227927) (lf 1044957173300133968) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 981897974504865836) (lf 14698143899) (lf 14698143899)) (node (lf 4094107681) (lf 1135024762164019286) (lf 4094107681) (lf 4094107681)) (node (lf 811051) (lf 936833390257569818) (lf 811051) (lf 811051)) (lf 3440975)) (node (node (lf 55528894308389) (lf 981880383795314734) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140421) (lf 6644531256) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 7674692301558441803812) (lf 679987) (lf 679987)) (lf 3441021)) (node (node (lf 34637770711055) (lf 918836583665713206) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 882782497342423052) (lf 16443449541) (lf 16443449541)) (node (lf 9445872513900345131196) (lf 140750105313336) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1026916383156109358)))) (node (node (node (node (lf 286739) (lf 10604118070) (lf 286739) (lf 286739)) (node (lf 91882494582086001678942224) (lf 1135020364117164086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 5903633721598635327502) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106302) (lf 14898921528) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1812127763) (lf 95665565057068) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 8412679180088710447180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 1153049057888632852) (lf 1859747) (lf 1859747)) (lf 3457327)) (node (node (lf 103364831690900) (lf 125352379449388) (lf 103364831690900) (lf 103364831690900)) (node (lf 15369609413) (lf 1135033558257041510) (lf 15369609413) (lf 15369609413)) (node (lf 7584194605) (lf 122056528494624) (lf 7584194605) (lf 7584194605)) (lf 3440993)) (node (node (lf 126455515504802) (lf 7600896326860307644468) (lf 126455515504802) (lf 126455515504802)) (node (lf 12322920481182758551622) (lf 972891875365814352) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980549861) (lf 104457765847088) (lf 16980549861) (lf 16980549861)) (lf 138549069316101))) (node (node (node (lf 335879) (lf 981896879556739148) (lf 335879) (lf 335879)) (node (lf 33538930286613) (lf 126451891093558) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398212635) (lf 140747018207246) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 8560226102284798001212) (lf 3514795) (lf 3514795))) (node (node (lf 1243022086067363844) (lf 113254932594732) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 138551150198964) (lf 1135019264605814860) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 936831191234248726) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359035)) (node (node (lf 105014032031887) (lf 918829986595913774) (lf 105014032031887) (lf 105014032031887)) (node (lf 1712325) (lf 1044959918052671508) (lf 1712325) (lf 1712325)) (node (lf 8523735143) (lf 7674701306558673305632) (lf 8523735143) (lf 8523735143)) (lf 3457387)) (node (node (lf 3154468899) (lf 9371864822732938641460) (lf 3154468899) (lf 3154468899)) (node (lf 5436465229) (lf 8559955859918876213260) (lf 5436465229) (lf 5436465229)) (node (lf 7986667575) (lf 104459779162160) (lf 7986667575) (lf 7986667575)) (lf 113257214492679))) (node (node (node (lf 13624369291) (lf 1026938373388664918) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796951) (lf 8486430117691059191866) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369933) (lf 7674521155976508391444) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 1044957172092174398) (lf 3211535) (lf 3211535))) (node (node (lf 5972893719) (lf 102262634922028) (lf 5972893719) (lf 5972893719)) (node (lf 140200551768223) (lf 9372081009808703979598) (lf 140200551768223) (lf 140200551768223)) (node (lf 13282196222757368004648) (lf 7674737329858134196246) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342661)) (node (node (lf 2886000675) (lf 9371783754641110941742) (lf 2886000675) (lf 2886000675)) (node (lf 14698520779) (lf 1022424878559035428) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 1153049058693939232) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375481)) (node (node (lf 59926403915789) (lf 8486529193584326639668) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761491) (lf 738667308461096972) (lf 1761491) (lf 1761491)) (node (lf 2056411) (lf 118753430536240) (lf 2056411) (lf 2056411)) (lf 117658348077100))) (node (node (node (lf 95668115988618) (lf 10604183664) (lf 95668115988618) (lf 95668115988618)) (node (lf 66524279119897) (lf 1026922977138868282) (lf 66524279119897) (lf 66524279119897)) (node (lf 1144036915261587614) (lf 122055723188244) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162395) (lf 1044957173837004888) (lf 3162395) (lf 3162395))) (node (node (lf 14698111115) (lf 1135020364117164076) (lf 14698111115) (lf 14698111115)) (node (lf 1441185969646010400) (lf 9371972930014716657754) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1941731) (lf 1153024869035114522) (lf 1941731) (lf 1941731)) (lf 3408215)) (node (node (lf 88255274414891845003001860) (lf 9298194936729743179822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 127558583386168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007251) (lf 91263223595046) (lf 2007251) (lf 2007251)) (lf 3359103)) (node (node (lf 855780147877691534) (lf 1026922976333217846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154915823812) (lf 140746884055052) (lf 134154915823812) (lf 134154915823812)) (node (lf 2089087) (lf 104459779162168) (lf 2089087) (lf 2089087)) (lf 837768497341087796)))) (node (node (node (node (lf 1335435) (lf 918836589168787514) (lf 1335435) (lf 1335435)) (node (lf 3557187603) (lf 117655797940278) (lf 3557187603) (lf 3557187603)) (node (lf 8191327264458147414166) (lf 720654008926339086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249059068) (lf 17181687864) (lf 17249059068) (lf 17249059068))) (node (node (lf 5570256915) (lf 837768490630152236) (lf 5570256915) (lf 5570256915)) (node (lf 4094124077) (lf 9371909871923351961676) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280644) (lf 720658406972850198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326257)) (node (node (lf 88521357615255) (lf 126451891093548) (lf 88521357615255) (lf 88521357615255)) (node (lf 12027664488512300269574) (lf 1022395190134030348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389501005) (lf 855771894291824672) (lf 8389501005) (lf 8389501005)) (lf 3391845)) (node (node (lf 7046766631) (lf 8486340042399976734772) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945543) (lf 1044959922079203408) (lf 122609573945543) (lf 122609573945543)) (node (lf 16443547829) (lf 6174474288) (lf 16443547829) (lf 16443547829)) (lf 7516553223))) (node (node (node (lf 2885787659) (lf 112160790216780) (lf 2885787659) (lf 2885787659)) (node (lf 93091568025198314593337380) (lf 138546787516470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 7674692289463813898254) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 122058407903292) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 126450682740780) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 936831191234314262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491)) (node (node (lf 122608365592727) (lf 95665028251694) (lf 122608365592727) (lf 122608365592727)) (node (lf 1908945) (lf 124805307564064) (lf 1908945) (lf 1908945)) (node (lf 8523735087) (lf 882793494069411872) (lf 8523735087) (lf 8523735087)) (lf 3375473)) (node (node (lf 3959775243) (lf 927840486801653812) (lf 3959775243) (lf 3959775243)) (node (lf 7583965261) (lf 7674521151578461880332) (lf 7583965261) (lf 7583965261)) (node (lf 66527500640313) (lf 936856480001851440) (lf 66527500640313) (lf 66527500640313)) (lf 125352379449351))) (node (node (node (lf 9887797105876965343236) (lf 1026940572411920474) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638307581975) (lf 8043744288718243676218) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099679) (lf 720657307461222420) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178773) (lf 140750642446404) (lf 3178773) (lf 3178773))) (node (node (lf 3825475609) (lf 963882476215304236) (lf 3825475609) (lf 3825475609)) (node (lf 139650795946142) (lf 1026938370301657174) (lf 139650795946142) (lf 139650795946142)) (node (lf 1007725) (lf 140747555438614) (lf 1007725) (lf 1007725)) (lf 3342663)) (node (node (lf 11476983971) (lf 7896134300734210031662) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 124807186710576) (lf 13893197963) (lf 13893197963)) (node (lf 958563) (lf 122056796930084) (lf 958563) (lf 958563)) (lf 3473785)) (node (node (lf 90673421238057828838834188) (lf 9371972909123995729972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698602707) (lf 846753699786522636) (lf 14698602707) (lf 14698602707)) (node (lf 14020088513050675347548) (lf 14898921520) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 10604118060))) (node (node (node (lf 2214731791) (lf 139648580960376) (lf 2214731791) (lf 2214731791)) (node (lf 1531963) (lf 1035930176393625658) (lf 1531963) (lf 1531963)) (node (lf 5973352481) (lf 1044916484390191124) (lf 5973352481) (lf 5973352481)) (node (lf 3195173) (lf 140753058463836) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 1035945568885194796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 1144034160576168026) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 140747823874074) (lf 1958115) (lf 1958115)) (lf 3277145)) (node (node (lf 125356406513826) (lf 1135002771931463726) (lf 125356406513826) (lf 125356406513826)) (node (lf 114912724082829) (lf 1022424880169648188) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 936839987327336486) (lf 2056371) (lf 2056371)) (lf 3473791)) (node (node (lf 1071961176664227982) (lf 1135009369000722486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154513055892) (lf 855760901188861964) (lf 134154513055892) (lf 134154513055892)) (node (lf 1720444884832075838) (lf 936856480001851448) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 1026919681690992692)))) (node (node (node (node (lf 172037) (lf 1026922980225876026) (lf 172037) (lf 172037)) (node (lf 12550840499) (lf 119854821228598) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 8560009904213916385294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105598) (lf 8560145037491505184828) (lf 2105598) (lf 2105598))) (node (node (lf 12013723795) (lf 981883680853491756) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 8486529206778466173004) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 720658409925640214) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473717)) (node (node (lf 88521357582479) (lf 139646433427500) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503909063) (lf 1022424876948422668) (lf 15503909063) (lf 15503909063)) (node (lf 16980484325) (lf 1044923081459957792) (lf 16980484325) (lf 16980484325)) (lf 3408231)) (node (node (lf 3825606697) (lf 9371783757939645825076) (lf 3825606697) (lf 3825606697)) (node (lf 122609439662223) (lf 17180680284) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147495) (lf 855787287454646320) (lf 8121147495) (lf 8121147495)) (lf 1026919677798285319))) (node (node (node (lf 9597722763) (lf 981897979068366926) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 7896125300132025040954) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126021967331868874) (lf 882783598464761870) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 1153049060572987452) (lf 3326217) (lf 3326217))) (node (node (lf 10604437650) (lf 139646432886828) (lf 10604437650) (lf 10604437650)) (node (lf 34638576148527) (lf 8486529207877977800782) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 8560136009401529499670) (lf 66527500755045) (lf 66527500755045)) (lf 3375425)) (node (node (lf 8191210140627843104918) (lf 7600896323561772761134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6107537483) (lf 1022424878290599968) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 999913477223612448) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 12550758563) (lf 8412679166894570913844) (lf 12550758563) (lf 12550758563)) (node (lf 14027448525) (lf 720652909414711308) (lf 14027448525) (lf 14027448525)) (node (lf 13872496543862660726840) (lf 140750642249776) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 138546787516421))) (node (node (node (lf 1171471) (lf 1144034162723766362) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 963872582892437562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202699579599) (lf 7674584206371291693076) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293461) (lf 1153049061244076102) (lf 3293461) (lf 3293461))) (node (node (lf 1270046982567772170) (lf 112158239719468) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228325425) (lf 9298194958719975735382) (lf 4228325425) (lf 4228325425)) (node (lf 1007727) (lf 84666153828378) (lf 1007727) (lf 1007727)) (lf 3457357)) (node (node (lf 29139809902627) (lf 963865985285799982) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 124807186710584) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 855774093315080228) (lf 974931) (lf 974931)) (lf 3219847)) (node (node (lf 26941189349391) (lf 1135006070466281524) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 76971988353036) (lf 14698569875) (lf 14698569875)) (node (lf 114852565098911132447113276) (lf 855787287454646328) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 95668115259438))) (node (node (node (lf 3288473613) (lf 837765192095219756) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550600218) (lf 102262635364410) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193519952724000) (lf 8560136008302017871892) (lf 193519952724000) (lf 193519952724000)) (lf 3227943)) (node (node (lf 10403094669) (lf 1144031961552699436) (lf 10403094669) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 125352379547748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 8560027928508030550048) (lf 1859787) (lf 1859787)) (lf 3440987)) (node (node (lf 88858040197222780681601030) (lf 963869282075590708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697860) (lf 972881979761164350) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224480056518695862450) (lf 7674701309857208188966) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10603560967)) (node (node (lf 3288719401) (lf 1026932871938015286) (lf 3288719401) (lf 3288719401)) (node (lf 48934106488855) (lf 1153035863212032012) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953151) (lf 972886377069330488) (lf 141304358953151) (lf 141304358953151)) (lf 1144013272002838580))))) (node (node (node (node (node (lf 548871) (lf 119857371365430) (lf 548871) (lf 548871)) (node (lf 7583703085) (lf 1035941170838618166) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713690646) (lf 7674512145478718750734) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140204310257855) (lf 140751447654456) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 1026916379263352876) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 7896134317226884448332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 1153035863748902932) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 12684894349) (lf 1144034160575987756) (lf 12684894349) (lf 12684894349)) (node (lf 13758931139) (lf 126451891175526) (lf 13758931139) (lf 13758931139)) (node (lf 7584194661) (lf 936836688792387616) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 126455515504802) (lf 1135006070465806388) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695823) (lf 124807723843652) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 1153035864956862502) (lf 8389566565) (lf 8389566565)) (lf 102265185058823))) (node (node (node (lf 319495) (lf 1144016570537721914) (lf 319495) (lf 319495)) (node (lf 837768498751226002) (lf 1135032458745249846) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1549304248486510616) (lf 972855590743572494) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3416479) (lf 1153030368875036732) (lf 3416479) (lf 3416479))) (node (node (lf 1243006692703223812) (lf 1144013269854748716) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685107381) (lf 1035940072535146572) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 1153012774138593302) (lf 57731273252903) (lf 57731273252903)) (lf 3473719)) (node (node (lf 122608365609119) (lf 810743597954924590) (lf 122608365609119) (lf 122608365609119)) (node (lf 1712327) (lf 140752723230734) (lf 1712327) (lf 1712327)) (node (lf 8523751535) (lf 846764697050382368) (lf 8523751535) (lf 8523751535)) (lf 3260777)) (node (node (lf 3020251171) (lf 918833287546896436) (lf 3020251171) (lf 3020251171)) (node (lf 8781650092566125265038) (lf 7674485122781442850828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 1044938474622779440) (lf 8523800631) (lf 8523800631)) (lf 102262098051077))) (node (node (node (lf 11476787339) (lf 1135020366399242318) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574676) (lf 9298077849736501100602) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241869901) (lf 140752387686414) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 1153040264614051902) (lf 3293453) (lf 3293453))) (node (node (lf 1677910037) (lf 1026922976333217836) (lf 1677910037) (lf 1677910037)) (node (lf 105015911243935) (lf 1135020364117442638) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500738601) (lf 7674728322658879438870) (lf 66527500738601) (lf 66527500738601)) (lf 3547567)) (node (node (lf 1319070) (lf 837765195719196718) (lf 1319070) (lf 1319070)) (node (lf 6107521035) (lf 1044959918857977888) (lf 6107521035) (lf 6107521035)) (node (lf 62129454063665) (lf 1044923081460252704) (lf 62129454063665) (lf 62129454063665)) (lf 3424627)) (node (node (lf 33538393350181) (lf 8412697181293080428596) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151123) (lf 8560009903114404757516) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 122059749982256) (lf 1007675) (lf 1007675)) (lf 102265185058860))) (node (node (node (lf 96217938911371) (lf 126454441312358) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639543) (lf 981886981401952314) (lf 8120639543) (lf 8120639543)) (node (lf 1004422578034032798) (lf 882786895388868628) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 140752388227152) (lf 3277079) (lf 3277079))) (node (node (lf 12550627475) (lf 1026933971449659436) (lf 12550627475) (lf 12550627475)) (node (lf 4094042145) (lf 8486529214475047567450) (lf 4094042145) (lf 4094042145)) (node (lf 614443) (lf 1044919782925074458) (lf 614443) (lf 614443)) (lf 3457359)) (node (node (lf 55528894341157) (lf 981880384332185646) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 15234465848) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 8560226089090658467876) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473789)) (node (node (lf 91277957943850287122169894) (lf 927843783054671926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 936825693676175372) (lf 14564237461) (lf 14564237461)) (node (lf 1153060609606975676) (lf 882809985133166648) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 95668115734574)))) (node (node (node (node (lf 548883) (lf 10604183606) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 1026938369496236086) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 7231799294908138962958) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 127550328897592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422740499) (lf 1135002771930857516) (lf 3422740499) (lf 3422740499)) (node (lf 9224227823600260169882) (lf 963882477960216652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 7674539171474529533974) (lf 1876069) (lf 1876069)) (lf 3522863)) (node (node (lf 103364831690892) (lf 1135032458745249836) (lf 103364831690892) (lf 103364831690892)) (node (lf 1630279) (lf 138546787582064) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 1044923081459892256) (lf 8389501029) (lf 8389501029)) (lf 3490145)) (node (node (lf 2751782949) (lf 7896044232040197341236) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758551566) (lf 1022435876628267088) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2072821) (lf 107756703383600) (lf 2072821) (lf 2072821)) (lf 98959536521221))) (node (node (node (lf 9740061028098951397380) (lf 1026932875830526028) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 31339638464533) (lf 1135033558256894006) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374922) (lf 936826793187803150) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3547567) (lf 1153035866433257532) (lf 3547567) (lf 3547567))) (node (node (lf 12147925139) (lf 117653515976748) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 1144026463994773580) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 82469546491926) (lf 128108608413863) (lf 128108608413863)) (lf 3391803)) (node (node (lf 122606218076303) (lf 927837185984872494) (lf 122606218076303) (lf 122606218076303)) (node (lf 1777861) (lf 1130531059751780372) (lf 1777861) (lf 1777861)) (node (lf 7449927759) (lf 855771896305139744) (lf 7449927759) (lf 7449927759)) (lf 3506539)) (node (node (lf 3959808043) (lf 7896134304032744914996) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 5903633720499123699724) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 122058541875248) (lf 17114783975) (lf 17114783975)) (lf 117655261069317))) (node (node (node (lf 7453250302387237781643) (lf 117658348290134) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 927843785336537146) (lf 34638441930791) (lf 34638441930791)) (node (lf 1567320846287716428) (lf 8559964871516177481748) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3244303) (lf 140752388079678) (lf 3244303) (lf 3244303))) (node (node (lf 2214797333) (lf 1135009369000722476) (lf 2214797333) (lf 2214797333)) (node (lf 105015844126878) (lf 8412697199984778100822) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638249700) (lf 936831192039817238) (lf 15638249700) (lf 15638249700)) (lf 3162439)) (node (node (lf 11208532131) (lf 7600977388355065577518) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 1022424878693253158) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488242360368) (lf 90163711967268) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3408249)) (node (node (lf 90671650296583557193433100) (lf 1026919678603984948) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1794259) (lf 7231862344203410636812) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 122060286918704) (lf 2056379) (lf 2056379)) (lf 119857371365420))) (node (node (node (lf 113260302033034) (lf 138549069316208) (lf 113260302033034) (lf 113260302033034)) (node (lf 8120639529) (lf 1026922977675739194) (lf 8120639529) (lf 8120639529)) (node (lf 6241853521) (lf 1044916484390125588) (lf 6241853521) (lf 6241853521)) (node (lf 3195163) (lf 140752388292696) (lf 3195163) (lf 3195163))) (node (node (lf 14698373275) (lf 1144027563506122796) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969645944864) (lf 1035947768579670106) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2056429) (lf 8560145018799807512602) (lf 2056429) (lf 2056429)) (lf 3424599)) (node (node (lf 12080947362) (lf 95665565597742) (lf 12080947362) (lf 12080947362)) (node (lf 100344827885064449117683724) (lf 138004279394360) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007219) (lf 91265639514150) (lf 2007219) (lf 2007219)) (lf 3383707)) (node (node (lf 1071961176664260774) (lf 1035930175722176566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118761350267028) (lf 7674692288364302270476) (lf 118761350267028) (lf 118761350267028)) (node (lf 1720444884832141422) (lf 122058541875256) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 918833290633904180)))) (node (node (node (node (lf 1335443) (lf 927843788423544890) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1135024762163740726) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 720654009463209998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249059068) (lf 140753058463800) (lf 17249059068) (lf 17249059068))) (node (node (lf 10134659219) (lf 918833285130780716) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 8486484170782192386124) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280612) (lf 720658407509721110) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375413)) (node (node (lf 88521357615247) (lf 8053981228) (lf 88521357615247) (lf 88521357615247)) (node (lf 12027736546106338197510) (lf 1022405085738827788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389500973) (lf 882793492458700832) (lf 8389500973) (lf 8389500973)) (lf 3424613)) (node (node (lf 3288670245) (lf 837768494254080052) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945487) (lf 140751447810128) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007221) (lf 14898626608) (lf 2007221) (lf 2007221)) (lf 8053424135))) (node (node (node (lf 5033271307) (lf 1135019266887614540) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337364) (lf 139646433361974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 999902480899211278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227913) (lf 1044938474623041596) (lf 3227913) (lf 3227913))) (node (node (lf 10256632912558071889926) (lf 7516635180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228309039) (lf 963883577471844430) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 82469546557462) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 122608365592719) (lf 95665565122606) (lf 122608365592719) (lf 122608365592719)) (node (lf 1908953) (lf 87967574458400) (lf 1908953) (lf 1908953)) (node (lf 7449731119) (lf 8560172043696106668064) (lf 7449731119) (lf 7449731119)) (lf 3408241)) (node (node (lf 11745452195) (lf 927840487338524724) (lf 11745452195) (lf 11745452195)) (node (lf 62127843418129) (lf 675616916093714444) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164312) (lf 107758314094640) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1135032458745249799))) (node (node (node (lf 9887797121270329483268) (lf 119857371545690) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407855654) (lf 8412679170193105797178) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140202699612367) (lf 7674566191972782178324) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 1153049061109858372) (lf 3195157) (lf 3195157))) (node (node (lf 5972959257) (lf 981896874993221676) (lf 5972959257) (lf 5972959257)) (node (lf 4228358201) (lf 1026938370838528086) (lf 4228358201) (lf 4228358201)) (node (lf 893003) (lf 1044957169407819798) (lf 893003) (lf 893003)) (lf 3375437)) (node (node (lf 12013854883) (lf 927837188266770478) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 114355853721648) (lf 14698504387) (lf 14698504387)) (node (lf 958547) (lf 1044925280483147812) (lf 958547) (lf 958547)) (lf 3506553)) (node (node (lf 90673421238059478307602444) (lf 1035926877858742324) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134467) (lf 882782497342357516) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347516) (lf 17180622896) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 10604183596))) (node (node (node (lf 3288473615) (lf 1144052854421438588) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399003) (lf 1035930176930496570) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520221225040) (lf 140747420925972) (lf 193520221225040) (lf 193520221225040)) (node (lf 3227941) (lf 140753059430504) (lf 3227941) (lf 3227941))) (node (node (lf 10805797013) (lf 117655261069356) (lf 10805797013) (lf 10805797013)) (node (lf 5570601027) (lf 1035953266137808996) (lf 5570601027) (lf 5570601027)) (node (lf 2056431) (lf 1153049058291286042) (lf 2056431) (lf 2056431)) (lf 3342681)) (node (node (lf 15302295717) (lf 837768490630168628) (lf 15302295717) (lf 15302295717)) (node (lf 112713566560397) (lf 1022431477239513148) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1044926379994841126) (lf 1859795) (lf 1859795)) (lf 3506559)) (node (node (lf 8781505959233624260750) (lf 1144016568389681206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154915709076) (lf 8560145011103226118156) (lf 134154915709076) (lf 134154915709076)) (node (lf 14093884496544902529086) (lf 107758314094648) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 98966650617908)))) (node (node (node (node (lf 303109) (lf 1035930179480633402) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 1135026961187029046) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1153011674090078222) (lf 1777753) (lf 1777753)) (node (lf 2105596) (lf 1153025970828460092) (lf 2105596) (lf 2105596))) (node (node (lf 14161207443) (lf 1026919677798285356) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 1026932872743518284) (lf 4094074925) (lf 4094074925)) (node (lf 9003056068993060733092) (lf 8560009908611962896406) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869)) (node (node (lf 105014166282391) (lf 1144052852273938476) (lf 105014166282391) (lf 105014166282391)) (node (lf 118211393151171) (lf 1022431474018287628) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676941) (lf 140748226232352) (lf 15906676941) (lf 15906676941)) (lf 3424615)) (node (node (lf 7046832169) (lf 7600977391653600460852) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 17181687907) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 882808885621522480) (lf 8121147479) (lf 8121147479)) (lf 98964099989511))) (node (node (node (lf 10403029131) (lf 1026933975342153806) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 8412634134196832010298) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331868826) (lf 1153029266276384782) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 7969930293024530235454) (lf 3178765) (lf 3178765))) (node (node (lf 117658348609682) (lf 918836583665713196) (lf 117658348609682) (lf 117658348609682)) (node (lf 69823216705591) (lf 1026933972792016974) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642343) (lf 1153024868766679062) (lf 66528037642343) (lf 66528037642343)) (lf 3408193)) (node (node (lf 8191210140627843104910) (lf 7896044228741662457902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302214723) (lf 1022425977802244128) (lf 5302214723) (lf 5302214723)) (node (lf 17114718415) (lf 8560226086891635212320) (lf 17114718415) (lf 17114718415)) (lf 3506545)) (node (node (lf 12550758539) (lf 963869283820683316) (lf 12550758539) (lf 12550758539)) (node (lf 14027440332) (lf 720652909951582220) (lf 14027440332) (lf 14027440332)) (node (lf 13872496542763149099064) (lf 1044943972181000240) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 138546787516423))) (node (node (node (lf 43433863553039) (lf 1035953269224816740) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 9298122885732774887482) (lf 3825655861) (lf 3825655861)) (node (lf 122609976598687) (lf 8560027921910960783380) (lf 122609976598687) (lf 122609976598687)) (node (lf 3326229) (lf 999917878491414608) (lf 3326229) (lf 3326229))) (node (node (lf 1270064574753816586) (lf 1135019264605519916) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228325409) (lf 117655798153302) (lf 4228325409) (lf 4228325409)) (node (lf 909387) (lf 882790193923751962) (lf 909387) (lf 909387)) (lf 3490125)) (node (node (lf 29140078338083) (lf 963865985822670894) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921869) (lf 124807723647032) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 936838887815708708) (lf 974899) (lf 974899)) (lf 3375485)) (node (node (lf 26941189316623) (lf 1144013269855240244) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 122055186317324) (lf 14564352197) (lf 14564352197)) (node (lf 141304224719037) (lf 936852081955274808) (lf 141304224719037) (lf 141304224719037)) (lf 837765198806204462))) (node (node (node (lf 5435957261) (lf 918829986595848236) (lf 5435957261) (lf 5435957261)) (node (lf 94905178115550791936065562) (lf 1135009369001164858) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 1153024868632461332) (lf 827491) (lf 827491)) (lf 3309863)) (node (node (lf 12684845205) (lf 1026940568519524396) (lf 12684845205) (lf 12684845205)) (node (lf 1613893) (lf 1135032458745348196) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 87964688711712) (lf 1859755) (lf 1859755)) (lf 3473755)) (node (node (lf 88859811084653856798556166) (lf 981883680853508148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936861435992506508) (lf 1044959920871243838) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 999903582021468198) (lf 2007157) (lf 2007157)) (lf 98966650126341)) (node (node (lf 3288719377) (lf 112157702848566) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 122055186677772) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358887647) (lf 140750776483896) (lf 141304358887647) (lf 141304358887647)) (lf 102265185058870))))))
set_option maxRecDepth 524288 in
private def p25370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ba78ec48b091a006278ac5210a3e278478a89d09e370f5422a84449e3313dc2f74f178b4a17ba36ec73d0db93c562c385d69e271d843b187369e233a0c39a4f0f8ede1cd2786c2a30bad3c2e3b886270df61db4318875f089617542ab842e9e13170c2f84f07840e1532782c4870b1a147424e4f0380d606e416381f29e0306e40f94eef9dde1db277dc2a311451a3e14e88a28c5f18bc3474ef38a8626da775c2b913093a4617182568e4b1d4c38f468d835e079a314c1a503f6079a0e3c1791dd6053c0e38929030615044f189db13b2168c24085230bde1dcc314871f095612ec4e885930e4918ae74884e8895b0c4c25641c783b2071c4f18539031517de390873d0de113de2d38984838f276c0e389cb0b8a148c0bc89850586169c2fb87750c561a3477981a51145071e775815702f2071c4ec853d0a7614e449489db13c6261427b8523136e278c2d385c30bee1dd4315868d0dce1db4318873507623bec7794eff842e09e277dc4d909ce15340ee838e838f071c2d589848e4b13d42758efa838f3bac0a784f509d6071c4e88eff0662164c25041c78e4a27844ed85090902148c0bc84bb0b0e12ac38d86310e261cd43af84970a12170429185d70a96071c4514eff9dd6053c27a84eb0b261272392c4811dd6055c0a7852302f23bfc25584b90e4a274425d89da8e4b13d4275872489ef13ec27b8f009dff1c7c31487731dfd3c0615782c10ff22664079828e9dff148c27c84f709ea13ac1e7858f0afa10f42f185fb1dfb278c2f7c5c30bdd3bee24e833109413be61d585489def163c2f147258b1a127236bc42f06e21be43b786d68d9f1b3c3924ef5835e3bce10081e69de31be4777c76f0ebd3bb639e868c9dd7061429e81889dd31ccc31c437780860ddc02d424b829e05ca121c2430ade092a773c3d5087d3b9610e82869dc73b8c67f81a11a1d3b8e0ce819f1a393b860a781708733165c12342fb85f60c94193837c85f70e6417d4edf8a760d242814edd859e15041694edb9a9a3b662a38d409daf12242e585af0af919d63ae86749dab053c0c446cf8eb61b3a769c5c90a3a16342f24ed19d921774767c75f0c621ab43a1827909ca159a764c4d309b2159c13c872f8e8e1d4c35846df8dbe13a4316872e9d8f150c1d44eb58ede1ab2755c76f0e113a2e313877095830eb419d837086470c8c222431f863e0062489c47f0b16144c75546af8b9217aa26ec9131d6a2c2426e86310e12219c74586af15de03942e48ec908aa116456d8ac1079e110c1a68aa5075a11dc2108b069d8b121c24d46af8d5e244a585c289051615bc27985ea8d5f2c2c75a8b091d161abc762861d1c713b165858eb516123a2c35785c90c3a0a7c2f3859113ad3ade332874b0c9d1abe2e1829105520aac53a89d703520ad410882790d5e1ad4313862d0ee21c042f985f50aba3b1a745ceb5161217244338b0b0b863a2c5778447154a14842c785eb05220aa41558a7513ae06a415a821104f21abc31387711d6d3a2e2e485c301ca3b2476287710c4e1abc1ee85c909e2163c2f5829105520aac53a89d703523a2c7564ec9879e10fa75ac4dd0c621d7c4338b0b0b863ad437d86270ee23a04224844d15de2a942e680e51d8a0d342204eb58a2e2c2c26e86310ebe219c2e182a30bae176c2ab8449089a3b245778aa51cfb0f3c57bc5cd069a110a26ec6ad0df21db457b8b0b10ce2c242e184dd158214cc2fa82b51cfa29d226eceb509b93b2606d80e515de112421844dd9d9213745778e9b8b9a03941a9844089bb170c2f784df089210bc74d84dd14e93b262e18ec515de11247668ac108be2b6c2d283c31d913b362e18533068217bc2ae842e9d8b170c22a845915b62b042d28ece95ef1ab458585c315ee0a4415482ab14ea275c0d482b51d592bde58585c90eda1ca44338ec515de039457b8ed10bd52bde7668aa50a3217242e184f109e614742208e7b15ee116453a847f158206a4299833b09d13b462e485c30ada110c58383530b362b04767c5330bdd3b362e48521069a17ac2b684429d8b17244338b0b1d8a2a94765c5211cfd3b262f78ec789be10ba762c76d0df2170c223833d085e10cc2ae83c315b617cc2f785331d362b0453a845f04ee38d2761c77905de1b1631786c49d83176c26c82789d7f17341ea845106a610f275ec5cd07aa11441a984449d77121c18684a09d73162428b82a50bad3ade2f98eb58b4e28aa757c5c31d5e18c43af8e9f0d5e189c3b885f30bea154c26885d69d3f09ec2ac8e9e9d671dc4758c7630d5d3abe2e186ad0eda09ec2af85f29d5b084413c4eab82ce1262754c5911d4717247514ea78b923a962c78ea38c3a179a750c41f028211f274fc27d09b2175a74ec5c30df21bec31886270ebe1dc42ea84d10bdd3a6e2e18e7c9d3317242c785210c3a178a74bc5c30be61dc431386fb067a146474a8561085d3a562e18535034a17c4749c4e90ee23a463b1872a9d1f085c13f4e8d8446062226ec56509c21374746829704f13a3615f8a2a9d170ac45154e898842167c743c58504d616ea742c6bd1d071dbc3b64e818a2e0a8c2ed4e7f8b1e17aa73eca2b0b4e17cc2f782af0586148c299886712d62b040dc806b03e539ee221857b05190f761e7844287b7110c191c3db07ba006217dc2fb064539e619d83130719) (q (ReplayFast.packedGroup 6 0x81c6d144ad8892111c4f08521135110ee27985f5087627844e5844909e610ec4e58631136e0d042fa89e10b8204cc30185050dc212b421946e189e617d44f085c10876272c28284ef01b60a2c14885db0ebe1dbc37c842f0786270423087f88c6304cc313c4630ff112b637c876f095917d614189e30266173c1548f5f0c060a2c07187f88bd71d8c38544ad8ebe3d3a21dc28313c604cc22d87f886af173c16485410a0610ec1ac83571de60a3a24dc75f08371dbc3704351890212b2141c2830df6189c3b885c31dd63d6a141cf8713c2170c099835113520a0c78c84df0a6626dc226841b139610bc1e189c108be1fe220dc2831e3214cc4db813307bb11643fc428386a226a420d828309e23e1c4f085cf1e160f744e543638b4614b42f74351850614147c389e10b86228c4ed82a30a4e3c547778f6285073e1c4f08363125206e42e7841b05060d4424384890af227444ec828f0b0e143c1578f4486a3170c2fa829108360a0c2f589cb0b9e0d8c49481b9093610bc2ae85571f0e27842ec875f0c621db47668f190be626dc29182af0a060a3c1a883551de7088c79145eb9f0e27841b189290372170c2e785eb1e321db4318875f1f19362627e8577088517ae29185330a060d4c4db42838bd6272c7c389e10b9e0f3c14184429aff0c4c25445eb9f0e11244f0441b81b63e1c4f08d7f083617ac78f45f58bea036c7c389e106c624a40dc85c30b9e039c07780eb13963c7424d844908651cae2b7822307da0c1e18380188beb3e1c4f08363125206e42f685c30266173c145828d055e0b1c2bc8223044a26143878f8b13963c2c4d4834b0a06150c235449b86720d04779850286c7170c29a82bb1f2a126c14885350b861a0c39587610552278445181a50a2e07e479e81d30bae01442aa858709d2274419c836313523c5418683828937126c20d85350b86173c2fa89e11b12189c3958f909b130aec29a85c31f2517d66c4849b01b60aec29a85c30bd617d26c4c2bb0a6a170c6c485051f1e278422589a90a3e228c4e885870bea1db4318875f1e193e3e6c482bb0a6a170c7c7872b1f2b189c7c9c7710be936262e78d891cfe27826c4cd7f0937126c7c989e08937126c7c58d889edf0d241be4f398df61cac79c449b9f16272c15d85350b8617d43b686310e6a1d7c7c989e11e1626a445185c31ede145c79985d5136e15fc2c38349093627427c9c2bb0a6a170c2fa87710c4e1cac7c589cb0b9e3e4673f8f8f8a0a148428e89a91146274419e81a508fe13a27c6c5db0a2a26a41a683dc9f17173c1ed828d1cf6088c7c4c2251e593e1e2f68ea58552173c7524ecb85523b2a24dc51f061a126c1be84b9075615244ed4ecb8b9e3b2a336c75b0cd93ba6774802e87b7173c28081bd037e0f6a7acc5cf0892111c4f08f5913513e1639587630dc51aae38386aa9f070f0c2014f818b9e0b243084f7f8c621a027bec573050d3dee29385ee9ef31cb42744f778b62182a795c5cf0af6088c1128f2b08893dd62e7843f0af60a3a7b9c6270ec13dc61d7854c9e17171419e85151e153dbe2e78487091213fc2bc89d113b20a3428985a30a5a0a4415485ef13c21db42c386310ebe175a79ec51705463cf47b14f6d8372140a7b5c06b07493da62b7857b07e13d9e2e781b90592150414385730c253d963b786f89e3f1714219843109be3c7a7b1ceeb0be93d862e185f49ebf0aa42e78f5d8b1e179a099c1330ff13d6e38789849eb30aa47654f518a6617d274bc44713512c2e2e78b0a9d2b1d843b186be9b1311244e5470f8b4e17ca2f5c5c10eda1dc431886270ebe1bec2f5462d8c5a1c3a6bfc449083517ae219843109ae155c2ea4283889211344e5834d1351071e04d80c4826704cc28085eb038e0a0c30c80e31afd0a0e154850109e2173c1418286988f149c5cfc5a70bdd071e2f5813309f2173c30881c68bd704cc19c82af05960b1c4f189851252169c2f589e10c322e7c45185171d2917ae28085cf055217ac071828c8bd713c42e782838ade17aa099c28301c604cc7ac8d7f13c63d444e585cf188e0abc16389851252169c70a8ba10a06362471d82e31bb136262e285f30eda18c43af850505223c544d484471d2e228a623cd7f038f071c4f141339afe278c7ac8133038f261415c8e4e8267071c1638985125238546c4825319b204cc62381df1bb13d6630e8d7f8b9e0b2c14785731ea626140e385410a7224a46bf89d89eaf163c1f842839ea2272c7ab89e309e6173c1418e7f13c2112430c8e72850706e449488a3050607e415d8dae9eaf06e449481bd09f60b2c7a985af130a27640c68d7f82f60adc6bf4f558a2e3cf42f743d187a20f4c00c4f538b9e0b2c3094f518b9e03cc2204f4f9df6176a7a6c05d07493d2e2e780f31e35106e07789ca882b106c2b884149e9314d42e185a7058617c27a3c35506a200627a2c5c30baa3d0e7778f418b86168c29685f09e7f122429d83210b6612da79eceef0bb53cee164860c9d273a4c2f74f39885e15842744f378c621ca427447018c5a1c0279ac51508963cce2e18f270baa3cc63af86310df21db47664f27868214cc2e185530aae17bc793842e9e5f1d8c37d4f2d86b23cae1ab80189e531874769434b869e0d2c00c4f279d161bea792c76d1e313c8e11280189e43081c2a54f1f8aba) (ReplayFast.packedGroup 6 0x159e3a485668c771d0c2b3451b8e62146a017c63d005d18d631d802e8c6718d401746238c6600ba008c6230021189631280108df71dc43b186fb086d3d462e18f5084f3171c13c42818b8e0a0213dc5c704f509fe2e3827e8bab17042ea45dd8b8217722edc5c10bb510ce2e28432886f171421b442f8b8a10ba218c5c5086110d62e28434892f11fc24b449988fe12627c0c5411f013dde2e58f769ebb17247ae4f038a863c0a7c9c5331e2d3c6e2e68f1a9dcf17347734ee58b9e3b92307c5cb0c1d18362e5860c8c23172c308460b8b96182a309c5cb0c2511062e68440887f173421f428f8b9e0a3a222c5cd088910f62e6843c8887173422146278b9a189a2f3c5c90bcd0bf624582fc896f122425b449d890e127224fc487093d12d624484b48967122425942878b9e0a1a144c5cf05110a2e2e7828a851b173c1464eb98b823ae2250c487094117a62e485e88bcb17242f245e38b92178a6c4c5cd1b113e4621085b68c43188400840498092140a7c7cf8f0402081c4474f8f92e207e448c43d787ae0f6400c4f8d89fe13f40278f1c9f0b34ac6f282e91b513dfe089810d007e016a7bec04900dd3d8e289816703a13d6e19d83ad071d352e70a82e91a953d3e1e683f29e8b0d241d24761890214c42d58f448bd717ac3b04f4582f612aa356cf7f0d593d0e2c3850f0baf17042eb4f3d8d3a1a1e39e86869e7719b406e4f3985723c8a799c1af0c6117662e085d89d5b06bc75646e78e7a1b9a792c76b0d8a0baa791c5c11e86175a78ac21104693c3e2fa8efa9e1b08d438cc7190e7a1a7277ec1a9052a18c2342c7170ea61a12766c1f91d993bee107825f04ad1cbe39785668d171dbc3454e85805e3a1402b4ef79d6a1af2766c1a503cd1be637c876f0e1211da38fc71f0ea61b92755c73d0e313a4e29684a88c6f1d2c31b802e8dd31ba40174e8f8e2e1d4c3b246618eb619823a2c7630e8a159a745c4491e6518e631c802e8caf1d7432b4e858c8218d273fc2590ee61a963a986a48edb162c3a3c7530e8e159a34cc7630d31192e3ad864a8bef16a420085f7095119063ae86408c7318e405387330cb51ba631b874b0dd119de327874b0ced1cb674282ea87ef172473f43ef87de15b41fb4729844a088c1a547218b96150479d46ef8b9616bc29c860c8dc3171c15f870e89df11ec75586f88877173477b431b8b923bda099c43b063626640998f5f13c104ce76689cb089213bc1488ecd1396171418d89990506278c09985050bb61d7c3b786f91d1e1fe2277cefb0636266414189e309d613bc279843b09d20b2449489db040236a2274cf7d0c190f763a986ee863714141ee89e10a42276c4d488a30636272c27484df067626dc370845713c60ed4792876f0e6a3c1a274c3dd13c2276c28e89d10a4226a439089b7075e14a4282847f114606a42e384e90e521dbc39a85490976276425c872d0e7a1dd427684eb1d260c3c25985990b5e3bf2390c31b13960f744f088a3035214744e8847f13b6171c28286e108ae1db2370c31b1e19189e1e7843c86370f744f088a3035214844d489db0b8e141419e86e10636270431389b708ba278c29384471e323a2c79c4627863627041ee89e10a4226a419e88a3035214744e8847f13b6171c28284ed09d614a41d78e9309d20c3c394876f0e6a152425c84bb13b216cc259431b87ba278429089a9067a228c0d4851d13a211fc4ed85c70a0a1c844f1831b0c4e26dc29483af1dff13a42a48f0f0e51189e28285c707ba27844ed851d13a211fc45181a90a4226a419e872113c6189c370431b87ba278429089a9067a228c0d4851d13a211fc4ed85c70a0a13b427584b9097627642d784b3061e3a4c18d89b69d2714a41d784e91f0a0e32370c3dd13c214844d4833d114606a428e89d108fe276c2e3843b0a0a13bc27586e113823ddc3b6c9e30a4e13a4396873d0eea3c62370c3dd13c214844d4833d114606a428e89d108fe276c2e3843b0a0a13bc275872113c6182c37085af0d66276439e85251ef11c8629385a51d251b8645181a90b8e10ec27784eb0c220abc4c28217052a09e235bc6c70d6d0f761ee88a28d1f0ccc20a45f58d4e13de39e872087bb0f743b7875f053a171c28285f51e2a11344d443dd8ff20a7435684f713961b844f1876d0d1e11541ee8f1713811a3e27b868f13953bae2e382bf1dfd1b860d487f908b61b844c245f183f207a227bc7f90df21ab40d4829d0b8e10ec27784eb0be2278c7478611055e13da747c46108c627044db8449068212b22f8cf2303520a7435685c709ef09e410b89848877276c21d89e3050626642e1850509ee1db43b7875f1e7a13dc3b6876f0ebe17c44e8847f0eea1cf4396843b13c6149c76689cb050626642e18505067a3a3c27445f19d9a272c21d89e30506266428f851d1352278422585f489ef10ec4f18eeb0a4e170c27b85f09e7b26a42908f1511460a744f04f23857e261278fc5c30be2157c13c43dd8a660f744db4ecd879e13bc278844301ca1fe221dc43b13963b343fc4f0d93960f3c27884ef08793bce75a875e9d9b116c3474e8f8352228a370c2170b8e13c427784eb1d1e09e406d82af088a15c4309468f89e213bc07284408c63171c1588efe8beb171c282868f0bb512b61e1842e887712b430f843b133217844ed88a3052a))) (q (q (ReplayFast.packedGroup 6 0x3b4485b50bd9d6a42ee35e82eca173399c2a38e76a16f0ec444045918a12162415085d687cb1644357437b86ea0dec28143df87be0f942be50b58cb2193a859c0a10af942c604380a6a15f102c06050ad8112029a855c6630cae029a32ec6790cb9429601890a4a153190432650a7815241e683c80b880cb00c403250a580c642943264671811a037c05c86650ce142963208054a14700cc02980df0cda18fa037c03d00dd3c7e7418eb51e3d428635f86bd1d623a0c78f509f8b8e427438b86b30eea3c7a84ec55b0ac642067848eb304f10c7e1eb9081082602ec18f509b841e097c11a499b93360a5445248cf853e0a4c4675099807a016a84bc2d100d60b4a84ac7050b71421e3798756a10b421484350938b3e108420050918c761d323a4c2170e91423e2af8278a11b023405b508b80ee01d468350898072018a60ac08300f23052843c2971199421615182951505420e6858dcd08ea3712840c3d7082d41fe382877282d3052c0b4507d85460a5c15088949c8f391c70582dd1ba541ee05490798cae198a83bc69b046d41d61d68a8ea0e706e4772507183363ba2837c2c903721c842b9828ea0db16042ec506b85120a2c2b984fb0c1941a6322865a84f70844149827aa0cf06e414750639dd2418a832c59b0be5408e1649022a0c71bd421350618a2a176a26fc55d09be10ba82fc20f04b1417652783ad1485416e27d828e8e870a5c3a150598b2e15f2813c53b0b660c84259502582ce162c24b45e5a04a409c2f250578b3a1d1a82ac167046940f628a903ca0a7143c28b890aa0a31504164861285ab0a9c10e82d5206d3b961538ee4a09f269c1d689b4a06f0a9c81b504d81660e62825c2670b7541262ea8eef0be5411e271842ea073162428b9038a08b00f400c50438a2e1752820c5a70b422c4281fc5ad0b422b7a81ec51711b540ee2d5817b0ec217d62fa8256a0730a942ee5037843a0a223adc5370eb540d62cb80b307e540ce25c84b4a0631c142dd40c5818a071c04e8288a05f18dc327502d8b023e6a815c21704f540a61a48466a04f13ac27984e8a04b15a42b7860d09f60a1a811c541037213a2810c59701660fc280fc1f905d540761e68412a0370f341f85019843a091a80bc0ef1f1540560778af6a0270a540d4827ca0231c14358500f865e0fd2806c3ad06d9402e10e857c85ab0a340dc82d4a013174430f46e983420eee37483baa00f09ac11b50058b36160474e50038ee23dcc2ea50018a1e161c2ea4fff837a06fc1e84ffd869a189a7fdc62709e210ea7fcc5af0a72182a7fbc5170546175a74ece9d085e135c26f85d51dde17ba7faceb30be53fce21084789fe3175426885ee9fdf3a0c21784df0bdd3fb625c830f09653fae20f85b69fd30f3c1f64fe79dde175a7f2c53d09653ece7d983371afd3f8e2268f9b075a3b2676487689d0b11347424fe18bae3f7e779827a9fbb04141f74fdb8a7216bc194833709653f6617f8fd7879a0fb27eac6c706093f4e797842e9fa30c04366802e9f9f160c24a4fcd8e7a16dc7e5c7110e993f260dc81f69f5b14747d64fc7808a01b27e2c09701793f0e7b9874e9f83160c25e85b89f7f1c1437e4fbd854e0a327ddc1f303ea06dc0c44fb988020f7437e4fb783720a1a7dac21104f535fe28f8d7e9a97352c6ec4fb3879e3ec618683ec8cc319843114faf8b263b127d6c58d1d893eae022806e9f5313c42f14fa7869a10f27d2c447067a12b27d1c44d1ce53e862248e729f3f15047bb4e9f888e3a7a7cec5410c213e6e2268f998a2a175273cc51f1cf13e5e290831a9f2b3bc42ec4733875a1cca7bcc5810a2a112c7568ef10ba93d5637386fe9da314fc7bb4ec98c5a11da760c5210bc53ab61e1844b1d3f0cf42174e938b1a14742f14e85875a398a740c341085d39ee04d80bc9cf3164c6bfc30d1d891dbe28785dc8ec714fc305475d8dca0f74200475b834a1c5a1d0c4f907411d4e70a85b51cdd1cae112872a8ea3006c742435783720d5a36bc5c50dad1d2e2e08f548e93170476845f78b823b022e6c4810bed0c8e2e6832289ab135476447438b823a7a39ec5a91afd13a62e584e88e77173c73d47338a5e39e2398c5c71d591c9e2408e92895b1714256471b8b823a02314c52b0c511c3e2e1870e84fb171c13e449588fe1252254c481095105ae00f816a82db007c0b64169803e05a2180c02106010c0e010830280a7006c02940558036015202bc01b00ad02e601280b8816f009405b40a9803a02a2030c02300c10196011806480c7008c031417f804e05fa0c0c027030105f6013817c815b0074056430580420c12055c01d0155029e00e80a6862f00a418b431980520c6218ac029062917ce2e185f28957120425546838ec61a0a36cc7630db11c563b187148c771dbc31d47118ede1c6a375c76f0dd51a863b786a08a371ccc28d40118e660042322c7330c891b4e39987268d231ccc34846518e661942365c7330da51b1e3a586ca8cfb1d2c33e46658e96199232cc74b0cb11aa636386a88d3f1b1c34f46898d8e1a22379c7110de51c5e39e8f788e0f1cf439d47058ea61d4234dc7530d351bde3a987168d771aec38246cd8d761b3236ac6bb0ded1b2635d86d48d271c1c349467f8e0e19fa33cc7070cf119ee3ae86c88cdf1d7433746218eb6188231ec75b0cf5) (ReplayFast.packedGroup 6 0x13ec28083a8a2ef0dac852517583be2d528b9c04d0096140a8b8c211226a1bd411b500b8b9e402a8b7c541059a18328b6c2a104d63d0c7e18fc0a1cf0a54873516b81d6039c78e516986760db20facf130a9907b60fa84fb03d9459e29581e881db1474076516587aa114c21e51638a1243228b0c5812255457e27586129733021c5cc50b1818e42c28aec641229542ce3278b548147028c859515b86d2456601891589d77147c75d515980e6015289dc0392275455e1b490a4a11304840a3502f804640bc844464986ce19248a75155805218e28a9c141021945460928146a29f01fc1b38054a29b045405e514b806601528a4c5b108ba44da855c3cf08852e6606390ab1731451e08d8146a28b180c30c5143879e10fa89ec0290c6d003e095913c8013003c004836b0c9201528a0c36b00a944fe01482f51fa142b606790ac808701040218502a27b10240e340058c6e0014053513b8716018a31cc01d0c7144e617a8315060219ec36851378a7e184a89ac29305661cc2857c5810bad3df622e90509e3f0ad40d48f1e9da311747684f0f8b4e0ae412f872d1e11312622c843c8c6b0224860437587fa02e20ebc3750086016a0e7c1cf09b2075a0c0c027094e18d433f81809887007c066802520e131061cd8f7c96bb0e747d54b55807201825a9cb5316aa0ba45ae4b5385ca0b9c5a94c3f904e0ac44094c21856a0ae43ff4c1f9d0617ca609c5471681302e0638b99810e02da553c4bb154d2e460198052965304940fb47b58042007c5a6479fa1ee152a364c5070d911e5e4e784bd13ad1bd675a86968da7032405c44cd8c061872258c4b108ea11cc5cc44b1972211c45c744af878610c2207c5ab056e1d840bd8f0e881700bc366830487e72d145b382e916b50f7e2c58493046903b62c686ae81d303b407480188497149c2cd8f08805700940158c12805b13ac27981f280572c9c5948027184200a4620840f09620f7c04f802b215e310a015c24b091e009c6108c33164e2ca40148c41081e12c41ef809f095e3124251802d0b6a133436986f500560302125c3f3004e308461980291882103c2578c490496307c2058c430b6a1e7c3da81670f2d1e760ab82268817009c6108b27165200a4620840f09620f7c04f90ae87bf00a462080271842103c2578c4909620fcc5948b270ade164c1258c33183e102c62183df07d230fc3ce8c0a881f009c610802918822ca45938189002e055c89a840f018144d60148c41004e30840c48017215e310c76a8c1f07e630cc205832b1891102e2c991350b6a30fc3cf83eb045e302a015c029188200ac1fc840b084e310a1f9c0b30052310419483250b2e0fcc1e683d3018144d62da84930f691e7611784930f3910461a983a4881f103c208857c829f053c0b750938786424a143c223037a0a1a899c185096d253e1da83b1129d12562c1849486b303cc19180f3037e0a3a191c57b06b106fe28081bd037e0c8a818c2b90e1e099c8188772a263169c78450cba1961d32897c4890b6641661e69058a25b16941e19128a2573f9c2f7512587864492894c4491d391cf6240873ca24f15ec21c83db051d44962248ef18baa3bc474051238a7e118c7a951218b3e1124210911f8baa44767e185b6a2373bc42175119895216dc187841f0825445e190841d096e02f488ac0170309444e22986129a5b341c69682dd1a31444618783ab073d3f362948481097e3f32887cfc30b751c46388875e9e571d9c383854886b311141ac8f2aa21b0c842d98412a2173dcc2eb510986760e327a5cf4b01e614041475107898616da882ceef1ea13b7e2448edea2071adc3bc8f089d77164c75d51018976149479050ff848e16da87ec5b71f9612a287dcf0909c209e287cc5b921ef1c1439c50f5840e074278ac26b1e2943ce2d984b29e43143479050f184d608443a2874f0b7143be107863aa1db149c15a909ea1d7112474090e98e021da42ed45cd86261732873c26705623bf4872cef705d5438e10382eaa1c3149c28583b50a91437e0d48278a1bb053c0c246c98a4e166c26186c91e114336866877484830c3428f84a104820fd286dc24107dd436638a8736a12b42543b950d78986125c86ac2470b71434e1868d7f21a30cdc1f7449589861252123c7150e9d02be11080af048d433e1e79020a19b1c1c2a550cb9d0617ba864c5890536175a863c0f31cf943160778e7c95ef0f5457b46c99e22152204fc09f013a15f2329c6c90ca50e160db81830a7a07ba1bfc38509e20dfa861c223037a0a32860c2f5014e257c18050bf8006015285cc6c90cd50e9e17a830087430e841d350b78a72184a73bc6350d271a4c1064e6f85760acc15b89f68d1f1a3c6a5464986021b343244e679c5e0b8c7034e5b879e039421f4e478c860152347c68f1c8e0cdc85c8dd89c8f1a3c7338e6f08de39ca66cc5690ae20fc23a9c541059a1842347c68f0ea614fc3088cd9059a051a66ccdd90402081c66c83331cdd336644184211119257e366865e81a7034c85647538d1e0efc199832d0ea618442a090b712be36cc6d482d71b35257e1008207111a220c2108e468ea70ccc1938335028e1a3c166811f1bb2080473b8e6f19b2396c3a983fd12bd42de27c84eb020e0e0a347c5b10c1e352c85b8147023e0c9c34750b79cce376410382011f3e)) (q (ReplayFast.packedGroup 6 0xd4c937527182b608d2937c45908813b9e22a8ee6a4db14cc92c52678a32499a11ec23d0af949ae75892090c5549a630f860e888b0f542298444a4cf14cc19d909ea03f09ac8724e959d2a407a932ceb521bd444e2d89112a4c7096405a8416a2670c842d9853b2265136e2e184daa31b460c8c652618a1a3c1a60fcc1f0e9949162e38eb12489497e29385091fcd17a630e85e8a4bb144c24c525b8d62496a26dc4db0ace1d1c35b925b8ee643ea26dc4e509b5496628b82a31fcd478e240834123c5495e2e585411ed940de0779036a4ab0d348b252538b62114c307525188ae1d8a927c43d0ae2184a926c4610c1d17a629085e8a497038c23345e9855217a2924c0ef07b5491e2298f76a48b48243a252438b6211847a9524188b603948c2523f843a0a9c7db501f8546407a91ecfc32095370e2398dc2a477099c158923b209504ee09c8603027548ee3ac86c505d941ee04380c720f548be91788aea4730b3491bc463226d48d68f39011209546e68dc82f2a46707e48b052318562466a023c047075118a617586290d8548be3e2921510f548b6916904aa43b09ac90e522da1de1d327dbc2c91f6d43be2d090eea457171c10b85a12122412a259c53909651b7e36f9168a4530acc149826b217a44d2913c3ab074148562d8854124293dd629284bf0b3a3dd2912c58d0a3a1282911c463216d487e100921ea4431c14825513184d644c290ac46124291e7e3cf918aa43f14ac2a6521d853e125a90dc2cb241d48662d88412a42f150490ac2cd0c25412e2d0904aa427029411b50578902415a908c0110cb51d2614b82b10e91407e15b901ea41f038c81b520d852e170415882170b5a135476785d6a4173ad4904c4e50ac609e2323c353088109ce139864700a9481e310863ea40b342c6ca4fbd843a3ef2901c54307491aae25c82ff1d89191e3558646a4030b1c14551ff9de63fda8fec20d0d22199a8fdc5370e2d47e612f8236a38314948e047498b421d228fbc66f01b947d63ea81f90fcd47ce49381f9114147c648081f912c9342e6858dac8957149425f859d0955438e7fb8e9521c534be16e82e91a5d41ee83d80b6a3df12fc2ce85b8a3db24f449f9027128947ae1579148a1c70a8c871515381b6454a397c5c7042e3bf42d6872e9a170b7c68551e99dfa40448c551e7856240aa8f2c4810a5e1c5a8f1c52f1e6d3dd67ba8f20a3c314a48ed4f1585263c528efc52107c934a617182e91a512f965f3836517c9125e28681670986377424b855f1e19477628384c30a91476e1d78548a1b3125486c8548a1cb0a5487290dea3b3426408551d385663672314c52b1dda1c1c31491d31e41475e29284bf235d4756776870703ce152c8e9c179206547460d7820121ca09e28e7c5390b5e12d28e6c20721cd472e10382eea39305e425a435f86be15328e3c0a301e9471641282950fb141ce163907286b7146438b42f985f20d6a207c4bf081d3dc62948f70a3871cdc1a0862a9f97099c0bd8fcaa38312fc2a551ada35a278412f8a38a35b099c8d651bf859206e414551bd89862c3286bc5710889419e16490669bbb141c86b4d159bba36341738d14a37713ac27c837ca3731b143ac51018972056c24e497392e646e448d4b698a0e12ec88090d9204925ce10381f912e52d965b48b650c7546e61008890a36f038c14551b581c60a223f4c811056e1fa27e5c59d0a4a12fc2558fcb0b7146ce28681d2a3630d2c1c051af9e4243dc8c551ad84d6261a7bad0f70b6d06fe0df8f74a357056c24f51a982de12827b5c5431ed5469e0dc82c7051d3f4e78b83c31fa61dc28d2c583233e404481551a3835e085c0bd86a784ae079c77686a6817f025c05f51a18b4e3a0c75a8f0909c218c28cfc4c3231716848c5519d8986425684a824aa19b149c283824b098643328cdc29302ce437c37a8f14a32b0a4c28391950d5a437a8ccc527053e081c7875197852e06bc7a18ef30c611d8625e8760a32b059c0d490f4a31b0a5c2eb875f1d6a0ad42d3863109c23f9a8c3c75f09c2461a8c4c58b098645da87cd0f90a951a26344876a9fcf3f9c78450df84220a6486f517784c216842dc431f88be0c7a395c57b0e55400e2849002a06314248c64181832a060261fc59b206130866108c3e9f9b16a47e650d38b26434a36bc33d0dad440e2d39102a2c30a4c8c4515780e645da78fc2951e3d42762cd91608b2b01e48ab42418b2a090226dc4db213942162e890849f67164c7d9518f842e463a89dc07922750dd60668374a303033c05350a580e642927e0c59d1f81422e2d7918087cb0aac1f24c4986a631227bec5b11ef905a60c78168892b141c24a4b5d825e2d7239ec52f0e7901960398064a0a701e48454c15810a305281ec50920791c9e28490528b47168c393402b804600aa85bc5af216d464e29083f6a323150c03581f6a2070afc8818eeaa31f06a415f8278a2630a4c10091889e4b0a841008f250b21400e8019130a31b3f9c898518b84ce16e278ac5851e29462615990e52269461e75a8278a30b0d34220518389a21364840518188c242da206c40d018145fe0428622a2e3164c24f43eb852645c21f1c3e307d615f200bc017018145f60a5816a83d706ec0f58048a2f704bc7d546c78a860e8a180c1a101b218da003c0210d8e18dc0038300a2f3) (ReplayFast.packedGroup 6 0x75c2d0902122a60a5448d4aa384ea2a8c2e88617246a099c14b82ad1bc948d65518597016648d414883cd07e2107c94bc58120961d3c91dceb11ee618c426c85d6a46b0f342c0829722a702cc2cb83f1083e48d48a9923a9547075c551861d252e160c2c281d725a23a4c4ea52d185563d72960d1cd114d478e2e291e286b30b2c1ac524d8b624932812c51320491cee15480ef051a15bc960873a9547075c551929703ae18742c783cd1eba3a4c155826725a24b3c58091cd12214b4670882ff06d60fd40848beca59f099c2d092cd0986435424a52cd83ae277c918891a9e1b0cf42238370956b144c81281671e192a8e30e81d7259a2ad47ae8e9305562a8a966cf972597075c94bc91f239a2c4a810c0b320420fd420f9296a55311c417642478a2612f481282471f8125b6067863892c30a448c9495992c225b41898958a51b085c9468f3295b313ac7bb49c583ae2b6447e92a913892a8e0eb89ad154648c447044b38b5e12ca272c6fd0e061d1c35b84e504fd4b261d58380a58f12e495e52c5897e12f44e752c39e5e12b2202c029004a1012356c6ad04f13b1e0358ec68dbf146419d86dea2d30eb48b452c189e21aba95fc4c3205643dc95e4ef39de63cca95ec5290762152295cc5250a911d8680087110ec14ade2e585b1083a027c05e47a185fe12e47d640278b42009c01287a104c2096a950c61d1d254a7e23f90912055429e04390a6a3bb06bc13c4f718a163dc27efc5290762477270ac2971fbe1762619ca8f23be26fa594c5b325412296313861989e20fda0ebc1d70dc10a06352925a83af075c14086190bda3a8a30cc58f03ad0e5e149823483af075c14b839683af1dcc3b88eb11dfa18640eb8f2f0e0a2ca42108fa52096160c4524b298ee23ac477e88fa914b243c45288de8c3317b430c81d708561dcc35282bf0b42085c13a929f05a60b440ec826704b2385422f8131024e33a468f81451865075e15f85ed0c3209d40eb82d1253d075e3b88eb125720f3c15f85ed04ea4adc072843f088613e428085ed0c321dcc3528281057e168410b826704ae05e4594810f03ae4aea594c12716514aee7088e0708e6347a95bc619256d4ae677e8904a56f0b4c94f5079810e42c40639078a56b158474f52b38aae3a7a452ce7921a612e48bb88a4a5630ec42a652af876a142c2a652ad8a16237a1adc53306b544261d69108a557112422688d6a1a702cc8694feb8b2639e418684b91fd60fb212ec027004a0972355c5490d560dba954c583042e09840b390df05324a4435852a788be44328bbc58522ed4a962e381a90a1a1c5a951c4952056463e17f9107883e0fb2720c3ad1c8140ae2c1910695131c1492d488f87620ed454446c9876a267a1bbc2ff07e90a061488281072e1b243ec82810522168410b82c1072e1b2444782bf04ce496c352825702f20ddc75b81a30dc23acc7754eb78a86463a1bbc2810522099c15f91a10d7a0bb40a282170b42496c352825906ee17b430c82c10dc21dc4758902b186702346f98e1508ca04dc1fc8c330da63adc5aa529f84ce37ca1bbc6c905220e5c14082bf04ea0ab41e780b30b2e099c8d083f50d7a0bb43ec814101ca042c1bb844282ff052c0bf51fd884211da84bc26704b119c690890b0872f16842c0918c85030aac2f6861d072e16142ab8291057e085c2d0925b0d4a09d47cb82672342095c6f986bd02f20b4417682810ce2150c84b81f109e60c6a338c2170b420afc92d86a504b203242f6929f077e1dc47038f2f1d6211cc8158eeb1c2a139c0da8465085e0fe43384281879e0a028c7c06b03e10e5e15f82170d92099c14891a10d7a0bb42d0925b0d4a095c0bc8705209617b413a918f08ea11c430e85271c2a381c6f68f9722060efc1cb82d10346150c0f8518f8b420afc10b84db24b61c1435282c104ce4684825918b04b2095c35e8421032a024417582ed0da602048fe46c9852219fe8c786b70ef21b820bfc67f0cf205fc7e0816a85030afc2d08f9708763a4c27882810352228444f8897076a1b22950c32108394a7e1258f09253b14cc4da4fa9887e11042b68fa8a53714cc784518d842e0afc8c6453d8b6614f425a5299861e0e322d1c4bf0b454a5e17f90fea0bf098482f5295a3063f9a879c53d21e5435e22b835321ae4942949c2791de6177286cc4c321b140c62939030a39314e42d791c8a5231a6c11a428b851613ec921412b8a121752062c12b018941de83b876485030afc10b844301b60a042f9528f8352440a946c17b0d621a9412b4fed867615247f6838ca08f1d943af87471eca411a945cf991dde3e4a801c527200539ee0728e7aa51306bc94050ff898643fc24a51b7855246da7a5c5c703520d6e19d835a85033acc1404e7b8b660c8473d841c888b0394222432381e611541918f4a86b3116c1ac41cd897e12a20e2c1c5039a1c5a943c59b1ef53c5e2938f168d0b1a147b150818a421aba160c2c10a6a06bc84052858a0207ca941c05d03ed1c4e75a8712a227444c27c9164a50314dc19d8f36a3f70d048fd527f8c1a183c29f8466a1f73a0c75a90faa4fb14cc2f7527b8a0e1c5a76ec5b122de3b728bac07722e949e60728ee6a4ef3b7492380e524ed3abe15a8eaea4ef13e4222527581e63b9a929c5b10af93b769298edd248d49ce78f8680a4df)))) (q (q (ReplayFast.packedGroup 6 0x9ac2c285b883d311dc1879226827f111452681e9027e296422a870b1e5e3e94242445594ea11145268455090b2324531445583d20ed409f8a59088e1152222c1e9027e29641d6844514c63e942238f650e12115653c8476888b115409f8a591cb6116c53d85a51f261dcc38283cf01ca110c27883e5132a29dc20dc4211d0d084e1038f7083d311545208f9714ea29ac53b861d03d229341d88529088a04fc52c859f08421bac20d8f6508aa1e943d185c50786424c1a08f83062210dc1c7808d0072477c3398995090a084c2c2863a83d311545208f970c3a29dc53a8a6b0dd61a2c09f8a59069214fc23189ef1ffa298c849830f073e3b1c1d483ab128a01742958201056e07a436c84d9243d29ae09f8a5914d629e62108a7694d7115452091930e9a04fc52c8a7514ee167c8158e8714d6265473c83370d4123261e78c4888ab29e45c9845514f604fc52c85a514ea232429382a30e952e4e22684491482298c39fc0e51cf912762b88c4888ab29e44f78a770b0204fc52c842108aa412c3a78f730baa29dc2c0813f14b21084825874f1e5e115426b8515148249042568a6288ab11342248a41088b490453142c38b3617ba09fc13f14f629dc2228a790586433c1fc859b0bde1dcc34d870524f2298c1e6858f08aa29048c9829123be23244ca858504d63fac2dd8a6b083e059c1f880a5047511562cd85ef0ee23cbc1a087750dce111c1d68f5b1d3e10cc1c683c9079600e418c91f70da1111653b849d14f6433c2cd85ef0ee23dcc3b987050b02111452083cd0e7e115453184492002438a39fc5811dce143c871449d888a29042e882c308c216c453b92690b020abc4f7924114c611241e690db0b42099c3b2875f0d4a1c147b2904b1d02107c2b29262888b0b0c867833b075a111453d846114ee160481689ef0ece1d9413385a10dce1c142dd841f079a4a6490c444585863cd493c8a628587433c526845f088a29e453a813f14f629dc4f785a70a1216041618a411dce1d7c7418f7a8587160428489ef076a40b4226876720061c1c15782c30a92251425c84c300d607b40168a6b1daa164c24e46f788924002222ca75149a11141a48a4106a6298c19c89ef027e29ec2d383cd219e142c2c783b5088e17bc3ba87770dba18b41b6918f08ed111653a89ef149a117c09f8a7b0b4e433c53b88c90a1a11144a28f6b075617bc3ba87071e0d11162868f49058607ec3ba90cd0e0e29ac2a5854d097239e41da8a4084830ca419983a0827f16c42308241226e293453a813f14820efc285833b08c216c489b8a4d0762184c27c9215128a433c90f87350dee111453146f7883617147218b93071e078c79b413f9e8a11842d89137149a0ec430984f9242a251486786f71e36298c1a0921f0e6a1cfc20d862d071e0e3402e830f079a04fc75092188def118490a89450b6244dc5268a7701b61bdc7868a788def0ec492a8a630682487c39c87370dee1c1479784370782155c2ae858f2546438e7f58a6a9e1b11842d89137149a0ec453b90cf0b023b9c3b387070a9212e42618e7914d53b9e87185d4848348544a28461219e0abc4f78241025a3b9c7868a40a1c711247fe8a629e1b29d41008a7514ee0abc34786010c3e1b64786854d1e8b14344644f0d87560ec47a28a4c8db3099c3a086c50db13b9e4a28a750402142c7738a79076a153453b87390e82168413386f70e0a1b141758291079a163c07692a314d53b9e53b858104ce438c46442f184be3c92120d21514ea0abc230868f05e22904120861e8e2b155c2ea424194ea251410089ef14ee090413386bf0db32584175424184ce16842908715079a163c8c9829105d61b0438292a314d6090481a899485e329d490a8945040227bc15790cf0a160ed42a687370e821b643628ee714ea0ed42858a631e1a014453b826705e20bac0a08291021d436e38d88c8a19f29d4293852b14f648544a240618062018281ac5850d361c1484d910122ed40861708df2a033038c8d34fe1853e379239dd2490e7519ce008867301b937760dc80e324012a8e81c82a502ce4a443b249c5854e02cc48fc59720311ece1e18e808d433aec18690da8ce31c1c3594661810e18e230bc29724750f1e8ff8efc84b30cf438b403b88424882013caa300760f1c2e8861703ae099c14b8b710b02085c2e385a105624a5c33885090bae3f843b2876b0d4a1c143a386c5004e09648c5809505da0bac1fd80cd09921b4c10587b30cc119c60eb842115c5159e17f841f078240d21e3c03b0b022a8c0eb82b104ce0a5c94b841f219e159c87188fd078e241a2b3cae315ea0f1e1e1920c82c33c140a784b48077159c0eb803b0b0a4b044ef403b9546159c01d92cb123e0a440eb826702c24734950891082c3075c10b8b011236277c8f48efd09721ac4782869b24e100ee13382170b8e168423f8583259a4b3c26180210b721d3c3a282f7042e075c2c185a1098616e43a686a1004e171c23f874f0e8a123c15891cd138a229c1e391890e9a1a843a786991d6216842c18ddd02c2085c1588293234a09e411b8259007619c22b3c56725960aac48fc1d7123e473458080ed1625247e48f80ed1221159e2b383c10b06165c0eb85a12042454c1558b128acf160c23f81d7042e171c2d087450ace1d3c35b919f1dfa246a8a9c5830b2e) (q (ReplayFast.packedGroup 6 0x2d4e0d49292963716ac29882bd234529f62bb856b07d913fe5808a7d13bd0a3627f857905191c4e812871321bd2c4658d8b7506ce2dda587c59d22d92c1e2bb856b07e92bf628a844d0bb50a368b5828c95e3040c07b8f8c95bf13f427691c681d3123424580e91b112b165a98b3b16720b8c59a4aab968e304c59a4a7d82ce246a356c1a904220ba416f86ad1ec52906108858b0352059c7b18f3d046928ce2bb856b065e0fc24edc4bf10d5265628b90ae92df0f347ab45dda0ee177239ec2970bb51c7e399871f0e79245e1e1900490db14542c084bf1e563e623ddc58113291c8e1b1813e8d1b14cc161464786520ccc1cf462f9ed60c9c763424b8b021424293859b0c5e092c16b82d921f1092e31785810a12149c2cd824b212a29043ba462f8a1216047a290ae815302a4006816c8be306942f844598b4e0ae477d44418a6e085c15885ad02f60d4438e87231d6218bc3548f331d221a32004c00915e2110453e8459218a2aaa22cc44114fa0024578873b0f76191c157891706ba00245788b0f0c3e1134151924108ae11623ddc86d0c8e245c2208a7d05960b1c30e896f03f23762323c647088229f40048af11f3a2c441ac886c8c8f245c1ae844114fa002457886470e7640dc58789db089a0a949208457158a0efc7204647888229f40048af101de06fa220c44100122bc493c886c88b32b1455583bf1d0911063238b0f08b228cc2208b110556245c3dd89da9467163c2208ea28c8f11643b88f730c8e0a7448b464780122bc49058f43089a2bf47d98aaa88b3191c2208b1115be00245788f9308b22b12323c44100122bc47fe8aab0c8e2c3c30a8fa28c8f11040048af10c3a3fea220c00915e2191c22080db0012450c578470f87aa39ea220c00915e21c3c220864788b621b2220c00915e2191c5628441069a28ca220c00908822bc2323c0090c8e2bc2519caab077e0eb4678470f80122bc4072886c886305e49414009922e10c453e8009162228cc15a870e946710c453e800916222c1c3dd91a513b51eee3b88eb10f730ad486f4431960e0aa40048ea9160e28cc154800913b6187412f8fe080132c1c0048a7d055210c44b78ddd10d910c6583800914fa0aa47ae9193122e2aac0fc84471466375415b86031b59002648b8295001225bc0fc843113b648cc12f8a3288632c1c8ef82ab155608e62238da280132c1c48b82950f72002457e851d07ca276c5198efd0562097c35886b51d6a43941ee87010d7a21b4102820305da4854166814315be40fc6f683c31f4a11c45558401061a44fc6f34009960e3b3448b82950012276c8ef82ab1556111c71a8603244e386a004c29503521eec0048631146500260b3858b0422144c14a81a90d661ac435a8eab0d0e1a6c380902509323c340ea839704720684134863901120f2c00484309d9b245c14a92d11d26276c57e858b02ce28cc77e86f521352c1e48b8b0713b62c3c22482a520721d7c7b2861f246a4924436923b05963b343075249961e187c22482ad1c7648ec436523596223e7492051e38b8a43ac2b091fa960f2c3c48b8b0714fa478c90d886ca3c711245888f9d05464902583c917161e492491a886d161e245c92482af053a06a428b844924161d7c7b2923b216e2c1c8f18ac524c714fc30f8610a4930a740d4844924161d7c75a8279042e28ca920cb110e1e3bbc905523b88c2118c56f87b3158948d615a8b10a44f0ac451952218ac23a02905c5db0a2e245a7cec2b914651c3e3878a329d9b28cc2d88adf216e2c1c3088f9d0a4614fc4b78ac5056e05ec1a887230c5e3b3448b52038692480a900c69b24b50d462d483508c4f0d4c22b8626a3ff15c421c860aa3ef16ac9464b29891216cc190853b165215f425b809f0f3947a61aa80690751476e23f927aa38f01641c14a798b8e175c3b3875f241629e28d2c597231f0aac751518d8a12175a8c3c7010eee1c0c35b8b02a2a7147430f41bd844606f4147511f89e60fda1a8c52f06a13a761e185a51d393c9615b8f24a2330a5413c51178aca15742ab8297056a460c94a91870bad3ef60718fbca20f3b84880c4b7065612d287ec2070f8109362008f83062e093485c80b6a1c7118430f8ff8a19f099c28384c3219d436e14b9296a0d3187c7684f1b88fe41a439a8f1aa19f080429590f89e93167c189852f1e91423e70b8ddb05ba394283fcd490c0635127c8c59f1f213c6e2948f1a9d4311fc75050698b8e4a22801c15103813eae2ce9118822f045c7d54fef89720c3c2594ef99df23daa7b8c297056a3f9a7a4c4bd21f93d16293859b0ece1d943af87070e0a3a0c2a585b905ba092a79dc2b924d93c6e26191da94831c1c5204f0d83aa01f40e84f079eca3fba773ca3503ae29fa750c5130eb53a562cd928720fe40aa5c9c2b90e1d2c0e15a8f610be613848474a7b88b6485a53cc1af23f509ce03d814304e521a625d886888b311644364a778a4e3d82242c4851f3129d625d92b88ec7118c3b14a6b8b4e4632531ce951fed296614b85d8949b14ec88b4a4185c6152a4f7cf3b0ca926562ce8509097e447a388c50909561c442ea4945897e12ec581443d86a6115c21e4619a286189c07f8618903f04241c147a5a20e11da3d1d173238d1b6608283f0827f04fc40f463ba0d242c2242cf13243d115602280f4888b) (ReplayFast.packedGroup 6 0x116c72d50c787ee0aa446382b521e936de3e890e90ee23dcc2ed85a509a2135c28a8db71fa6236446390c711fd1d0e226844911b223fc73e90c501b61d0c46350f5a1ea0aac44f50f58b4a17cc3b9870508362432877c211052609e2874cb9311654366226873c8bd711ec2f585daa19323648c991df0552227c4859131118d430686288d884f73a1c808827a8d0b084434250bd84c216842dd509f8a160ed42a8435f8a4e06a410382b5052a3c7c784909f0e6a0d7a39ec2b90b4e0a5c10b8f8d23061d7c39e50a98a2a43a47d24b6196c23c5a853c2110ed9425e80783f09eab142c383835f0e2d1ba614d8f5488a3114475e45b7810616ec2db8f1b0dd13d8610381f912a5137e83885f31ec21c0426f5095814a0fc2838c77714ee41940045055932e232c8128a6c9e1306a4293820724e646ca53cc2b3052e29e277bc04300b51cc61778ef70e611ab62c581670d5a1c3c1cb82e124ca1a5a12cc5c504b13a3e00d801f040e073a6dbc297056a3c243b88eb11ee617642ac85f68edf0acc8e844998a1e1dbc747801f0042161c24c4bdd8d6e1dac22485da81bb023406e475d8b520c4c297834107861d741c64b8797ba2e1c6e283671b6d2e1e1b58b8697bb2f745ec836517ad15de4a881f911a90dde2bb8377017d1dbe2c3876ea08f34bc3a650458b96494a145c0e305960a2a122c2a7048940fe23f858b041e1d1281cc0cb016d121628a84848d5b0a543564f498b063d22551c5a1212d29062c48aa28177117c05d4713888e1c4a387c29914811146228870e8e23160438842bd857a47da7cec5831f3926561518994a05701d45aa406180e60182805c597201502be2cb80ae848b165c12250218b0a48b2802c5c5208d125e2c28496949b16cc526439784220e5a1adc5c306b53fb62c190fe9fc317148fd4fc98b0a48727d9c50d21e934be2c290ee8e9316043a44d0b9a5e342a7d1c59b21293e762cd919c9f33160c8cf4f8d857246827bdc021227d30ae1b380070c860154001800b18553db68e2829705461f1a7b5cd2b05be37927aacf731d62084486484d904f13b7e2908ede9e8b0aa40764f3d8c3a0c6a795c4eb09e20e8a790c087018e430278ec51d07c93c6e06b80d50b753c4615483f69e1b11bc69e47339f4a3d5439942498b2e0922598c4090185188e00d8b3086070bd418145cf803601cc311421d8b9e08748974ec78626424a1ebc06b0a860b1c7e440bb8a8616cc19084b71d8e47a40c18f4707ae02ec20e4eef80f6452a766c5070b3e108495f4ea98b3e10848154ea38a521c1c37383af1fd92ad638286a50b4209848bb825709724722389c3b51f4a3d9438491fc8d0b162c14c81a90d0a2ad416e87128e5315d43948f6c9b6b0a5486f826b217934c61078261171119de33b8d3105ba347a33bc2e9204105a60b4867722e936b600f90708137026c8a640b9819a02e2678c4d70bb530ae01083671fa12e866158db103ca35c25c7c211226a1bd41cb4b8b8a0e3c6a5c4c58b20a928ce5198de3046231d25c3c3691b690b0610882c0946708ac5194b85883e3a1a5c1c20f0ed92e067bd8b619dde04aa5afc2b9040e1cb46234b599d061a5a5a9c5271e412d3e239854c8cc300943304b4d8a4e3c847888c46969315747bd476d88fe1db25a2c3cd07e913be2778fa496870f0c8754b398a12176a59ac2ad02252c962b4857107e92c8e67d8d3f092634ca590c06b22f246420bfc18f02fd2c5e2c09120962b145c5a94181806201cc0c080608d0b409414c868481e303c411291a6946708bc63e448b962a2c1c5198103166a01dc59180b1091a122c8224b15817e0bfc2bb856b07da2c5403e807f06662d6253ec0bf05fe29f2583c0bf05fe2c1a58acaf1163e2c8403c8b151466454458b4af1817e0bfc2bb856b06660fb218ac2f5062928ce5788b25007a12c678e80bf05fe15dc2b580b107e9001632c8004817f02fc25883e714652cc68ae8632964f022431c4b198746119a258cb3109612bc6040807b163116d615a9194896312c42da4ac3945a12ec51245b5817e2b0c2da8a33020a15ac27686af0c3d2aae1288b988b6b02fc1988a3316722d1c19683e7168616d4555800895872b0c5788b48963b121c24484ce95e32c9c8a88ba0958702fc5618af116392cfe2958b3d8a0e4362599c0c7214d2cc619680be963b0c9459f838b16612b0e05f8ac315e20c9459f438189fa13b41c04ac3817e2c74198832d061e13f427a805d07460cbc5b08b95090e12245c785b515862dd455f4661818e1982598c32d16812c765788b1d16892bc605f805d15e12c7602e80bf15e22c72595c19b0c712bc651980b115e12c76197846f16851ed628785871e4506068548052817f29f421480be82e74aac46f40bf94fa03a45af8dad16562ccc05f8b31167a2d3c12980cb01623c740598b8908ce0ca45c084f509fa121c2468173169a1ed40a5833317060e8c19b803d17162c7403f8180967b1224246818896672e1459e8b32970b36b4595809919e12cf65c48dad1656036c59e8103024a02c47c64b3d967a2e1c239847117060ccc5c24e91827e29741898a509cf719045c84e41806601f40294e1b8e9e16da6f3c19f227936b60528b069b4704740a34d898326094c0be4cf181c23c72609c2b912552c9603a808116492dd625e84bb0011))) (q (q (ReplayFast.packedGroup 6 0x385c1708df105a2186a18ec22105560034174861f1a9904a609481c6844300341108d1d06170b9c6f14221801a34a2057c61f0c3a457c1fb400d816608a40068c75023a041c07d8beb19ce383c03e8089006602ac32d8645229645041b48df9065a3812006c00d01660474155810701f602bc11090b10cb61914103830b1c82187c67b430b820e0aac30f8c04844332348a28c8a823b41342bd8220815f0474858865b0c8a081c16e80ae844302cc2cb9096823b0b7464040af97ee3904677400d801a271405985970452047411080d1015a196c32280af020e03ec1038c611772390464840af816602bc1718cbc84432cb45978c51189d04760068229023a034405686550c96080410582dd05c6330c70e8da301f630ec5aa8cee83c303b4770411d8166165c6278c811b4630240f080af020e2eb40c081c918be4374770802d06163b12057c0af0486030476a90dd022b0c74879400d938a02cc1148115001a31d46bb90b10caa192c08e8df104420b4c70b82d18c06384a110c1190246339c8ba8c30801b04540c9800d00a7082c330400d822a27140598c63040e082c16e82e3190231f4646810701f62eb4629803300a6190c332867d001a180c645400d84a6032c16881d9016e00346c4411d84aa41ea08ac0b3022a2cb463a8c4f05ba3204646811f07a504564e28229022a31345b641158416081c11482dd01a20b8c05686550cb6192c3228b6f022a32f408380fb17722e44648411598c2172c6c08b7f0442047408a8c3b22ea33ba110c0c3017a16c4110905898c3047c0a34b6f938a2dbc169811f0c3a336a5b7c61d1ca12db62cb8b6d16de37c465c8c51823e0b4c06180bd0b62027a626c20705b2082c6f1810701f62fac6738b910112190c32c80aa87a7165c05e80c304420f4c822861c8ca731643308c9e812f025c0604315871644ec32983148327064c626819f032235da626c1931ada06546cc4193832606840ce8d7086f70dec02d495f92be0c0a603c1a10c6d300e1958fac951700241da83b1151518ee31d8052976b333465a8c4d198e2ed46478ccf01a20dac31a4bab820a179a0b4cc6118d231745d58c0718a207240b44bfb9ca63954601836517f539561b383691ca9394e7298bfd06d6398a7dcc60b024e18327d5cc2d07163702733ce671b951c361d684770e1a1c2c3828f2f256616ea37cc4210df21eca772c4b909653b2e1338b5e9c933fe409f474b8a2e06942e083410a6e1d2c38b86ff0ece3a042ab90428e9715842aa8ef089370ec4294834108920e3424d812a8b9b14bc2e6435b8a66145414e81a90e96176c2ad835b0ecd37be010902e9b6f0bf400c4cf387863ee43d94bcf897e3eaa535cb930b4e40fc3b84a3b884240823d0c06b0a860b347dd47298a161c1c36e836d0f4215222bcc5790e5108f62cb823c863f17141da833d0a9a1cdc79792b50c5505661e6831f02b215f2488c15102dd243e2b7857b07d913d627e84f5074524361c5913b0ca60c5a054c0d1045e02a2479c3cf212d1cc615982930e6116de2db847891cf23cc2814015802a239a0c4c1570311242e1088217131124261d688e8887710ec27890aa8e8708443a148ff8a4e4a72479c1590382239e009822691b301ac7dd415382a605d238ccb890e32244a463d05d11670ed41d88a3a913f338c679854719ed221e010801f00362f3a3e8c5a704ad1d264fb820f13391d0e10788a88ba7135c2ab85d3085d0b3e4438749121e1d0c47f83cf1166231c3e882af059e244407790c508863e2c46c83530522145447391050bb5221e3a4890f1166221c46347498e8623cc47f47439166231c16787431d4a243a3a1c8b3118e1d0c4e2889e8e8722cc46387490fa20abc167891109be1dc42c482a10e8523ce72488b3859e36dc488429b8b120a6c5354887889a431c22488d9202a23fa32ec21f02e105ae0b5865d21611f4648682cf122222cc15c82670c3a37ca39ec0db2285103e7c8854723f90b3e16788c70e7a221c479890b121a37bc44f87d1059643a485b8909081e22ca724c73b118d37be16788c724361f42479c2cf118e1d2447f88f3121e113486048f3859e231c3a4873b11fd1cf616788c70e7a23fc1ac87d08e7b0b3c463873d0e931124223890f1d96236239ec73d21fe243239ec5c5059e231c0dc82c9121a414485b88b30b622424479848108420f0c8108ee5113d0b3e48690f51c9222cc13382cf110e1f441668dee859f22cc87a827503b21d2447f873d079e0b3c21e90b72226239c484844111e51d267248749121a112422390c9121d392615888b28e931f443a4873d11fd1d263e890f5121a448447983c31c92243c3a488b29c9343d43e89121225e221c1668e48a25f23cc486890b0e264322890d215110e242c1008dd494b3160452c50f5921a43d487fc7d121d3118422d846311e623fc47384210f663d9438490e908ed43d648687d108c2116c47988ff0b3e10841e18449088e243c46c919323be0a4444f82110b0a09ac20d874f0e9a1a6492286eb046e0ac45cc8f82a1d30ec448550c788920f3c47f47439d623dcc3a185d88ebb10843ae4db79166075c486473d8e7a431c93c88f28e7b396c488890f21d20d3446c844d0e7a231c07992751f1623cc1488db68e7b1cf445950c7a18e13c4874c0e52155431e86389111cb7) (ReplayFast.packedGroup 6 0xfe19b833306520e8430f805b007e04ec4208b2f007e04ec2c785cb021a0ddc2f080430a822e92420c63706162e9c084884086170c2c5c8408785d2021c5d98c72974b314c366c20121f90c2e771830b0d992cbe0848ba7161f2e947014ac5974a37d45628d909083341c5978d18907f211c42088450fe22c3c41f4bb78102020c6288c6319592ec60408c24975f42dc5d6c5411f752e465d78c568c6f18dc612475185d20b840438de88cb3033c625465381da187a321c6431936198462b46438a8e194a31bc0851721015e249865900ad001e0038bc50015064e0cf8197033a064c6b143678a8e37e20e5cee30396032c5d683331a31072e0128c2b00160ccc69d400b804218dc321836b2282002c7e84153817e2f5c655857d004a2f443a880ff1b3e054c0e58d5082e32e1c5e680d500062eec07f8bb70042001c7e88643001601540b84003804a000c5d88cad19620d9c6554bbb81aa2e1c5e88021000e3f44321800b177601545ec4bbb81aa2eea5e8cbd70c46337a5e6cbbd1a0a32540888d06978b190c85f409b8756026c3308bc517612efe0c98bbe978b19846158caa978301fc6304ac5958a081c173857d059e378c0a984931ab5064e0a78192977f06640d08d56976f0b946cf4bb3996a38140cf8660975f31542a38c588617194c2a38c60818f11cc6ca40879766031c5d68083175e040404385470615021e6548d4f1b3200940434bb398ca151c63a4baf975a031c5d7854708e6383a5d7c0831952353c6cc8cdd004a066c5934bad99fe151c68e4ba585ca0ba46d048878a8e068462d86611941192e04185470c9611cc657464b8332198462845cf996a38146fa8d5f17ce380467280250192066c03d836b0c45102e00a80f4803f007c249840a80cb173c32580648d9b198464d467d860a11cc6b0819b1c1d0c160cc81a108e635a2017cbad0cfa221c04183ab004a03245d28c2b005e2f345f48beb0d9a124c5f28304975b221c04180d5175e2eb46158473176d2eb66078bb3199633240118bac975f03540418baf177730ac16f847317ea180c5ff4baf804a035404186370c860ed42398bf922b230f25d6cc070c86456a5d2c4731bed09a6065826917492ea633a816c974706640d08cfc898300942604b7f9a362efc68e8b7f19f2345c1b4864309263f5257cc887075601cc01786370d9a190c57c8bad17522e8c6158bba975b2f146158d3497472e8c5d4cbc122b630625d2c3ab06fe32745d78c9f192632641b4849313492e8e249836506092dfe68d8bbf22b6305a57ccd47183a456c5e3467d88e632da32ccfd50c851916463888f19ee394413b8e3c86cf0d9c8a78c2b0c8613147ea44c180463032184c53f246e1e8a168ce0705be39120f0d0b520550656022812d01e9031e06880cf018e325a0b8c2e517a904766348dc91b2207846564111819630aa055c4c9098a130457c409b98d231bc5d48c6518ce03540d08c2a801b0c2404d800d0166165c84b8571028e04940918dd905a202ba04dc67d061202cc08e80ab0222026c059800d175a0c2408e80ab022206540b88c71174a190c32c90b1196505c6055817083c3068433041718166090c826821f16fe05c20cacbe117c6026c5d1819503362f445e581e10c3d02ae184811d01f60aac0068645175a0034059822905a202aa322c61f17c502ae44f8c71011202ac32d864517492e8e5d18ba8974b30b46e5915b1bad2e8e5d28bd9176201e4330411d8612041c08e407580ea01ec0418bd880eb2ef403f8d0680e701d45d18072974f0ed41d88828974701fc03c8ba280e72f0c0398c1a80eb01ec0418075174d31ae6c882df1b55318e5cc8d9104a236aa630c66119292cae6cc82df1b61021e0438b2a989703540648c4a989f0ccc61a4309801a2eb46278c3506660c22627c2d1189d314e6ea84731b8d30968298c151849223e54584c3111d31466358c6908e63152627c0b30486413410f81711cf23dfa2a8c5511b8637322a8c47508e23712184c00d0aa20b4405983ef06123dfa626c4711bad15466888dd708e2374a2a7c55109a2153a61dcd9b1a220b7c6d94bad866e2eb261acd111863375c2398dca9823081c1008884981311242f5441d823e10725fec20704022232440c207040222025fbcf6117db080443f4bb9840e1f5a006c00d066e2ee2056cc7317ce30bc0568cb4977300345d6c0b306620fba0f8ce0705d23502024c1bb009207c25c8c07718352dfe78e861e96df0f340604b6d997a0b64661860319ad2cb673484731ce9115609784548c7702040428d3e8393130c25d891480af072402b43d3840e0b3a110c0231821046690b8070815b00c431d400d815a00342a3811907a6381a08cc0ad016608a408c83d318ee384408e810701f62fb4674807d011200cc055865b0c8a45041968dfa823302b41108d1f1c2211c41998e0a815b2db459680d1045202b432d86450caa192c0068547016619f4103820104160b741718b6f02320aac07d861f113e2e445fe41198222386408c814696df041c07c8e1919d6051c0918b5518692db6174800d0cfa151c76c82d1165f0b8c6914b2d816600342a3811d055619f430f8c868cfb02cc199832d07dd0f4e168811c863b02cc84b422184420b46155861e844341342bd80b30b2e0cb41fa400d801a0884155831d1a3a)) (q (ReplayFast.packedGroup 6 0x15c03e8293053e04fc25f88cc82d3187c1fb84f303da464c006803f1516223c1dc805b118e072c0b4810316da00941498bf11c6e378c711826d001507b616591b680fb38141718dc880af2fbc7168d651c4238ac6d0807d00ad0776447805b05f6072e6ab8da7045636620b4ca3318be198465140539fb600341978007007e05dc1948141020e03ec154810506fe2c9490b818b039603045da80ad023a04ec0918dc700a605a208ec985130225e44bb897b17162482056c0ad0239072e1208123226d070e96284c31399027e001809f028d030602d88c7129e02be1008730813f000c08f8121013e0414058840d015d027e0018121023e187c2c78b07013e184c2b8900e813f163c2e585f9013e03020c9c01907a20bf20c1c18300e301c46964183855a05c602d88c7129e080414991d28137026c26184bf0a1216045698ae7224a2af20a9c449089a2a6a038c0711bd20b6c6ef412d83da223c4a781831741005e00b816e822334b463582e905c237a2060c4290181031e0e181dd0301000e2148003012e0442017c0c7005e31e41178d64823b38146b3822f190904461978b25160e000c2e5861f0b1e0fd404f8b6e815b223c05683d3040e0804261888c818f00bc116822b18b902b66348d91045e354a055c5090a1a4ab204dc945237a2bea01ec0cf164d00be6af8c730462377a001c003001a05dc19783371f5a187a003c3371f59000e1998003018e17fc2fd8603007a172c05583e907c20f9c058810f0652001c05683370c3e0fdc27684f109e615f417e802f025e011400c815703de3f1a017c00d096600fc2fd85cb005e2b12038c2df05ca3862003c03d018e17ec05583e907c20f9c001810f01360ca41bf80b10c06003400380ad066e12cc03881110c4e0474022845507360a1c6db40ad8006194a003cd331a762f0c68c8c9b000e34640cc8cfa8137172c039809b087a45ea055c003007a044a04dc48b00e615f4051812f008a2d7422a8223188236da03ac0290441016e1d886c880070cdc1998002803f2cac17082e91be1000e01e80c70c0617ec30f85e105520cbc2c784a1001a072c03a801f00b60f8407f8329096600fc001809a80b7189c2e58b070612042a00fc03d018e17ec30f85e105520cbc0e580750b1e1284006805b07c203fc19484b3007e007c04dc5cf05d205c200fc00d0c3e163c259803f0007007c03a85cb01560ba4001405b807a031c0e580750bf6172c0068b0702160fd405183cf08aa026c0c98075015a007c03a837f111e016a088c3b9111e34dc5e38c9f0222347202bc36b00ad016e174805a807f133c01f405b80b630ac5f540ab803e01d4096830a807f064c05583051b31007e134803e8007016c6158beb001a151c5c3800302a6007c6158bca8617363c6158bd2860b064c5df4269819203546548547197104b603a80031775001e065836b000d04762608b7f04d22be203ac08100e9031e1998367018e04b485b84cf007a187c18581cb060a03fc1fb84eb09e2191c08e837f111e2c3a182c37f0b1e2c941fa8613079a0f3c2a082fb18a5072e18286010a8e34cc5e18c9b00fa072a185c3e7216e0c2c267864b05c2314a185c4cf1dc618d4321807d07722f0a096c333007a042c1f3813d216e133c18584cf0232047608e8e64818f00f42e585fd0c3e04b419b80c6830708044a740ad85d2081c056412d8b1e0aa41fb8113021e13b41f082850af9031e19985fd018e0f8430f858f025a036c00680b106ee00f41f382af06ce107c32c9217030618ea32cc5cb0bfa031c1f0861f0b1e04b407f83f709da15f400680b10c32102a096c0c707ce0d9c01e83330c76314c0968547023918ee18286010a8e2c8c1e946019dc601d45e68cfe86ef473c3ce8ed686170c1468685471a790c166878d37178e327c31d81ca825b0ba42e7411d88e639c2063c61f0b1e17f4300803d0b96044c1bb810b0bc2028c8b9832f07ea0f341e780f5025a485c199837f00e60c2c17d809b8cb2047404d8305018d192e6d78e4d0a8e390a31acee31722341c5e08bbc86cf164c197915309410bee6088201040e21fc44187131119060e6298207040221e4444888d10fa167413d41198232218c25f885e827704ec6f48cc104a635f209dc13b196a093c652413b84a209546ba4119898621a2043c447089a216a038c4cf174602ac68e403f8192035465a403d8c3e00f407e810123263dfa01ec333007e187c197858f023242648c9810907ea0f3401e83d1010e14841ae85ff0c0600341be8501069201c40f7814f03060bec19b8bb702761d4408e80c70c96221a09dc6590ea20d9a08cc03f02760464199861f07ee13c408683e1088610a423383291e55046601f813b0c3e163c2ff832f0b9604242f083f506ee0f341e78ef708ce0d24199837c810f00fc30f858f0bfe180c1978087007a42648c9852102120ccc1fa83d1079a0d741be8501069201c40f7818305f60cdc1858b91077234cc64d8f211a71021e01f813b02320ccc30f83f709e204341f084430bfe10a41948b1880df464c30f403f810e00fc197861f0b1e42040848b2500de14fc1a4864686cf36ec6df8c6f0c6a3382043c03f0c3e163c84081090232003419b83331afe314c5d88177010d04660848337066618dc185403fa13200fa037c03d023201ba02dc3671b1d) (ReplayFast.packedGroup 6 0x2c7a1bbc59b056a08445448e8686cf437c759906486bf112454c434f84ce09ac4bd42dd88920b721a5c2cb24990c6653289651e66286a183c515089a0eb42f543058bb6174c2ec424f8892093a16ed117056a137c8c38771085e3dcc678428585664772127cf271e621762126c6c105d9090e3b884de84832c54949850f059d08c641983ad108508ae56c85e2831f19e40c741f7988a429460041f59d92176a0f8c2f5063107b604686d2825315d447340c5825203120e5c90b0e910726285835e832b142495e418f831e45f20c1c5650499055e28586aa82a714ac8ea415188be2ca2098c583253d01ee03d8622825f16242ee412d8a4a21b208cc2b705661ffa089c00d0559044633b8c3a821f321c7228e071556334a080c46908da03e61a990aa81eb150c94286c680fb234401388bc80db01f403640cb8402081c44140ad854a0a64523409b9e5a42aa04cc157027501d6283850d059d01ce7e18e8680db2a9c550404580f20214616401f83920b3a00bc0170c1d002e00580030d1d005e308857320b5003e28481f52319002e00b801f01fa002c065801e8017005c00f80fd0666005c00f809900060fa41f0800b08c6115c1948073008a1154007806c80e7115c231853f0132172c0568f2b074608ac28080f501fe13a430380f88017005c8bd800a801f03fc811400b803e002c22d8fdb066e0fa41f383330006003c24f809a801f007c0058fdb002e116c1f38333001e000c76a8bfb03e20402005c3370222043c2338003002e007c7ae800f0b5e0ca403a86070c0a0fa41f383330236046424f80730396044c1b38e751cd2301472b867d001504660598ed5066605bc0f6815103ee093a07cc5cb0c1203e2088c333002e000c19b846702360c12087c01701fe007a080c3bf174e09046698d8704a6381a07cc57d050a1e8a060c9110a05007e19b83330006007c00b80f902020b72051c14f1d75007e199801f065e0dfa00fc10f0666005c00185cb022204b418d858f228e2c1c7498337003e181c051811908ae0654795832504622fec0608b2c8233005c2338439212d007e749833704621bbc08c801e825b04b4006810f166904b68a3801682230ccc00b800308c604c408d812f0dde0cdc0c18e93026e062c0968110822735246a6811302a5060e00b811b066604bc001813108c6003408782ad026e060a089cbc91a920da46a0410f802e03bc00b83330486451c001811305520cdc087424f860e0442121c0e3002d04de3778bac821b0d34814403f8696376a00bc3330006005c7cb803f001a051c08682ad026d043601f8147000641bc08641379eda38bc69584731c7104363668c3481970ccc1f3837e807f005c0018f9706ba0ccc0068377024e04d409b82cb049e04341f383e9066e0ca47ed8d7f113e08c401f82430196151c1a7410d855a04321bbc0170666000c19b837707ce0dfc084810305bb0b7411884731ccd0dde19791bb164a1832065ce171bb639a472e8e5719b6032c0428f7a86cf032406a8cba869f32cc6e58c2d1f5636f40648dee869735cc2538dc0861304241bf424f976218da0eec25504a637ca0b8ccc5194e093c65d41398cde037a015c25f22c1005e0158171021a005c7ed833707ce0ccc0018f5d0272115c85584f11f5e026e5d3809a8273000c087c08705b9005e231802b02e2043419b83e7021e0ccc0068003002e0b2c1668308802f000c83581dd22e2426400b813883bb072c3228e6882a7054c55884bf1551054e0a9844903b905c67ed8333001a00ac001814708c60494093906b175a05c2185c44712090c261838d411c5e0b9c6e543079166253c02d8201052636a20b8c1711c5e391416c8dca83e320d425f883081370464734402b80060ccc015833705ba04141188473048500ae015858f013600ac2c780030bc613ac0f8843b06660cdc182846706524764795430585ba45bc1348c3483e30cbc5928fb9028d00ae199802b0ad2026e2b890968057026c00181470056115c61a8ba703e100ae04d8003060a051c0859099186a021c01543058c1a49fc27c90aa8137000c3b1809b077e003418282cb05590c1600186771869026e0018763077e116c8b78fb90242049c2758539066e0cbc7d7818b0136423a16ece631bae151c73a426d8402459a043c087106e1124416402b9cc63054015907f19ea3224104803c84d330442238bf6848707c46e542419002200c405871f100908c676d8d10845f149409f422d889242a2115c045015a45ca111cbd3214a308a110cf8f089230420f6c0ef2495013e1a7804e83133b540c4824883bb12fc54b41cb911e01c20c9c4ed09fa0df20b4c2dd1a01047608e839882770d2c1838192823b19741214075804a01d2083d2051a160b846f640c1906a130c41740ad865213d204dc09b111e04ec561409f8b0a1d1470d407d898612fc54e405784be282a029c5bd0aa616fa017c9ab0892268a016c207040221e2003c2b10fb9000e00181471fb6000c0298461066e116c23185ff0c06049408d809f001a187c199832f000e05dc03e919307ee2c2c01681dd031600bc02b407d801a05dc0a08107055204141bf8fbb0182062c056805782760472029c0030c3e027c006833706660cbc7ed800702ee014c1fb84eb09e213cc32381ed02d200bc09981c300fa38b2017c02f0206))))) (q (q (q (ReplayFast.packedGroup 6 0x25ee5478a91147a44c44d089fb124b25ec51e89250bd525ee90d882a92eb0a5c0d786311d6a1af435b876b0566436c52c82672551251630f8967128a28f24b3c2cb129f46dc154911e928b2a3c4fd91cd11a924e62c083c711a9249614a88d492230034547409f8b3a027a485c47f09863bfa482c449052e3e5421748e796fa180c5cd43799cde0de2467c5891d720a9483b45d78a2e175a459c2b90f89221e01389888c0314a479b44ab870220321bcc4ab110d0dce1bc83730911090630082170481227e1898cf2911f298c3e4488792720ac44a647a38572201a27dc1a309f614047a691668edf081c0d4854f03a212e48d54475852e11d23a4c99714b61774536470d8b42417a364cc1123e11b1e7b08bed0c8917e62fc88be8afb0f3490c456b94e6009c51440c18b023c8a017c02f0181010e017804286f700bc1bd4129805e04a211ec02f04790126017804882b300bc0ac4503805e3bda277c02f208913b601787a2896300bc95b4493805e495a0f5c02f03d50f8e01783e2891b00bc8054357805e0d5a244c02f0a05121e017857c8887236c62388aa87e70fcc004440b83ae290a1f9caf51436075c532439b979e04fa0e6c5250399027e24084bf013d0e06133800886fb276c43a42bf90460afc40743778d921dba1b2c2930d8d0d6e22384ee863f107c16b41bf888606fa185c5b107350b8e14b8eae85bb0a5c16e428d85260dda056c52b0159064e14a8f088307157c0c14175888e1c320b9c5c514d503a6285831e8143028420540bf889a0d6a054c199015102b61598ef4805f0c2c276856b15e200bc3a486ae805f03a458e82e3061602fc17f8487091a064c58380b3020a040c146837d02e605d401780ad07010b8e1858b07020a0b8a185c0bf05fe0c2c56f84b0861729f419983f309260c2c1be848886170fcc58380b301d202fc276856b02121abc146830b110e2d0459d8365015a00ba443c56b09da1abc23986cd16ed124e53e833314fa0fcc2498337168d124e19b847317291226244848700da2a7c5ba8aa487030e0405f82ff090e1224588849316f601b454f42e396f22d9c1718b5a8e9304145834493817e2d2c2498b7a8d9b41f4467899a80fb01f448e46a78d9a47d2128c5810d4d05c60b882510e91220e1288cd488d711ac57b846c90db108446e486989ea1fac13387f890c7203c2108804908324dc21089308f1b1e342d085a710e91e36407859b102507766c181dd19891e2671c8e3308de38ba24cc78909321e3241bc429001520be3e387db0f8a075c3eb47d18012203443881d710411d2612a8d78862b372c6e08c2d1b7a0c54671441988320c941f6456d97fa00221a7c5690ada105a02bc749069e015a3cbc2b90b4e39fc5cf44ab856a12aa016c02d23e51dbe4be826713811d8e02d904e8ea31e5c0044749869e26da060c1770a3e0302398c45b0df7187c3a946d388c6498a364c25f04d628520eac1670a260752308c1a50a6316ac29886108d8f166c1358211056a43ec85d44ef876a13ba355c6ab150e0ed455b46ab876241d2353c4bf02563c4c0ca467d9f222c5c3a784d7258519e67f78f908ce312e418784b3027d19761e190048cb3161485e46538b3616045c0464b8b024472323c26b092d19167b088da8c8707e447b463b910a259449289671f92258a31bc0cb12b918d625f8267056e3f2c2ac903a8c47099c31146098c1225fc13389ca8c470adc175461182f60adc107825f0d4d183e2c08589138117762d68b8288630adc6d7439195ca27845658975161a28e48d685dc86a30c4c37384f7072210c41a8460984d6272c12f8a1c8c0306a40d7888a8bf323740eb88aa8ac743b42a6805106724b22272c671243d10d62aa843484db06bc159826c87f70ac41fd44ab8576304a254c525097e12ac2548179061e2c821fdc58107f510d62b0855b0ac6139421a42858d660a121fdc21707f6436a04fc211013d0fee906861707f61a8c55145dd841e17722fac58521e117ae10b82670edd178e1078ab48b7b147c2de45dd8b5a05ec15b85f506a1173e1e09095046d16fe12f8f248b7b0c342c991a88aeb130c812455396b22e4a2a8c50b1d4513962e384e48503085c14087d08a8f0eac2a744fd88b6450a279c5ad042e1d1a1e8c57b09e501967c6825f2175008e011806482330f447ab40078232001a27ac26b04be203a003c0070fbd13ce7ff828e8887449c22144e98f8e0ac43e244a7919a10844614231974e08c2027c1bb009d0b5e2538dd483bf369461b81df1af505a616b8d2102d2344a260c2512071129e6e784711a1912860a7891123210c2e955830b02e5127e2b883ec89171544841848b1a0d0d4e1a68353077d122e2378d0888eb232c152899688d312fc09f4035806e00d438b445588423fb2021c5030086400a206c59b219616e21fac3f5081910fe0798f8a887308441499244883b171c85343b98772107220dd09108350b9617282db183e16ea20ece311a4e11d4715440d881a35121dcc3b908e211cc714440d9cc211d473542d9879e040421f42d7881a0b6416b8cfe881b34541718d0287eb0fd47868d4287eb11c42398e5e87d30d0437d927c87c30d0437d929a877334942378d228747294c1d68a468737118420e8612873300245408027146d041e68581071a350df605f836b06ca) (q (ReplayFast.packedGroup 6 0x8942bc80db1e8e26a402d82f9086626dc8d486ff0a52274438385510a9212ec4ec406f925207ec0c389cb034a14ac07489a900de09560ce8999043f0aa430f41a1833a26640c38f59139506760c389cb03423a5c0ce82b11309067680489e10342061c4e59193052206744f188a3001220dc13e89d90b5e095429585291252087c4db4255840e14340d483010a9a1cdc758920904a90c0628681a908de11cc47391cb04aa1afa13ec2070a1a06a4240852504aa1afc39b892484ab1714758862b085a09f20cec8a3035206743b88eb11dd6261210fd2390ff1079637f8775169210ba0d0c7f9030e272c2e288a303521874004850d040e06844db83410a520ec42a687371e5e488431541a19146002410384631ba906763708984830f187472d87f8830b149c286820703523c7c14a81930e6a158a0a8c415069e0c947eb414985223a9a09cc5b1079a163c1158003082e3f1480d4127833a06842a5411b8b0a0a7c8034111827205242f0858f0852049c08d901b020a0b4c0884149824e3cf209cc1271d4d04de2058aae824f163c2d8842901eb406c7e280f482373a942c782a91616180c2f340f5879a106206ec61d0875034e0a88f3f043e0612064c59b086d01ee2cd85ce80c7187c7c04059856a01ea027c059009d01862b4849e808b3e3c008403f92be029a008c03f1a2200440a3403f986231341998dd2802300fc6e98011189a344201fc011189d00e611f8486804303248464011927232cc6ec811b024a049c6718c2d1b6600e40108d7304aa0044327864d0cca19bc6058c7101ba04146d44011927232cc6ec81250236338c0938db3002200846b9803f1ba630b40f28b55008a0ccc6e5403f985a079406683fd11ae3704333865116aa01141938dca804300fc0ec8011127232cc6ec811b19c60494616802500c2374c1fe8dc1064e0cac1928dcb1bb636f4022802116aa193c1808d9a80c337640938125007e04dc00883f90236338c6168039127232cc04683330652372c6e080f522761194326842b027100fe6ec8125185a046c67180611ba600fc0c384a306660cbc1948062807f376408d8127037a37640938db3007e062a031cdc11b9636f417a890c80c3376408d8ce3127232cc04681271b66018433384c11b350186008893919660ff46e0832b1bb6376409283271b96011462190dd1ab100fe37783788023376408d8ce3127232cc04683151ba602e433180111b96049461686670ca200e40228063075a2512008c9391966376408d8ce3011a0c546e980b90cce1b2c32886630cae04946168039004a0cd419683271b7a370401082f503e20044251803f0292061c0ec806101a62f8a18acdd902360494199832f06520c524a2c6410cae034c5f191591289034e08180d318e1251661681251bb124e60a381211bb124b60d281fb02a5237e0068008813703bc04d42778a82183206ec27701b9235e0468255016d007e103801e91ab334470182531b0921fe2108008887b14fc86b91ff087921b625f84bb14dd1e8619384b28f3f3c6c13882ec8d13404422241d18a2e175c34481d08c97192c4ca45f9879a163c277439f865a0e7a03dc1c900f511ae3588efc850b11ac8c241af852e06bc53c85550ab23f841424443a2460b2c2b982a9236910de15a85ce850303b416740ab840e080443f828111c2110c166879f040e080443f828111c2110c21b80db015622fc2fc82b1115502ae90a82f1059a0d640dc8f03237e235c4698291078646dc46f80ab21d510de103820110fe0a044708443242a0bc416685410f4222fc1ac8f011e06235c02e88d3078614a41a084370dfe1b9c1d8838e8f43081c100887f0502238422182cd11560ac42fc879fa4461e822fcc20705022384100887f0886485400582f1059a234c1df83b110da38fa221c2070f910a0610387c9040e110c45f82b5001a225c1498527040221fc45585a704be440c14081a302f23adc2fc4443840e17b446a88ab08861dcc38288dd0f3e24467cc82ce91ab081c46f800d112e16443af8e83088517e610385f907f23c5c3b88f7301aa003446f8591112d17e610388d30762081c100887f05e2485447083bf0c3a22ac2fc82b9058e39123cfc2a91e5103567c388d501aa1e7c17885a50be61dc475888db1dfa27fa06ac8d5001a244203dc2950352064c10390131f660bac177819901aa01ea488c9111352075c4bc49118f3e0bc42d2858f1222173e146841f0b9d24462d288dd1fea1ee22e7c2110526496c34d858504d6173c26d48d58f3e0bc42d285f30ee62354382898b1d12291246ac00d14851e7e15c82b50576279415488011bba24b2311c5810b36497a2bbc25f0542162478782eb09a2442c35f42f1922226841788a9305421e7c54a89391056038c46a8eb90ed61b144a289510aee188c5484945a0de25145484939952628f44fd893915211e7e1788a931342235475c875f1d062e4c4fd42f193420bc43cf8a94924b2d3c8e542f185e225444928a3d11aa20ac54889451d2627ec9188a8c924b0aa46ee882a8f3f17b43cf8ea514791e7e54882b506ce2352178ca8f0a560804548897b05e21e7c4a2882a8f3f2a447698a8d13f6141c2c184c30f3d0bc65488a8f152627ec15b892505e226824bdc97b15222a3c100829105522a4c28490af0ed61b14311c62313f5) (ReplayFast.packedGroup 6 0xe1c2e584f10a020d541f2801f06f60e4c03691370ad215c419683ec80db01b4057cbfd019609a42108e6a80db01b418f811f065a062c0578caf1b2a094c6b740af97be30a48ab8db880db37346c98c2717b6182422390a4803f118c021800b002a004c29f83870b96007c1fa8123023e140c1d0832b064a300c0c588d5076a01b40fb80ab08de374200fc0430016118c89b85690d5e007c66c402b864a0e7a00ac043002a16c400585b108c63e5c8c98cd90bfa007e04b81050279005600980150a7e010c29085cb069212240d184631ea644dc91c82af0056007c8e680af053e477c49140afa39a099c10382eb0d861b0434387051f663e640ad8ebb128500ae2319137055e010c91c853f1ea600542e580130a420d2424481a323be007c43e887921de1ac411287051221007e4b08635040214ac13381a30bd60bac09f86c31dda1c1c27d81e7075605e4819854e802b010c23180130a7e05547a992390ada0054466888d005603a200ac50d08c6010c0aa92390ada44dc157853f1ea6005429085cb069212240d1801323be013414f825f015e007c17581530d85055600a80430b5e245410380af01d3477c02640af8026097c221813f013f0ac4872401580860d2423180130886477c0268015119a097c14982bd0c5e223200ac53f08c6010c00a91df009a110c29085cb069212240d18013040e097c298801f0bfa18bc4a480698562363200fc01304be118c89b9239055e43944a440158c1615a476040138026005402192150016118c91c85af0b320b3429f8e9b088601a44f989eb1152171400f406988c600540218e9b0026485400592390b5e166403582cd0a7e01a450e8a2d1172081c29281a901d228041de920280d3171c74d801f115e22c445a84210e260f0c455809f23be224a00fc50d0342284410384211b9d0056231801300d6485400a80430012284c0348a1b003e477c4ff40698026127491c401f88423e9422386fd1eca0f7438481e92125005600992390b5e485417c8015033a27d451c8a2f142e261c2e384811cb606041e18a1e802b004c91c85af0b32118c90a8009142628ac4c18e890902161474d84430e9e286c4f885c5078608443a240138086005400989350012260c1358443003d004e00a80130086110c0348937140226140c389f280d301a400584631d36005400980af0842373c3648713015502be49889fb12fa061c4f4406988c6010c13e804b8b62163c00183cd07da01061928412802b003490d89f100860aac00989ff126a232450d88b703f20a5411c401380863e5c8c98015002624d40048983043e09ac00fc32f13e1004e00a80431f2e464c009815908c614fc2e5800b043e089400f8a2d130a22e45b48a24803f007c4208421040227a44578a0f12fa0ddc387401f803e09ac0168dce803f133c6c9801f1c1100568ef80428027056429f80430a42172c1a4848906ba0e1c91185af059605540e0801300d2012c02091b107060eac18691df05fe005411f83e30216088c0a0800913e602bc49b4155808616bc29f85210b960d2424481552201088e1358223062a27c449a832fa46622da18ac0cb07a6167c22a423f924226144c18b3f13010566021853f248616c429085cb069212248c985f90b1e10a40ac8f69047e0052180c68922690be62e8804285071ba43a78e8884833bcc2ec404388c61bec141819d008629fc51a897108c6002430f82671ff22c247c78b1a8087396c120819d050629940218a4305f2296c11682a311950be6231853f05f1010e1a4819d0a7e172c0218463033a0a0c12089f1128e112453680090c3e1d8472442418506067429f85cb052e090418091971e661adc3b58e5b062a0d24197906d00110cbe224804315d10c5618a844d06bd0c5614b8f330d6e1dac830871b11b50c0614183010c4e286a180c4630c3e3e82120c2830c4e25942e5853f033a0a5c49a82b10482254c231822d12ba0be630f8f7684830d2422482410087147c1868ebb00860e0a120c9690b0e090209ec0ff027908961a4800d04490a0e30f827d88c61a3a12ac00d13a508960178eba83f715b400841e3889219720d0c06b0342068c0f941a18902149425f84a90e3a1c94315873906723be20cec2cb0da5061e28583b509ca44d20c0ce890b0a167c3a78745147608444fa41338a16111487b91e0821b145429985c1089a3e6c3b3875f0dba1b9c7418ac11eb63d442f7818103c6156c940404d809a01bc4f08133063501be3fc806f13320a5c08689cb01ca061c39f89a920c21d7c7418eb5033a13f44f1419d80de2c0c4cc4187821a272c226819c821b04344f1806f133201343fc818713823b4490a89b7001224a428481ae830f061c22483c300de266414b89850562085c31885f709ce446a0c3c44900de266414b86b70ed62ce4004410d80de0b744cc406f809a04cc03789290506278c7c0906f20461c841ab849301c60a4415485b1139627844e0810d045a26a2037c06f13c614d415d8ea513c21fe40c389cb0892137c3b88f730e36228a0c3cf190ee23dcc0c3819d8e7e26a20c3c44d20c20a4421f406f82663c4402689e10ff20d6416580e31396228c00b84490e96118c4db405b84020042026c8a30012187412a81a10a1a06744cc8187139604cc037854109260b247db91bf06720134143856f0ae6))) (q (q (ReplayFast.packedGroup 6 0x167c4a683790be5048e4a48047127e010c4918e8910fa1d54383804b03ce251a069c4490609010e023893f12820f0c4a4859f01a6252c2c081230892049c89484b9129a39e44a1850f1de224f402187de81a7011c49f894923be24ec3898946808f251c00681e91296011c4a6887d128e081c4a481e312463f244a1851d01a6107c4b783f7020a03fc00f84610221034e0f4894b008e253443e8947124625247e48943053e09ac2c282070a1a16c47ba813f0a72058425c80530eaa1d6438386c5257a0bac8f5893c813330fc4954047808e251c4a485ed0d1a1dd43838fdf128607a4950894a808f251c023894901321dd4943409983d2252c2c783cd129212fc1fc8eab09ee1c1c2d190e1227224ec24a894308523ec2023c93d1292251c0f4894b0b920fe409f91ed0b66114429d83211e7e12e494387750e0e43841e6858f1276121c88a852106923b7c04c80d309da044402341e9928e14244a485810ba20f340f48941089217543b387650ebe13dc38387051d064a1c4a6821f127a010c22e81f7149a08ba10fc4490b02126c1288671032907de2d8804308ba29341cd41e9879a25244a3858103d224ec92a8ebf129a24f42cd92870eea1dcc38387051fbe3fac4a141e99292251c816844d076a1d9c3af812d1d0604fc2d98451127a1a344a685390aa1079e103850d02aa24f20f1c2070021076e28482a121d5074674f8a18839b1c1c0f241c3838601320e2c2a7202d061e293818681af160c2cd82b5052608441358365051a466c16090fb02fa035c35e816505d6020473b417f853a06a40e8417d84220ad41499201072d05360ad8fb2829719cc21941278892160433e41159f4a3efc74440d981ae418a05ac0b504c2161444782610a2a113481687650d4a1c1432c8421039901062298040816b02d408a874f22ee3a2425c80d9105504567b98eb90f91036605a87e1022a036404380b50fc220c40a588390a82187c92340d9816a0a843f0817d0eca1c148bb8e89097220ac06c8831097e20ca06cc2610a7a05e406c40b5a05a1d94382865908421d7c226820f0b4209842c280b5024e21340ed83c116c9049e81687650e0a1964210844d041e098452087cc816b40b43b2870522ee12e4226820f04c20f340f18127204e02d45208fc10fa502d681687650e0a45dc25c9027054214542c2885f016a16c479c8864816b40b43b2870522ee12e4813885f0542196420f82610ebe3a0c352844d01b212945cf886508ba452420b82af016a1c32093c44d041e098428a81e3054204bc81687650d36161411a84990e0a45dc3b386dd0b8208a40f3883f06762b048b483df0f16217c24090570a5e4794093808b05ee071401a814d02fe18920f3d02d0eca1c148bb84b904c2113409381790a7a1f9c8c487e483c70f340edc593205a1d943828659083e113428a820f04c20a8484a812e839b083c15082b7025e060e83c870c82fb0a848364127854203662c2820f07f216842ec87650d361a9411b907904b500be4078093102200bc402845d027100be04988110c4e201c1fc859f08421c4c0058801069214848c9802f10123fb417f881f07dd00be1a4853f0b963aec350802e81271e0c3c2853f0b82203c04988050b62117409380d910160c8409e901c8127049c40785810a1217043c187850a7e17543b3809301b205f440587dd216e16bc157892d0f89024e40785810a1217543b4862d0ebe3d943b2870507ba167c1c38457100e3e4421081e3095a12bc25f84790b76024c1a28f1b030505f640785c10f061e1429f80d9101642dc15782c90ffe0a0c0be41c18846050c23c41278892049c22b880682fb00343f54127889a11244008ffd100d03662c085090baa1d9438287670e0e13dc2408525097e1c443dd859d238247bc0e081270a92036419c917f0e2e18f40ed814d02f9070629284bf039a44442a441a185660ac449741858a0e29d20b5c52103090406088810082970ae42bb825f041e169c15085890a5a3d043da92590f2e1dcc34d86a5213608dc77d8197029605aa0cec3c30801061e78f873516a506062f6861c82b303bc8a141558a524ac20a8cffb079e18640018f5680830f3c0a88fc519b201041f741539cb20ca472f413d866e409a094c9730021048e49f89411ef224ea08fc26704be0132025c01500260e04091804b008614842c788c90a7e118c00a811f052200241a4835d0026172c8ef8129027a23dc52d8c3305623bf48cd86b1206a2b5209ec009027a299448089c91dfa4044744413d87861714004813d16d6265c450872f005e160c75d89ce8253485409485f8827b10841e1865916d6411a091c4430085047e02591930085012e0098463002a0024133804b1b2d02be155804c80d71604210806a807700ec3b2406ba47a3e6a025c04b08c60b340358bae809723242318015002619143648447009501b6321895c80970e04706401588c6010c00a802b80963b4200fc00305ad0056231853f005601b4208801f24460b34005801505f6373c6e3846f1ba901b6015801f2446118c005812307e900ae00f83350f41007e29f801f059a236200fc00b08c614fc00f802b015e0e9403683f4815f002c2318e9b002a02bc231800b1b9e14fc231800b003e00ac18f8327075201b60918061226d007e021800b08c63a6c00a80130a7e) (ReplayFast.packedGroup 6 0x2fe0e889fd04fa02fa0e8c8090e7e0b7450c40bf90123e6c3af8e831eca02fc50281f31432074489683c1141e0d8c22f8135144109f62c08a2483e702fc4648a04817f02fc08641eb84d646e47444195a1aa3f3a06cc8691c2101de28483410a5206541d881550f660e3c23b847b033e01dc06c41018202450a0ddc7650ee63fc2024c1bb009207ac0f941c383861d42134c897134e3d74154898b239a25e210fc349043d094e0a7910084a316040939125097239e439341f18b4a0f0c783875f0bb6134426b8fd283c30ab4366807883bb171c27941718b4e3cea036c0cb00d9024e0098092805f004c017413d89c610d209ac13d221904962e385f481bf392c4418e10819b05c40ee40bd998a094c6c1409d817a030c1ec809d09dd01e603c878903e201e47198135197e0ff4066407980f238ea043c1e1215901e603c808718fe04d465f8b9904c6379203cc079026a32fc043866118fd01e61998e2f010634ac1998e2f00f2051c0928c38819b021c63f813520f232fa043cf8504fa033409a8cbf011a021c71780df010e38bc09a8cbf06ea07c61938e26819b021c71780cd01bf0ccc71940cd8cc604d465f80cd051a389433586d50cf602340438e2f066a0c9c71e8e2707fa07c418184bd084d021e71c8f85010e30e406f859504a1037e159808718720e2c1344087856604d465f828319da02341d58f851c7238ec092810307ce2fcc712837f0066453c31f866d01be10ac7ae808685670eac3c4428d87ce0cb43c4428381ee3e1213ec0f719d909a61948e2684a3040c5f941518412081c0a841359c76422469582511ed6387c09a8b3084a338cc2388e38847f147c1868e79066a3dba117c48108fe08bc36784ca845f120c240831683e30dd485c83fd03e1089e1a083c31209088e2308e60818f0cec294850b0dba1b9c383871706e23d6c0638154843f150c24441e98a4a43e20f3c585056a09ac7d141d3856a06a414a9266836f05540b1c7350b8a0d0430041538c3604a20a8ce7b0c650486294890a821f0aa44a782cb1d4d02c66ce86031b4901ae0c1811a80830aa42bc8fb680470c941988fe4800b043c011800506ba02c446383bf024216bc90b882302a2397c210806b008229520a8c00500460d7405888c7077e04842d7921703d1048609f8121001229745288e910e3e396425c886d064a3eb2090c12113d2099c7014121827e108472f815300160c4c52740b18096008c0358627103501ae41188210e262062011c005242a04e44104005800a008c90a88208047001401184631041008e0028a4f000a296c035870b1e5e3e94011406b800a002421083ad08ee111c011c04114c90016020800514ce23340f38a5d1f4a1bfc411870708c6084c52840058082001400680b10e26263c90a87ec800b001403585fb0046230c38988c514f61f1a011d2150f8d0016114826b0b0a17b40ec8207053e3f240118121213e1ce439b87410d361c1434186c5231616e40298e8f05e60bac2af8425028a046c11a82c502c6001435c412180d6187c2fd8541097212fc09f816114ae485422980a080473f2414f820704d61614114806b0c3e0ed428585fb0a8207642108e891eea1d543ab813f0d0e1c1c0a8862d255e153c23e84e1097213240a181d302c212cc0118a4b072a0e74617410f8c3e01aa058ca65001a2642035c35d036e02c410f8753059a45bc111845b0ad201ac11381211756231c1df810e844f1bbc09f845b06ba089c4638a4f0eba2992113c35d076a0efc1688d40843f087c412804125a23a4c11780b1036e0c6c7ae8505052220742cf8251047e089c46242518b0625dc4c68997112a14a413384c3040e43e211fc23f1152191c4f8423f8786171423f8d2f0d2e34c43e3422f816206dc21e92d11d260fe47ae8291045e17141e18fa50e261bf43a4880c845f23145308991044f182424b8a64816302c452888230447118c3a940b1870e0104058421f8ba2010403541f78b0210847f140b194a2299c0db83f90e6604fc2d78ff922de119a035c06b150606dc5338ead0e021da4225908520c101ae058806b1ef206da035c1b714d201ac4f541b783ee06dc7ae80b083ef07dc7cf8edd242a06dc05882ab0143044405085f883ef27a452e804114aa111c1338e10836f06dc52e81e7a42a208a0dbc1b7242a3b7476885810a2a17441ae844d205a1d9c3b2875f0dba1c147b287ff016a206c40b904b0fda3a7c2b39168836f20642268753059a118c3778a49027e094452d406f8b12160446f806e816302c40258824816301040588a6882a3142c383855108d24782058ca830162297c90a882481630d741d18a53088e1be2020c35d1cb601040a888250b1e02c405988f28163114c0f385fb0c06172c2c783cf090e396c2a081f70162089c3ce81b703dd07de1e783f103d3002c41041e78b1e0f3c2f3843b01fe425a0a8c6271cb6079c0a883bf118e20341c08e0283cf396c41240998a5e47940d183508083010472d88228083189c72d88171cb6189c04c81e7083e010440c41e78b023f8a04cc58108423f8c40b4043808e24fc4a48421008625340f389230b0a02620f3c047127e010c4a689490842079c4a585810131079e2cb918f0087010c72d87de824716048878ff68087010c09187de80872524023893f0086248c744874d1d06)) (q (ReplayFast.packedGroup 6 0x9e752807d02ee009c0b4847f1d4e0a4474c80dd0452006413580610d0a059c2898b890e3206a425c869d0d0e0754501825906d6148c25a814f1ac105de06e82290032163c74c8ea7052205a40bb8027146105de23f826b0b0a167425e8fc1048e04943aa874f11c20f0c75586990a2223f47e7823705fe02945a241699d4a15aa030c59904d62e2438c869f05fe1d645c2806082af08a40e541518b3e0f0c20d40dd80f6039406e4117921e17e2075c59d03d101ee03d81171d2600440758837040e054208bc07b04d603ac001811702a20a7c1038fc91b1600bc15491cd1039054603a858f04d6161411482cf0f8a130c2d08f99032a1d3c17f83ed1fd20f0400c85c5207d045e03d80eb0006163c135851d1e8a03b41488117040e1f1c3bd877d0f8a13a481a86b10d821b6c39c91e70c620bb426c84e109ce050c0a887c9047e39e496387ca82a3082c1da815102ad045e6ca8d9308e2051c67f40eb8b1e1f54406829f01d614747a2903508d62082075c20f0faa0a7c135886102ce091c5c488670d2e14e42d791071d6a356c77e82a91041039e353801080f73a94075802380460d9403d8ea5022e1474073411784d608a440e816705a630840bb8d5c81cf01ec0118365053e3a942c6826b0ffe308481a824c80f7008c1b28ea50f8d008e073807b1d4e0aa4610802280f701ec073c0e71e8a03ae41380271025039e3ed88650d5a3a94413407b8b360b9c170814504d6161483287730d361c1422284b9033e01ec782815b046a3c5411d821512da3d143c3407b8b360b8483287730e0a3a1c20f8e890eea3aac2c78ea700f60aa440e87c710323f64489402384d6166c0a482d08033035c17b81e71d4a0aa400c86031eb9006630482a902d20aa42f285ff0bf60a1c4b3826d237e3edc0dc828301d6039c2bd81ef022e2d747a380191d1a008c17e426d8c1218ec3648d8d056e201a0f3cea50c120aa46f08f67053e18ec48082cf120609b445840d781ae079c17d82990422182450e8b890dea3bf217dc0d703ce466c7e482b11435079e06b8aeb10aa09ac919896303ce437c35887051d122b3c90a836715d9079e158802e81af0b3c48182fb120e1e4c3c880d70986079a17dc901226218ec3e79215009623c476688e485f302ac00842f794ce26445308a651f92231216dc6c9002107a625f81e885af466401785b513e505ae0e4816b01a905b615a87ec81931f0c06487c681c3160c2c289ce80cf05b40e7404f81c2019c02742d18e5a17ca11cc5a9113d04b606c85810a12174411c885d10260b442ea87670ed218b416b883905b6209c30a83b5025a21ac17b845123fa214a17bc839076a21241df8529172e3d2c3ed42db81b2160428485d50eca1c142e8918b20960df405a84210ffa087442942d781b20b5c40942d19026036416882d7804e431441342d1889a20e211cc5270f1a03642c085091ee208e461092590f8d08e606c85270b0208e43d192590f9d08e629385810a12405c148912a81b301a443980d910ea08e4284806f05b6175211cc449089a216441a8e7d218a036c171882281b300340348873009a187c1508079106e08e44348e0b01b2112423888591a3e03ec73e4239977220d416883b500d2187c34788730b120a842c8800f0ebe14a47b2884505ae3ab422b885880d31f5c103800d009a01a4411880f10d2027a034c7d7001a013414f820700d220d4154873b04722162034c7d700d2477c103804d09ea365a034c58f23be1f5c1038f97099a42041548823009a203c27a806885b71d7c7418c47101d0b5e4228ed110a10b46006804c858b3b9c58942bb80da0042159c2970b02171c26a8ecf215d0a962949260851b001402142838a823c0213ec3c3204105a60b48d1505b60b846c5426d8b06168486740398b2e00e212dcc210a82001a10fd193131507962e18447067a1fdc3fa87c30a4e07940d491da83e70eb471541df82aa379c95e41db91a2267453985751d561d548c489f683a31a9412d41218a160cec09040bb8d0e3aac23f81a90532244c8128f6303aa15141b092a4815b148410f405d876a2422017ca23005e289c02e8808805f00bc05d8a29015a27f429081d1141e118422991df07ee0aa405041d1815a27f451280bb14520fe4210800b23be0b3c4c0820704d6364a056ca25005e02ec514880908b6118450c8713141d017601780bb145211845078013140a116c50c83c303b609f2017c0bb145207cc51381d1005e28141d889330a560b3c93087350d162024512828313da44c413680ad052a260402e81790556077a141c0bb12ce28a20e8c1d1101109f6006898083a302ec5148a25242e48542d78a0f001610840e841f3817628a4804868e83a3289451084cf097e39b205dc0bf059e003405d89ed039205ac4fe40bf801a02ec4f68981144e02fc8b140bb8bda260405d8a2705520b3c14f80f98c3a01e205fc75f1d0602fc502927d0b36289205fce83101229dc15a89ed05763c0c49940bb817e27b40e880bb143203bc07c40bb8892202405d82af09be1dc47b9871b059d02ee05f89ed01c611240e8920f037a0b3c4c08eb9054a1d7c0f88e83141e0d8c51080bb2265074650281d114321c9c74541d1940a02fc4f685ed01de09f40e889fd0e7e0a120e8c44d1f364a2c3af8a0f1d063d4415783231011) (ReplayFast.packedGroup 6 0x6ac0d3826504c6020c12e86330c8219d402a806680fb00bc8cc825500b301642f6807d052a03e203ec2070a4e17b40179199188e1dd4383800d13264abc2f489a480b3149c148807d00b200bc8cc928f13a60aa44c94059855602fc62387790d8a1dc475887750d0e01f415582a70f6e0164538407d80fa0a440178035840e143429385c3169a2d7c62385a7057209943ba87731fce1a1c38386a50aaa156474791b324c2097403f8f55006a301c72340818c662ea40e7407d80fa044c153807d052202fc7659199009901f60d281a90346149c154804300fa498439a8e83173e00ba03ec5c907620ed452580ad147d01ae017805184be027a024c3cf0c32425a01fc0290011009e90a856d1ba9007630e8e728007009c03d896704d6000c013807b003a232c01f8461242a010c0fc8d96807f009c03d804b00060074527822914b63a243aa874f0e9a3aac79786eb007e396c532403fa1263e94763830f148604fc25985390b5e12e425b80a320a90076013807b009609ac0018585045200fc4608049059e014425388c31f9a3a2409f87550a7216bc2a8801d117d01462309215008608046cb4049804e01ec0258003007e23041d8852904d6130c7ef8ecd167a1ce446182ff0e0a014c20f8116807f009c03d804b04d6000c2c2829f040e14347e480eb027e012401f8a5714963a2487b8154807f01ec013800304d60a7c2c282070a1a03ac09f803f009316bc29c8207242a422c02182af0c5100fe01380030b0a081c135850d01d604fc29c82290b5e058425c807b0096002c01f8a490842364a01fc585040e09ac2868529235e43e42cf89e8805320dc0144003800606a4013807b04d648cc01f8049242a422c15790ef203e1ac410385e31269012603d8027007e16bc2e380030352012c135923300d6108472d807d059a09dc29c8299070a01241038081020e11c46da8b3705620142040c1411b6a0ac45094049883e17246ca8d8b08e2178467f8049020a046203ec95d00da256c4aa850d16a214a48e1815480d7009c01f8fdb00f6009c001826b246608442e3858516c6396c0358d930d92054431b406b804e01ec001826b1cb62d8c1668deb056201441038d9280a308442e3858514360544509403f807e09ac0018299035208442c2806b040e14348e680eb14223a240f587550e9e05043438eb10d3246cc13f823700a2036c052810a80d700fc035859d0b3e2b6a035c03f004e01ec001804b0352171c0358e89088a2b6c55b84b9097a396c240852f15aa2b447d68e7905fe0bc435584470dbd01ae01f826b0006009c03d804b053206a410885850e9e1d3475886990dd63bf413f82371732036c27e8a1308423e0c2038aef06262aea01fc26b000648cc03d8027242a49e4230804b0052107c41b896b12ae25942ce824702ea25a44a98025804a03b2014c117064a15f2012ce79061a0cdc1f78335061100761298eba8007009c00185a10b3e48bc89888b68007000c135858522620c045c783eb22c248a489a81fd03fe12e40ad80cf0d623c141678795083a022c31c4003852609ac108802700f616142e8806b1d0e1d543a7874d0eae1d6475886990dd618b43628237046a000c04080dd0ac2022c1e183c5024a00a400e8407004a2e64158811a80533fcc179847d032e0ecc1d6820d089e1aec34a401d8052007437386dd052608442e380cf028a460431c86550cb6197c0b2815d0c421aec01f8343036a09fc04390a300fa0eb41c4851b0e2d01f623b838f089e13441b7400385261614108826b00d63a1c3a78699046a056c11b80a50eae18b43a686eb0eaa1c1c013807b012a000c1fc800b00fa0b3c912832501ba022c1e183c5022a101c014811b024a0ec423e82e10a9d04960258e5b11c9046e108826b0b0a0a4c743874f0d3208dc00e87590d8a3ac413d90ef05da42b40da81b3242104561ff8dfc81bb10e420182b1173101f6013807b0422171c114848f02620f0c72d80188007009c03d804b00060b3c7ef883700f9000e04a802700f6012c00188e31d7604cc178400388c21a3c001896e812b12e42618f05059d01ae135802700f616141148421010201ac34f8759088a47bc25c84c3059e3c140a791cf11ea4854444406b80f6009c2108081084a107c025829304d608442c28237046a0074052907900d611143aa874f0dce1c1c758807d07624af4294854f09b2134c26b8197041609fc092838d012a4552040c8f7242a222a03ec96f11c501ae0ad8421084a12e40cd8f05059e130c03e806b0d821a94551922e80fb0ac4917406b85da0bac0a287951ced009e2c280270b3609ac035821105260d9415a817d058243ec26d815b0d2e1af43a6823705d611140458081033e12e48c08f050cb61a441b3820d1f3a0b3a035c06b1d4a009c13585850e8622a45c98c3f02921dcc20f84a70b1e1a6c909901a80d73a94013826b01ba161403e811500d627ac4f389ed068214cc346840d0eea12e436e8e791f5a279417f84470a324032035c585041e0ae461f8b9308421dcc34d86a500d5045603e829f004e09ac2cd8115041e0ae45c982d10ee60814101869b0d4a046c3308aa2822b09ac06e807b13d627b411f89e5088e0454706845f13d101f60138fc913e20a7c2a98d3080c30bfc32487a4804f4a8475281571d4a08a401381db1501)))) (q (q (ReplayFast.packedGroup 6 0x23ac1a0852900d61b9439c838d030a4af41878ee5122901ae2ee88b880af000c004820700ae01ac5374057800600241038075045211fc02b83c30b8a294415287390bba27ca046c47f040e08a402bc1a90e1e06dc02b406980060024154919311ba02ac54583bf053e368200dc00b0006002400c804100ea0f0c7d28447076a0d6c37f86d702860514383801b015a487c0258069021e0a32034c075076a1c1c90f86e7088e0cf42e2829300d2031c29480bf027901a655f80bb11d5010600180090b1a3d140208fa5067a111c28583b50dfe1ca436e86870e0e14ac29480ad06da0a3402582ff05261dbc47540419e8a000c004802511ba02ac52280511401008602580688017002c46f804c80170084000800b084200640208fa5088e1bf43818f650e0a1adc3848ff30282014c04682a91142265c77e8982811b03b4070904b1305014e15580b31efd0106005842100320f0c4d382ab1e3a3a9c54f847f0b0620cc90d8a43245627fa005c42100320fe438980ab001a26b4134800b0082180c6e74041801a1fbc00688970a1a012c4a78763077e267c4c582a5171a06a40b14021804a477c00080190042275407489cf08420b3c1fc82070016023439c83dd0e0a424c187808f03860104029408f89660cc419a91931fba122a046c2cf040e01d40aa89b300961fd2020c11f005d00868ef852106ba006401080e90b3e10847548ecd1fda1d543a682ff0e0e1bac84982f500820c5c368867b074d01062c181851eea0eac7b788988043477c02691df000200640108ea5110e2672010d1df1142477c010804b0fed008628983c308fe10842c191df0a4217144da83411e92275c29c80210eb6249c4c1922b0082265a010c4210b3e1bc43aa8679080100660028021003214848ef8081138e227407489c9040e167c2108ea91d9a130c7f6875513620bfc38385471edd02068ef80ae80330084002808104520062042c6870e0e3d8c27092ae810300840028081138e22744d1804d1392081c75484c30eaa1c1c84f408181660aac08e402180420204042800512060024103805114390216040851d07ca0132040c0030042147400283e5113a27248e6897e804302047a28003000a3c744c8400180420002040c0051e8a299a010c51d03020c6a000c5ed234a029c026842100023a540404001814e013421085a51f0e021461f808d0786000474f87010041023621085a5010a30fc002897e810b15642c182cf13260ad40d485f31d664462000c3f901aa029c7c3804d12c200043798021811a41c2000c3c3084216948498403080a02342f990710eea1dcc3bc862d1d561a1c38286c51f2216ec3cf802104de023c23e80850001023e76185f2811b0ad44bb40019ef6000405b86671dd236b43c7925d0f350006000808d07d20eea010c27104de170c0a282e505be0ba42f987730192199c05b8021011e0f84117874681933ba46d6801b039e1e3a05fc3b1071e0e340ef90b2814f16942e180050452029c1498211056a496c2f987711d621ee4167876d0786035a053c5ed017e3a941e1800314de05cc4f94089811227bc05340bf845202be00280188107214400187f2810300d4167407b800623e2038c98d0006294202ec98f00062972002c00501ca10ec02e861c80cf26740018a8480bb396c002402d805a000c2b64023935e000c55c400780ba234c1d888da800b001403380af0e76001c3f887810efe1f0c3f687f703520a542e385290762081c930850d0e6e1d04758868324d61b14809827923660cec19f834305de086c10c92071ddd001e003806705564b448ef83bf0462051c452860300e1001e75382ab0106019c75382ab000e1cec0028f510ee23ac401187c30fda074c80987ef01b60a12011c0030fae437c41140079092211401187f0800b001c00282ab015a01ec3f682b10fd5012600189f2800f0aa4002c0490b2e42048d28f1d0e76019c118800709d2020400288148103171c15881a9101a00bc407880302422002024c04901da019c39d80af01021fc43fa84530fe61fdc766804c815f000c056c0690011020e3fe800310e9012645282a900920abc610825b249d012615784f9009215a42ef86131f5203bc61040678c4e2324033808311921cec051c00d1041025600688ca8107232404a8083013f00343ea4083812a232404187c2812b189c4648ebf010602540b5800d0ff90256464829510e219fc40640838106022e001800880cf019c08040839192000c034407f8c3a0042033c8c90e7601fc033808182da1ff2033c00300cd01fe03f8ea70522036c75f873b0006020447c891d119a16947fa8fb48103000c464887500063afc464873b1046000c0b5800880ff4694026858f11921cec03f80c9114d01fe8d2804d01b6232439d87fd20ca1dc475890130fd901f60d08043056e279a033c2bf10e901561548055006a081c86682d7040e43340574037840e433428685270352064c0c381c9214243b48819195006e1314175827305dd015615482b9056a0aac4bb800305ad00d602a82070a4e00bc8cc8c470b4e0ae43ba87730ee21a1c38386a51ee649841db807d054640c401a8b391d1e2d7c2ac81a706d20994131825d01010156017807d040e169c15c8527188e1dd438392610ef21b143b986a50d0e46641519031006a3a3c5af82ef0ab2) (q (ReplayFast.packedGroup 6 0xa407180290096016c2fd8607004616bc2d8857320ce0a240388083084201ac1948e0a81070a9c0644071a436029a035cdf31bfe0adc05640298ad20274038805b0bf6181c01185af0ae6033476a8245014e2dcc5b8806b0156108413e802880e3016c2fd86070ae640dc07780a720ce02846f9405b811e018c06b4027841e3ae4467876520f20742011c5b101ea16c407b80270b6203dc0388585010616bc02d802323ae016207bc5b101da16c42b98fb720ce0a9c14883770c1e03bc07181c7020203dc40241018bb2175c22488f081ef183c3b2869b0fe6212c06e844920f232da07ad23f01db023c15d40eb88920f0c74086fd07ba049c8498ec70ce103a657a890701c3023c0f140dd841e47e206bc0930021035601f821700ad009601b802500b2014c39980348003000416240b5800202d2067c00102a5018e0008062819300041c840c780021b3205dc001044102de0009068815f000487140ad80022562055c00110b5029e00091ac814300043f4409380023e3a047c0010c3d023600087bc8117000451740858002287a041c001142d02060008a5280ff0004423407b800226e203ac001102101c60008ae480d70004439406980022772033c00110ed01960008a0c80c3000451c405d800221ba02dc00115b901660008ae080af000451a405580022bfa029c001158d01260008970808b0004566404180022c4a01fc00114fd00de0008af2806b0004584403180021efa016c001055900ae0008986805300043fd40278002270a012c0011559008e00088fa803f0004476401d80021f6200dc001123100661ed81bd037e3e24147400f8002186a003c0070f8a003c457801924f222c200cc7c5000222f445d8449001e22bc1e688b90b02166c0dd8705003222b47458f350e4e3fac455401980020f3445d845f026a22d41b187711e163dcc4559001047e0b3a007c001117a22ec00c87c5001e22f200cc8b10892245c45c4007800222ec45b8093000d003e072800f24de22b2007c001117614cc7c987750eee1b74373862d079e1cfc455844d021a14548b491091eb62b042bf83110039001e45680070f89002e0068004800f003400088bb000e113422488ab0e7e22c2003c0011176224c2c485090baa1d9c38381550402001c150922f0e622d0c4584007800221ec29588bb000e080430d800d11261624150800f0762024c4564007916e016c43d400580020782001c0010c360112000c00123be006c005808b1141000600d800b0002001446d40018036000400c800b08ba012c00480031142165c05983cd168a0c9425840058036000400c800b000a24040038447003e0efc111401f8036002c3ea401b8016001400d80030046240c46e8447003e1f5a011c5210036000c000801923263e5c1548029007d007e000801908c2009a00dc00b001a000400c858f106e006c7eb889905fe0ec4294801f01d20c3459e82ce803f002c00680010032006c44c85290762001444e858f106e3f5c17f83cd1eae225c1df84471cc201342308111167a03fc14040018016000447b801f0002002c03d401f801a226a00cd1a5003e00640058023004a1b8445c40258016006400f8023009a0a4c10882b500021dcc3b8869b0d4a3ac47da90ef09c222e408f879700ca116483c81ed046608dc334858b031d008e00181d71125007e0058ea5119a000c8d288948033002c8d288a700062472005c01f234a006400f800b0043081c03f400b8016022c443804c80174694005401f8002163c0108023079a0c74000802100460f342c78025005a14848c982a9005600a441b82070db2007a016c3cd0b1e00b4018802b106e3f5c4b786d901ee0fdc19284eb24320c2c08840318b62163c154828b01ea20dc00480030fed00b6018845d0096006c0158f7d095600b46cb40318b62163c002803105520a2c07a841f106e002440684ab000616844d389b502ea2722018c3bf005620dc103848a805700240018996805316c42c780050b92118408885ff09d9009601080010046163c0028f5f0456118405040238046017408780828047003405982ab123e296a010c0010042008c04191df028e014a011c2950352012c01480230056081c2868031004a00d423f81b7000a02044dd4035937a000c56b40318056143402580230a52081c0d485c705e20efc19d8213075e1cdc5ab862a8057002400189be805300148ef800d05560bc41df8ad1156e111c0f940218b1e0f3418e8275000a00a405080290042000c09c87f6805300840019215005a439c4c18461005100860568461007d006e22e802a803317b48d280190002006a00ec03100c1006e2f68ea5000a18740048f971d26000c13489bf1392265c22381d303ca007422f89b4803300040068f870a4e001400d80191322263c1038021067a4abc22381cc80433e1c2c7898b043e10a47eb830d00a9006600c8295056a00dc02c40198352149c14a8f1f030e1a0425c80188037149c14f801b03523c7c15a8187232a1a0425c80190069006e7c39199009100660a68f0480173a9403340018016000400c801b254200847d286ff000624740048b05053e081c04240218002002c00d80031d322aca00dc0190016000c004801b0042000c004804100ea08a40348057076201c455f808d11d5015e001800900ea0f0c2e28057059e) (ReplayFast.packedGroup 6 0x6a000c001055e016401f802507f201042e585b10096118490a80530092015c06a8f330d661ac4352803500d200c40598c7b16662a8c00440358082016401f8057004a4854024825f057a02bc01a4031804a0f3477680490a6e015401b834100020abc2e2808d006201a411e80390036024c6aa8c6d0be23a846cb80a90332034402f86328083010402c803f00ae19fc00d400180ba002402c8025011e4934000405980ba009402b805908c2010400782b9013241cc163806904be37ca04cc02500b211840014059804a015c02c800f0596485402480930861016601280570696010415c8e4f058e000a02ac05d24f2009602b809d004a017402a80410026023c8b740558bda000c01281b900ba0b1c02c80550bda16b400782b90be6393c3b984650d4a0f5c0bc8efb1f7a01a202ac02500ba03cc04d85ed0005009601280010011009602e805910fe023c72d80250dde0b3406b402580ba012c0298037068201641e1803f0b8e03542d68035004a120422083130b9a01240ce84b90a820b3437886ed1cf202643a2849100a902b6009872080cf17b402680668153195c33a80a88157013483640a181c6026e16381bd01e2026a045c08b000d01fe047801080cf01fc033409f809a01e203fc07f013b023c06b407f81420174031c00d011e0012015c07f013a210c017883b0056212404f846d16c23ff422688288057210c055802a805f210c04e802f00fe02b405c84531ffa018c41482310fc6113424240b980fe210c056842b025902b61e6802f013e004c056848d0fe102b604f80ab908600bc03f88030b7e1f8c050c2c90a8200a204fc843013a01fc41e844902561d7c7418849188e200a04ec07f0b022112017c02f102e02741588802813b027442488170142027c3f840a187f201fc026858904221ba4351884504d6028441e80870d3e200c0c18236814301fc2298ffd228620a406d844d1c29027e03f8803001a01ac422409d902e01fc16e883d05c6036c73e882921b2200a04bc04d00c20b743b88722812b01340308242812314e4014408b856e0ae444840878e061dac06940858026023c3904073811e03b421081fa80331f5c2c0804d0faa46343b28705010e1f2403987cd010a1f6c00c85cb04a23aa43e582cf0a7e0892043c0730f9a02143ed801900ef01341164073810e1f5403980850fb600643be877b009a11242ed87670eca1d7c3b4876b0dce1c1c3828f650c5a1b1404587cb068243ac29483b102aa01dc21985570aba487c105879f017d022e04280b70fb501ce2748073010f14243ea4073810a1f6c00c82af089245243e585b10efa01348758073078215742b283cb0e161d3c24687c3010e0b3c045847908f60ecc3eb844504d610942638639025d022e04287db055e45243e580190892013487585570aca16c41e0848d0f860d042ed875f1eca10cc04382cf0eca1a6c3be814505be04bc11a81650079021e15780850fb600648a487cb0682112402685db0ebe3d9421980db037a16c487583c1091a1f0c3b2869b00e61b8c2ab85bd000e00a43e480dd056e148c7ad8087060d021602680850f92145404887cf1e6a112c3e585db01161d7c3e98e8311663d02042c0850f9608fc04a408b8116409c25c87d504961f5a04ac04d059e3d0c3af8e831726001a042c5ed009a021412787ce811702443e787cd009a022a048c5ed0109022e22481f0810b1f6c00388b3010a1f0c14d87c70b12169c86287c90a2a11348244085905e03bc16a4019810a022c04a8007003201343e3809107aa3e9c3e4844d20c21d7c75a873d23cd024600c87c70122001a04ac019013e00142ff8603005102463e683fb0fad00660e287c301de006400387c10b7e1f52045ce5b010b1f3c042808f05b60014009916e810b001c04288c5120625d41fd888511e248543e74085809a0a9c041c08f00f101d604780e6809b01344e28074809b0a8415187c3054201d41518083113a112402682911bba21e40038267056e02141658dec810b003c708408380ea0a4480b4075a0fa0a8c14b809480e711247978f730e2a3a02038c2971e6606bc12086b50e02174a035c26707f601aa036c013011e494200cc2c9003101ae86d85a10b020a5c15882170c2e0f1c15986a30d7e2a8c12b82ed05d6024405c814508e2064433482410d2501867978f7301a500be422807f100620ec1fd88168053023c014402b801a1fc2014c60d0ae616c400986ef0052030c6f98cc510d202cc6418189017a2e62014c00509d2030c05981470312092433b80cd02b6203c3ff80750b0205fa011c06d01261b2411686c6802700a4003802b0046108403085170b620a8c017801310c500be011842100c216c45058b43143a0d64431402b800e008c2d7859900d60d64025921b005e0184045808500ca00ac76390871d0d00be0178a1d12fe01cc4ca406b8b5e01d4407880b0b023dd4406402f8a2e11240358a0b140e192c7bc84b9097a27e473c802e80d70f0c11c8ef10b0228b2014c02900d6051c0478d4a80d700a400bc2cb01c6023c00b405b811e07ea014c5b10ae215a40148097212d00a602d85fb0c0e00a42d780df019a1134224818b054e17ec30285730b9606e483380ff01f6038c0778b250c124aec1b9882c80b717ec30385af0b6215cc7db8287051203140c680cc8053))) (q (q (ReplayFast.packedGroup 6 0x162400681e31139008600e8019003603a4026918d0ebe3a0c62380190c3a078c003401b8036013428484490bb61d7c74180190c3a00840f18007188e3c0c477402180321874005400f801e010a00cc00d001200b400c401d8e7e00841da801c8043396c30e873f01ca008485583531cc50086226801c8037112400d800d018e2ce43b38707005a03e400585090042001400a80231686032c0aa402380fa22040584021801a006c01680c70892001407c84611c69006e224801a803b0004009861d05f1006e004861d0006033c32981fa8027004c0004019811e027a009c00900c50016000801300320014004801b0ffa162402685910eca1a6c409909b02b61c1443a918910ca3aec05a401b802601342848527213a0362002c08f000a006600d80190145006e00482a70052004a00cc001002f09d40314013803a0384000400f8012000c0048001009a003c448808b0c46016a007c00100420026042807506b2002404282cb001e0a4400b802300fd00260428008802314241d88c088013023c004800101ae07ec03f858102561d943b487050c5a103c076834b01cd0026000808f015a002405d807e80130d348b2806d011e02b40049014801f020c03380e3011e41aa004c00100b603b406b80110a1216044409125079e0b6a000c01300320024029804b006e000400d8017001e27c40d78a08801f004c00c80090096005c00d8053006e00040078a4f009a2f74799400f8026006400480170036014c01b8001009a06bc3d487a7001d005e23080168037118490a80370002222c49a804d010e1adc77e8017008d003e00080370682112487585db07960f243b3875f23c63d940d681b10295002600980190012003c017801b0732004c00c800f001200bc00d89df000200dc2248025146e196420f8261041e16041fc8053123617545208027119e1d9c01f8b0102f2029436e85931e9e033c17f83d722d22b2200dc001079a00dc015801b089202aa00dc7650ebe1c14741927d00021604161836309a213740188a090cb2107c00d402b80561d7c74182c306c623fc26e803188be04d2015c03700021bdc8168040801f00dc0008449001d00960008581006e1d3c3828f730dee40b40dd803e801f003c01280b3005500be004859b208228da015c01307f2322483c8cd5081239ca012c025054e0004014c04d01f10096009801907320f3401b8001009a025c16e824f254e293a00dc0370002112474585d50ebe3a0c1b184dd254e2e4c5044019800200dc22480130072006c157809510e2203400c80b7005500660008019104201ac00440198026000401b84490072006c157809510e20b243f3874b0031006e000803700c21dc404386a908920f3400d802f049e21c42d8880d005202442a088670fce05ec2d58071056e208477d848d0fed006e8a4803510e1004e01b80010026213c224801b1042009443881f1053a1f52012c013109e006c4108001006e0f0c033822d106600944308587241a203200dc013109e014c4068001006e11241e185c1009a08b42ed88330eca009443085dd138a1fda009c001009200ec165801304ea00dc215804b08920134043869f00a6176c3b3875f0dba3d9401880db07a2123402a87b10f5e2adc50988f7003626fc107825f0aae0f2c1e48a41046a2b540af80250ce60bc40198ac080ab000402680370892176c3af8f6500c21c2c0e084ad16860d1c50488e9136a0224107825f119d012601d80090096012402a8421006e00047bc859f07861604224804d044e241403087ad0f56135c385874f0b6e07d202ac00100d6284a024c0370002296c0758a4e807700dc000844900762b8c04a82b9142500ee01b800100ee00dc00084490076161c01f804d03e100fe5578025160100ee0078037085600042248e9d155e013401280791ce6119401d8a81054e033c27f82c7094235aa01dc001006e3a7402685d90eca003c5ce83c303ba28da01bc03b006e0f3c80a803f006e00ec39f8820807f0004004806b009100de01b803b0c4e00fa01bc03700ae1f4201bc0370076015c02a803b00da00fe02b8009006e00fc419405780b2000401d83cf0012017402b806903ee312402f4069801204dc024405f8012012456481d7149d017672d803a80b300ec1ac800f000200242c08037009202840398c3f0251014e000903d00020094393403b806e2b4400480010b02012401c803b00a5015e00480370092296c0eb8ae280ab03bc16c4037806e215c024803700ae2bd415c8001009a0154480851700b201744e4821d15de0304004405d806e015c57a8055009200042c481711e062aea02cc037001e0b6a02bc055006e0f3402485b1242a490c24689650a72272457789010d92184202ac001009a00dc02a80530ebe3ad418c921510ad01561f98037809200dc2298159006e023c93b4037a4f21f44007800124f203bc75e8e7d077e00248208267006e381c708846f024501260248a1a80a700047a18afd15d2009454c4049901a396c00088c90e7e003c50483bf1d0a27fa020c9a7004a273a01fc001109e07dc0154039809a000201bc019000100d65c9880c806310cc2578341156d009673c8025061a4342012cebb1cf2434c0b7830d00020cdc19a837f020603f408490c308ea0ee200dc001156e43ac568400180ba016401f8001052a) (ReplayFast.packedGroup 2 0x54006807b0022019200ac015000e187406b80150c3a3c0c005401b809e1cac80c4019814e381a008d199003d000e0ec8003000f0034026806f231a1d7c7418f650eca1a6c3b387070036006400e850902aa082c1048207000e311c0748799114e0d04224801101ba00f4219401b8032007400d861d0042)) (q (ReplayFast.packedGroup 1 0x13c07182c701e2006c0de83290275003600a83bf0762004c30e800d000e0062004c011008a007c003801500120204006807b040e01440324011800e) (ReplayFast.packedGroup 0 0x8005000e005400480170026002c001800e80170034009861d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25370 : (runProg 6 (evenMask 217) (s25370,get4 s25370 0) p25370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h48 h64 h78 h86 h91 h96 h100 h106 h110 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u88 := (R (R (R (R (R Z1234 u72 72) u84 84) u86 86) u96 96) u120 120)
  have u92 := (R (R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96) u124 124)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4954 u15 15) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1191 32),(R (R Z5451 u91 91) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2210 u47 47),(R Z6879 u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3246,(R (R Z7719 u92 92) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z351 4),(R Z5062 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1473,(R Z5583 u120 120),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7143,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩,⟨⟨(R u78 Z686 78),(R (R Z5168 u86 86) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5859 u120 120),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u117 Z2751 117),(R Z7424 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩,⟨⟨Z941,(R Z5321 u91 91),Z941,Z941⟩,⟨(R Z1974 u110 110),Z6602,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2947 57),Z7603,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4059 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4975 u15 15) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5494 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2248 48),(R Z6970 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,Z7742,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5084 u86 86) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1513 32),(R Z5695 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2611,(R Z7203 u88 88),Z2611,Z2611⟩,Z3572⟩,⟨⟨Z738,(R Z5193 u91 91),Z738,Z738⟩,⟨Z1808,(R Z6018 u47 47),Z1808,Z1808⟩,⟨(R u117 Z2787 117),Z7444,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3789⟩,⟨⟨(R u4 Z990 4),Z5354,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2025,(R (R Z6706 u47 47) u64 64),Z2025,Z2025⟩,⟨(R u57 Z3003 57),(R Z7646 u88 88),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5007 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1331,Z5527,Z1331,Z1331⟩,⟨(R Z2345 u110 110),(R Z7021 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,(R Z7783 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R Z5104 u86 86),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1568,(R Z5743 u120 120),Z1568,Z1568⟩,⟨Z2673,Z7259,Z2673,Z2673⟩,Z3616⟩,⟨⟨Z758,Z5227,Z758,Z758⟩,⟨(R u53 Z1885 53),Z6326,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2847 117),(R Z7478 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3832⟩,⟨⟨(R Z1070 u86 86),(R Z5387 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7672 u64 64) u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4904 u15 15) u86 86)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R (R Z5043 u15 15) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1398,Z5560,Z1398,Z1398⟩,⟨Z2446,Z7101,Z2446,Z2446⟩,⟨Z3422,(R (R Z7837 u47 47) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z627 78),(R Z5137 u86 86),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1614 32),(R Z5812 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2729 53),(R Z7341 u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3680⟩,⟨⟨Z873,Z5283,Z873,Z873⟩,⟨Z1931,(R Z6510 u92 92),Z1931,Z1931⟩,⟨(R u57 Z2926 57),(R (R Z7518 u92 92) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3874⟩,⟨⟨Z1137,(R Z5415 u124 124),Z1137,Z1137⟩,⟨(R u106 Z2166 106),(R Z6827 u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3199,(R (R Z7694 u47 47) u92 92),Z3199,Z3199⟩,(R Z4925 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4960 u15 15) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1200 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2222,Z6899,Z2222,Z2222⟩,⟨Z3257,(R Z7725 u92 92),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R Z5068 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1496,Z5657,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨(R u78 Z695 78),(R Z5178 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5864 u120 120),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u53 Z2755 53),(R Z7429 u88 88),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5326 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1983,(R Z6618 u47 47),Z1983,Z1983⟩,⟨(R u57 Z2953 57),(R (R Z7631 u47 47) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4097 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4991 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1288,(R Z5498 u91 91),Z1288,Z1288⟩,⟨(R u106 (R u100 Z2270 100) 106),(R (R Z6979 u47 47) u88 88),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5088 u86 86) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u78 Z1536 78),Z5700,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2634,(R (R Z7227 u88 88) u92 92),Z2634,Z2634⟩,Z3579⟩,⟨⟨Z743,(R Z5205 u124 124),Z743,Z743⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z6100 u64 64),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u53 Z2809 53),Z7451,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3801⟩,⟨⟨(R u53 Z1032 53),(R Z5360 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2029,(R Z6736 u88 88),Z2029,Z2029⟩,⟨(R u57 Z3013 57),(R (R Z7651 u64 64) u88 88),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5011 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1338 u92 92),Z5533,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2351 48),(R Z7036 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,(R (R Z7791 u47 47) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z551 4),(R Z5110 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1594,(R Z5749 u120 120),Z1594,Z1594⟩,⟨Z2684,(R Z7268 u110 110),Z2684,Z2684⟩,Z3633⟩,⟨⟨Z811,(R Z5232 u124 124),Z811,Z811⟩,⟨(R u117 Z1900 117),(R Z6346 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2880 u64 64),(R (R Z7485 u64 64) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3841⟩,⟨⟨Z1088,(R Z5393 u120 120),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z6792 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7676 u88 88),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R (R Z4909 u15 15) u86 86)⟩⟩,⟨⟨⟨Z322,(R (R Z5048 u15 15) u124 124),Z322,Z322⟩,⟨(R u32 Z1406 32),Z5564,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2450 u112 112),(R Z7112 u88 88),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3428,(R Z7842 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5144 u86 86) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1623 32),(R Z5824 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2736 53),(R (R Z7352 u64 64) u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩,⟨⟨Z885,(R Z5299 u120 120),Z885,Z885⟩,⟨Z1939,(R (R Z6519 u92 92) u110 110),Z1939,Z1939⟩,⟨(R u121 Z2930 121),(R Z7562 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3878⟩,⟨⟨Z1153,(R Z5422 u91 91),Z1153,Z1153⟩,⟨(R u106 Z2178 106),(R (R Z6835 u92 92) u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3208 u110 110),(R Z7699 u92 92),(R Z3208 u110 110),(R Z3208 u110 110)⟩,(R Z4935 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4964 u15 15) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),(R Z5476 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6910,Z2235,Z2235⟩,⟨Z3261,(R (R (R Z7729 u64 64) u92 92) u110 110),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z402 1),(R Z5072 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1500,(R Z5677 u124 124),Z1500,Z1500⟩,⟨Z2571,Z7186,Z2571,Z2571⟩,Z3548⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5182 u86 86),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1776,(R (R Z5870 u120 120) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2759 53),(R (R Z7433 u64 64) u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3763⟩,⟨⟨(R u4 Z976 4),Z5332,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2003 u47 47),(R Z6658 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2979 121),(R (R Z7637 u88 88) u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4157 u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4997 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1305,(R Z5502 u91 91),Z1305,Z1305⟩,⟨(R Z2318 u47 47),(R Z6990 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3341,(R Z7759 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5094 u86 86) u91 91),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 Z1554 32),(R Z5705 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2659,(R Z7236 u88 88),Z2659,Z2659⟩,Z3593⟩,⟨⟨Z747,(R Z5213 u91 91),Z747,Z747⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6202,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u53 Z2819 53),(R Z7460 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3814⟩,⟨⟨(R u53 Z1039 53),Z5365,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u48 Z2038 48),(R Z6752 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z3037 121),(R Z7658 u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4607 u120 120)⟩⟩,⟨⟨⟨Z228,(R (R Z5026 u15 15) u124 124),Z228,Z228⟩,⟨Z1347,(R Z5539 u124 124),Z1347,Z1347⟩,⟨Z2438,Z7062,Z2438,Z2438⟩,⟨Z3386,(R Z7796 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z560 4),(R Z5114 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5792 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R Z7280 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩,⟨⟨(R u65 Z843 65),Z5249,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),(R (R Z6449 u88 88) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2885 u64 64),(R Z7504 u88 88),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3860⟩,⟨⟨Z1098,(R Z5405 u124 124),Z1098,Z1098⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6806 u88 88),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3158,(R Z7680 u88 88),Z3158,Z3158⟩,(R (R Z4915 u15 15) u86 86)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u72 72),(R (R Z5053 u15 15) u120 120),(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨(R u32 Z1413 32),Z5575,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2467 48),(R (R Z7117 u64 64) u88 88),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3445,(R (R Z7849 u47 47) u110 110),Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z5157 u86 86),Z637,Z637⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5832 u120 120) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2740 117),(R Z7385 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3721⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u86 86),(R Z5308 u120 120),(R (R (R Z913 u66 66) u84 84) u86 86),(R (R (R Z913 u66 66) u84 84) u86 86)⟩,⟨Z1948,(R (R Z6529 u64 64) u92 92),Z1948,Z1948⟩,⟨(R u121 Z2937 121),(R Z7576 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3882⟩,⟨⟨(R Z1178 u88 88),(R (R Z5427 u91 91) u120 120),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6846,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3233 u64 64),(R Z7703 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4941 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4970 u15 15),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u57 Z1253 57),(R Z5482 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,Z6938,Z2239,Z2239⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7735,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5077 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1505,(R Z5683 u120 120),Z1505,Z1505⟩,⟨Z2585,Z7194,Z2585,Z2585⟩,Z3564⟩,⟨⟨Z734,(R (R Z5188 u86 86) u120 120),Z734,Z734⟩,⟨(R Z1789 u36 36),(R Z5982 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u53 Z2763 53),(R Z7438 u92 92),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3780⟩,⟨⟨(R u4 Z984 4),(R Z5337 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2014,(R Z6674 u110 110),Z2014,Z2014⟩,⟨Z2999,(R (R Z7641 u88 88) u92 92),Z2999,Z2999⟩,(R Z4187 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5001 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1313,(R (R Z5506 u91 91) u124 124),Z1313,Z1313⟩,⟨Z2334,(R Z7000 u64 64),Z2334,Z2334⟩,⟨Z3355,(R (R Z7765 u64 64) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5099 u86 86) u91 91) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1560 32),(R Z5722 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2666,(R Z7246 u92 92),Z2666,Z2666⟩,Z3609⟩,⟨⟨Z752,(R Z5221 u91 91),Z752,Z752⟩,⟨Z1871,(R Z6306 u92 92),Z1871,Z1871⟩,⟨(R u117 Z2843 117),Z7468,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3828⟩,⟨⟨(R u117 Z1064 117),Z5371,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u48 Z2050 48),Z6762,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3074 u64 64),(R (R Z7664 u47 47) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4709 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5033 u15 15) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1364,Z5554,Z1364,Z1364⟩,⟨Z2442,Z7080,Z2442,Z2442⟩,⟨Z3415,(R Z7820 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z566 4),(R Z5132 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1608 32),Z5806,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2725 53),(R (R Z7291 u47 47) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3672⟩,⟨⟨(R u65 Z854 65),Z5266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1917 117),(R Z6470 u88 88),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2918 57),(R (R Z7511 u64 64) u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3864⟩,⟨⟨Z1129,(R Z5409 u124 124),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z6823 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3181 u64 64),(R (R (R Z7686 u47 47) u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4919 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z5057 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1469,Z5579,Z1469,Z1469⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z7131,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3495⟩,⟨⟨(R u78 Z680 78),(R (R Z5162 u86 86) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R Z5854 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2744 117),(R Z7400 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3733⟩,⟨⟨Z917,(R Z5315 u91 91),Z917,Z917⟩,⟨Z1962,(R Z6554 u110 110),Z1962,Z1962⟩,⟨(R u121 Z2943 121),(R (R Z7587 u64 64) u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3886⟩,⟨⟨(R u32 Z1184 32),(R Z5443 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,(R Z6859 u110 110),Z2189,Z2189⟩,⟨Z3242,(R Z7710 u92 92),Z3242,Z3242⟩,(R (R Z4949 u15 15) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4955 u15 15) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1193 32),(R Z5453 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2212 u47 47),(R (R Z6880 u64 64) u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3247,(R (R Z7720 u47 47) u92 92),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z352 4),(R Z5064 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1475,(R Z5584 u124 124),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3528⟩,⟨⟨(R u78 Z689 78),(R (R Z5169 u86 86) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5860 u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u117 Z2752 117),(R Z7425 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3741⟩,⟨⟨Z956,(R (R Z5323 u91 91) u120 120),Z956,Z956⟩,⟨(R Z1975 u110 110),Z6606,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2948 57),(R Z7604 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4061 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4976 u15 15) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z5495 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2249 48),(R (R Z6971 u88 88) u92 92),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3323,Z7746,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5085 u86 86) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1515 32),Z5697,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2613,Z7213,Z2613,Z2613⟩,Z3574⟩,⟨⟨Z739,Z5194,Z739,Z739⟩,⟨(R Z1817 u67 67),Z6042,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2806,Z7447,Z2806,Z2806⟩,Z3792⟩,⟨⟨Z1023,Z5355,Z1023,Z1023⟩,⟨Z2026,Z6716,Z2026,Z2026⟩,⟨(R u57 Z3010 57),(R (R Z7648 u88 88) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4401⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5008 u15 15) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1335 u92 92),(R Z5528 u120 120),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R Z2346 u110 110),(R Z7030 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,(R Z7784 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z5106 u86 86),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1571,(R Z5744 u124 124),Z1571,Z1571⟩,⟨Z2677,Z7263,Z2677,Z2677⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5229,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u53 Z1887 53),Z6330,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2848 117),(R Z7480 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3833⟩,⟨⟨Z1079,Z5388,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6787,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7673 u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4905 u15 15) u86 86)⟩⟩,⟨⟨⟨(R Z303 u15 15),(R (R Z5044 u15 15) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1399 32),Z5561,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2447,Z7105,Z2447,Z2447⟩,⟨Z3424,(R (R Z7839 u64 64) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z628 78),(R Z5139 u86 86),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1617 32),(R Z5813 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2731 53),(R (R Z7342 u64 64) u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3682⟩,⟨⟨Z875,Z5286,Z875,Z875⟩,⟨Z1933,(R Z6513 u92 92),Z1933,Z1933⟩,⟨(R u57 Z2927 57),(R Z7520 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3875⟩,⟨⟨Z1143,(R Z5416 u124 124),Z1143,Z1143⟩,⟨(R u106 Z2171 106),(R (R Z6828 u64 64) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3205 u110 110),(R Z7695 u92 92),(R Z3205 u110 110),(R Z3205 u110 110)⟩,(R Z4926 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4961 u15 15) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1202 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2224,(R Z6900 u64 64),Z2224,Z2224⟩,⟨Z3258,(R (R Z7726 u64 64) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5069 u86 86) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1497,(R Z5660 u124 124),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7170 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5179 u86 86) u120 120),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5865 u120 120),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u53 Z2756 53),(R (R Z7430 u88 88) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3759⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5328,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1984,Z6622,Z1984,Z1984⟩,⟨(R u57 Z2955 57),(R (R Z7633 u88 88) u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4099 u15 15)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4993 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1299,(R (R Z5499 u91 91) u120 120),Z1299,Z1299⟩,⟨Z2295,(R Z6980 u88 88),Z2295,Z2295⟩,⟨Z3335,(R Z7755 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5090 u86 86) u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u78 Z1545 78),(R (R Z5702 u120 120) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2635,(R Z7230 u88 88),Z2635,Z2635⟩,Z3586⟩,⟨⟨Z744,(R Z5208 u91 91),Z744,Z744⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6138,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u53 Z2810 53),(R Z7452 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3803⟩,⟨⟨(R u53 Z1033 53),Z5361,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2030,Z6742,Z2030,Z2030⟩,⟨(R u57 Z3014 57),(R Z7654 u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4537 u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5021 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1340 u92 92),Z5536,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2356,(R Z7042 u92 92),Z2356,Z2356⟩,⟨Z3382,(R (R Z7793 u64 64) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5111 u86 86) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1595,(R Z5750 u124 124),Z1595,Z1595⟩,⟨(R Z2689 u36 36),Z7270,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z6362,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2881 u64 64),(R (R Z7487 u47 47) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3854⟩,⟨⟨Z1093,(R Z5394 u124 124),Z1093,Z1093⟩,⟨(R u57 Z2102 57),(R Z6794 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7677 u64 64) u88 88),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R Z4910 u15 15) u86 86)⟩⟩,⟨⟨⟨Z327,(R Z5050 u15 15),Z327,Z327⟩,⟨(R u32 Z1407 32),Z5572,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2451 u112 112),(R (R Z7114 u88 88) u110 110),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3430,(R (R Z7843 u47 47) u110 110),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5145 u86 86) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5825 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2737 117),Z7356,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3716⟩,⟨⟨Z887,(R Z5303 u120 120),Z887,Z887⟩,⟨Z1942,(R (R Z6521 u47 47) u92 92),Z1942,Z1942⟩,⟨(R u121 Z2932 121),(R (R Z7563 u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3879⟩,⟨⟨Z1174,(R Z5423 u91 91),Z1174,Z1174⟩,⟨(R u106 Z2182 106),(R Z6837 u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3209 u110 110),(R Z7700 u92 92),(R Z3209 u110 110),(R Z3209 u110 110)⟩,(R (R Z4937 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4965 u15 15) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1244 57),(R (R Z5477 u91 91) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2236,(R Z6916 u64 64),Z2236,Z2236⟩,⟨Z3263,(R (R Z7730 u47 47) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5073 u86 86) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1501 32),Z5678,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2576,Z7188,Z2576,Z2576⟩,Z3550⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5183 u86 86) u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1782,(R Z5871 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2760 53),(R Z7434 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3775⟩,⟨⟨(R u4 Z978 4),Z5334,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2007,(R Z6661 u47 47),Z2007,Z2007⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7638 u88 88) u92 92),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4159 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4998 u15 15) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1309,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1309,Z1309⟩,⟨(R Z2319 u47 47),(R (R Z6991 u64 64) u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5096 u86 86) u91 91),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 Z1555 32),(R Z5706 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2660,(R (R Z7237 u64 64) u88 88),Z2660,Z2660⟩,Z3594⟩,⟨⟨Z748,(R Z5216 u91 91),Z748,Z748⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6262,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u53 Z2820 53),Z7462,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3823⟩,⟨⟨(R u53 Z1041 53),Z5367,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u48 Z2039 48),Z6756,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z3039 121),(R (R Z7659 u64 64) u88 88),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4617⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5028 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨Z2439,Z7066,Z2439,Z2439⟩,⟨Z3390,(R Z7807 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z561 4),(R Z5127 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5802,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z7282 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R Z5254 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1911 117),(R (R Z6450 u88 88) u92 92),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2914 57),(R Z7506 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3861⟩,⟨⟨Z1100,Z5406,Z1100,Z1100⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6818 u88 88) u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3175,(R (R Z7681 u64 64) u88 88),Z3175,Z3175⟩,(R (R Z4916 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5054 u15 15) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,Z5576,Z1418,Z1418⟩,⟨(R u48 Z2469 48),(R Z7122 u92 92),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3446,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3446,Z3446⟩⟩,⟨⟨Z641,(R Z5159 u86 86),Z641,Z641⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5833 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2741 117),(R Z7387 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3722⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z5309 u120 120),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1951,(R (R Z6531 u64 64) u92 92),Z1951,Z1951⟩,⟨(R u121 Z2938 121),(R (R Z7577 u64 64) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3883⟩,⟨⟨(R Z1179 u88 88),(R (R Z5428 u91 91) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2186 106),(R Z6847 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7704 u64 64) u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R Z4943 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4971 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1254 57),(R (R Z5484 u91 91) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,Z6940,Z2240,Z2240⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7737 u110 110),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5079 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,(R Z5684 u124 124),Z1507,Z1507⟩,⟨Z2607,Z7196,Z2607,Z2607⟩,Z3566⟩,⟨⟨Z735,(R (R Z5189 u86 86) u120 120),Z735,Z735⟩,⟨(R u100 Z1797 100),Z5990,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2779,(R (R Z7440 u92 92) u110 110),Z2779,Z2779⟩,Z3784⟩,⟨⟨(R u4 Z986 4),Z5338,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2018,(R Z6677 u47 47),Z2018,Z2018⟩,⟨(R u57 Z3000 57),(R (R (R Z7642 u64 64) u88 88) u92 92),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4289⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z5003 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1314,Z5521,Z1314,Z1314⟩,⟨Z2336,Z7007,Z2336,Z2336⟩,⟨Z3357,(R (R Z7767 u47 47) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z532,(R (R Z5100 u86 86) u91 91),Z532,Z532⟩,⟨(R u32 Z1562 32),(R Z5728 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2667,(R (R Z7247 u64 64) u92 92),Z2667,Z2667⟩,Z3613⟩,⟨⟨Z753,Z5223,Z753,Z753⟩,⟨(R u53 Z1874 53),Z6310,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2844 117),(R Z7475 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3829⟩,⟨⟨(R u117 Z1065 117),Z5382,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2053 u36 36),Z6779,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3075 u64 64),(R Z7665 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4711 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z277 u66 66) u72 72) u86 86),(R Z5034 u15 15),(R (R (R Z277 u66 66) u72 72) u86 86),(R (R (R Z277 u66 66) u72 72) u86 86)⟩,⟨Z1365,(R Z5555 u120 120),Z1365,Z1365⟩,⟨Z2443,(R Z7083 u88 88),Z2443,Z2443⟩,⟨Z3417,(R (R Z7831 u47 47) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z5134 u86 86) u120 120),Z599,Z599⟩,⟨(R u32 Z1609 32),(R Z5807 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2726 53),(R Z7292 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3674⟩,⟨⟨Z864,Z5277,Z864,Z864⟩,⟨Z1919,(R (R Z6478 u88 88) u110 110),Z1919,Z1919⟩,⟨(R u57 Z2920 57),(R Z7512 u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3866⟩,⟨⟨Z1130,(R (R Z5412 u120 120) u124 124),Z1130,Z1130⟩,⟨(R u121 Z2126 121),(R Z6824 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3182 u64 64),(R (R Z7687 u64 64) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4920 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5058 u86 86) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1470,Z5580,Z1470,Z1470⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z7134 u47 47),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3498⟩,⟨⟨(R u78 Z681 78),(R Z5163 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),Z7405,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3735⟩,⟨⟨Z935,(R Z5316 u91 91),Z935,Z935⟩,⟨Z1966,Z6562,Z1966,Z1966⟩,⟨(R u121 Z2944 121),(R Z7594 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4049 u15 15) u86 86)⟩,⟨⟨Z1186,(R Z5445 u91 91),Z1186,Z1186⟩,⟨Z2193,(R Z6862 u64 64),Z2193,Z2193⟩,⟨Z3243,(R (R Z7711 u64 64) u92 92),Z3243,Z3243⟩,(R Z4950 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4957 u15 15) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1196 32),(R Z5458 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2213,(R Z6883 u64 64),Z2213,Z2213⟩,⟨Z3254,(R Z7721 u92 92),Z3254,Z3254⟩⟩,⟨⟨(R u4 Z353 4),(R Z5065 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1485,(R Z5585 u124 124),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7161,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨(R u78 Z690 78),(R Z5170 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z5861 u124 124),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2753,(R Z7426 u88 88),Z2753,Z2753⟩,Z3749⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5324 u91 91) u124 124),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1976 u110 110),Z6610,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2950 57),(R Z7620 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4063 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4977 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1280 121),(R (R Z5496 u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2261 48),(R Z6976 u88 88),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,(R Z7747 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z440,(R Z5086 u86 86),Z440,Z440⟩,⟨Z1518,(R Z5698 u120 120),Z1518,Z1518⟩,⟨Z2620,Z7221,Z2620,Z2620⟩,Z3575⟩,⟨⟨Z740,Z5200,Z740,Z740⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z6054 u88 88),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u53 Z2807 53),Z7448,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3793⟩,⟨⟨(R u53 Z1027 53),Z5357,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2027,(R Z6719 u88 88),Z2027,Z2027⟩,⟨(R u57 Z3011 57),(R (R Z7649 u47 47) u88 88),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5009 u15 15) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1336 u92 92),(R Z5529 u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2347,(R Z7032 u110 110),Z2347,Z2347⟩,⟨Z3376,(R Z7786 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z5107 u86 86),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R Z1579 u15 15),(R (R Z5747 u120 120) u124 124),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2679,(R Z7264 u64 64),Z2679,Z2679⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5230,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u53 Z1888 53),(R Z6334 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2866,(R (R Z7483 u47 47) u110 110),Z2866,Z2866⟩,Z3835⟩,⟨⟨Z1082,Z5389,Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z6789 u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7674 u88 88) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R (R Z4906 u15 15) u86 86) u91 91)⟩⟩,⟨⟨⟨Z304,(R Z5046 u15 15),Z304,Z304⟩,⟨(R u32 Z1400 32),(R Z5562 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2448 u112 112),(R (R Z7107 u88 88) u92 92),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3425,(R Z7840 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z629 78),(R Z5140 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1618 32),(R Z5814 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2732 53),(R Z7347 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3683⟩,⟨⟨Z879,(R Z5288 u120 120),Z879,Z879⟩,⟨Z1935,(R (R Z6517 u92 92) u110 110),Z1935,Z1935⟩,⟨(R u57 Z2928 57),Z7525,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3876⟩,⟨⟨Z1146,(R Z5419 u91 91),Z1146,Z1146⟩,⟨(R u106 Z2176 106),(R Z6831 u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3206,(R (R Z7696 u64 64) u92 92),Z3206,Z3206⟩,(R Z4931 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1205,(R Z5462 u91 91),Z1205,Z1205⟩,⟨Z2225,Z6902,Z2225,Z2225⟩,⟨Z3259,(R (R (R Z7727 u47 47) u92 92) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5070 u86 86) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,Z5674,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5180 u86 86) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u106 Z1755 106),(R Z5866 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2757 53),(R (R Z7431 u47 47) u88 88),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3760⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5329,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1998 u47 47),Z6653,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2977 121),(R (R Z7634 u88 88) u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4113 u15 15)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4994 u15 15),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1300,(R (R Z5500 u91 91) u124 124),Z1300,Z1300⟩,⟨Z2304,(R (R Z6981 u64 64) u88 88),Z2304,Z2304⟩,⟨Z3337,Z7757,Z3337,Z3337⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5091 u86 86) u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5703 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2639,(R Z7232 u88 88),Z2639,Z2639⟩,Z3589⟩,⟨⟨Z745,(R Z5210 u91 91),Z745,Z745⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6162,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u53 Z2817 53),Z7455,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3806⟩,⟨⟨(R u53 Z1036 53),Z5362,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u48 Z2032 48),Z6746,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z3015 57),(R (R Z7656 u88 88) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4539 u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5023 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1344,Z5537,Z1344,Z1344⟩,⟨(R u48 Z2362 48),Z7047,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R Z7794 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5112 u86 86) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1599,Z5752,Z1599,Z1599⟩,⟨(R Z2690 u36 36),Z7272,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3641⟩,⟨⟨(R u1 Z823 1),Z5234,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1905 117),Z6370,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),(R Z7488 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3858⟩,⟨⟨Z1095,Z5403,Z1095,Z1095⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6795 u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7678 u88 88) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z4912 u15 15) u86 86)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u72 72),(R (R (R Z5051 u15 15) u120 120) u124 124),(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨Z1410,(R Z5573 u120 120),Z1410,Z1410⟩,⟨(R Z2452 u112 112),(R (R Z7115 u47 47) u88 88),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3441,(R Z7846 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z634 78),(R Z5146 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5827,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2738 117),(R Z7361 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3718⟩,⟨⟨Z888,Z5305,Z888,Z888⟩,⟨Z1945,(R Z6526 u92 92),Z1945,Z1945⟩,⟨(R u121 Z2933 121),(R (R Z7567 u88 88) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3880⟩,⟨⟨(R Z1176 u88 88),(R Z5425 u91 91),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6838 u64 64) u92 92),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3211,(R (R Z7701 u92 92) u110 110),Z3211,Z3211⟩,(R Z4938 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4967 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1245 57),(R (R Z5478 u91 91) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2237,(R Z6934 u88 88),Z2237,Z2237⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z7731 u47 47) u64 64) u92 92),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5074 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1502 32),Z5679,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2581,(R Z7190 u88 88),Z2581,Z2581⟩,Z3551⟩,⟨⟨Z732,(R (R Z5184 u86 86) u124 124),Z732,Z732⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u53 Z2761 53),(R Z7435 u92 92),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3776⟩,⟨⟨(R u4 Z980 4),Z5335,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2008,Z6666,Z2008,Z2008⟩,⟨(R u121 Z2981 121),(R (R (R Z7639 u88 88) u92 92) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4175 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4999 u15 15) u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1310,(R (R Z5504 u91 91) u120 120),Z1310,Z1310⟩,⟨Z2320,Z6995,Z2320,Z2320⟩,⟨Z3352,(R (R Z7763 u47 47) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z493,(R (R Z5097 u86 86) u91 91),Z493,Z493⟩,⟨(R u32 Z1557 32),Z5707,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2661,(R Z7242 u92 92),Z2661,Z2661⟩,Z3595⟩,⟨⟨Z750,(R (R Z5218 u91 91) u120 120),Z750,Z750⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z6302 u88 88),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2821 53),(R Z7464 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3826⟩,⟨⟨(R u53 Z1043 53),(R Z5369 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u48 Z2044 48),Z6758,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3072,(R Z7661 u88 88),Z3072,Z3072⟩,(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5030 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1358,Z5551,Z1358,Z1358⟩,⟨Z2440,(R Z7070 u88 88),Z2440,Z2440⟩,⟨Z3412,(R (R Z7814 u64 64) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z563 4),(R Z5129 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5803 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2723 53),(R (R Z7289 u64 64) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3651⟩,⟨⟨(R u65 Z849 65),Z5259,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R Z6454 u88 88),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2916 57),(R (R Z7509 u47 47) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3862⟩,⟨⟨Z1101,Z5407,Z1101,Z1101⟩,⟨(R u121 Z2121 121),(R Z6819 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3179 u64 64),(R (R (R Z7682 u47 47) u88 88) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R (R Z4917 u15 15) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5055 u15 15) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1447,(R Z5577 u120 120),Z1447,Z1447⟩,⟨(R u48 Z2472 48),(R Z7126 u92 92),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3489,(R (R Z7851 u64 64) u110 110),Z3489,Z3489⟩⟩,⟨⟨Z651,(R Z5160 u86 86),Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z5834 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),(R (R Z7394 u64 64) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3729⟩,⟨⟨(R (R Z915 u66 66) u86 86),(R Z5310 u124 124),(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨Z1954,Z6538,Z1954,Z1954⟩,⟨(R u121 Z2941 121),(R Z7582 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3884⟩,⟨⟨(R Z1180 u88 88),(R Z5429 u91 91),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6852 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7706 u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,(R Z4946 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4973 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1268 121),(R (R Z5485 u91 91) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z6944,Z2241,Z2241⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7739,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5080 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,Z5693,Z1509,Z1509⟩,⟨Z2608,(R Z7198 u110 110),Z2608,Z2608⟩,Z3568⟩,⟨⟨Z736,(R (R Z5191 u86 86) u124 124),Z736,Z736⟩,⟨(R u100 Z1799 100),Z5998,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2784 117),(R Z7442 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩,⟨⟨(R u4 Z987 4),Z5339,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2021,(R (R Z6697 u64 64) u110 110),Z2021,Z2021⟩,⟨(R u57 Z3001 57),(R Z7643 u88 88),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5004 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,Z5523,Z1319,Z1319⟩,⟨(R Z2342 u110 110),(R Z7012 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,(R Z7768 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z5101 u86 86) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1564,Z5738,Z1564,Z1564⟩,⟨Z2668,Z7255,Z2668,Z2668⟩,Z3614⟩,⟨⟨Z754,Z5224,Z754,Z754⟩,⟨(R u53 Z1879 53),Z6318,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),(R Z7476 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3830⟩,⟨⟨(R u117 Z1067 117),Z5384,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2057 100),(R Z6781 u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3077 u64 64),(R (R Z7666 u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4713 u120 120)⟩⟩,⟨⟨⟨Z281,(R Z5035 u15 15),Z281,Z281⟩,⟨Z1367,(R Z5556 u124 124),Z1367,Z1367⟩,⟨Z2444,Z7089,Z2444,Z2444⟩,⟨Z3418,(R Z7832 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5135 u86 86) u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),Z5809,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2727 53),(R (R Z7332 u88 88) u92 92),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3675⟩,⟨⟨Z866,(R Z5281 u120 120),Z866,Z866⟩,⟨Z1924,(R Z6494 u92 92),Z1924,Z1924⟩,⟨(R u57 Z2921 57),(R Z7513 u92 92),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3868⟩,⟨⟨Z1132,(R Z5413 u120 120),Z1132,Z1132⟩,⟨(R u121 Z2128 121),(R (R Z6825 u88 88) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3183,(R Z7688 u92 92),Z3183,Z3183⟩,(R (R Z4922 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z5059 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1471,(R (R Z5581 u120 120) u124 124),Z1471,Z1471⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z7135,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3501⟩,⟨⟨(R u78 Z683 78),(R Z5164 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1706,(R (R Z5857 u120 120) u124 124),Z1706,Z1706⟩,⟨(R u117 Z2747 117),Z7409,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3737⟩,⟨⟨Z938,(R Z5318 u91 91),Z938,Z938⟩,⟨(R Z1971 u110 110),Z6581,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2945 121),Z7599,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4051 u15 15) u86 86)⟩,⟨⟨(R u32 Z1187 32),(R Z5448 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2198,(R Z6873 u64 64),Z2198,Z2198⟩,⟨Z3244,(R Z7713 u92 92),Z3244,Z3244⟩,(R Z4951 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4958 u15 15) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 Z1197 32),(R Z5459 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2214 u47 47),Z6895,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3256,(R (R Z7722 u64 64) u92 92),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),(R Z5067 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1495,Z5654,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨(R u78 Z692 78),(R Z5171 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u106 Z1743 106),(R (R Z5863 u120 120) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2754 53),(R Z7428 u88 88),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5325 u91 91),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1977,(R Z6614 u110 110),Z1977,Z1977⟩,⟨(R u57 Z2951 57),(R Z7622 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4067 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4978 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1282 u91 91),(R Z5497 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6977 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3331,(R Z7753 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5087 u86 86),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u78 Z1532 78),(R Z5699 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2623,(R Z7226 u64 64),Z2623,Z2623⟩,Z3577⟩,⟨⟨Z741,(R Z5204 u120 120),Z741,Z741⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z6098 u64 64),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u53 Z2808 53),(R Z7449 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3797⟩,⟨⟨(R u53 Z1030 53),(R Z5359 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2028,Z6725,Z2028,Z2028⟩,⟨(R u57 Z3012 57),(R Z7650 u88 88),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5010 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1337 u92 92),Z5530,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u48 Z2350 48),(R (R Z7035 u47 47) u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3378,(R Z7790 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z548 4),(R Z5109 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1593,(R Z5748 u120 120),Z1593,Z1593⟩,⟨Z2681,Z7266,Z2681,Z2681⟩,Z3620⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R Z5231 u120 120),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u53 Z1891 53),Z6342,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2878,(R Z7484 u110 110),Z2878,Z2878⟩,Z3837⟩,⟨⟨Z1087,Z5391,Z1087,Z1087⟩,⟨(R u57 Z2099 57),Z6791,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7675 u47 47) u88 88),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4907 u15 15) u86 86)⟩⟩,⟨⟨⟨Z321,(R (R Z5047 u15 15) u120 120),Z321,Z321⟩,⟨(R u32 Z1401 32),(R Z5563 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2449 u112 112),(R Z7110 u88 88),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3427,(R (R Z7841 u47 47) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z631 78),(R Z5142 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1620 32),Z5823,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2735 53),(R Z7351 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩,⟨⟨Z882,(R Z5289 u124 124),Z882,Z882⟩,⟨Z1937,(R (R Z6518 u92 92) u110 110),Z1937,Z1937⟩,⟨(R u57 Z2929 57),Z7555,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3877⟩,⟨⟨Z1151,(R Z5420 u91 91),Z1151,Z1151⟩,⟨(R u106 Z2177 106),(R Z6833 u92 92),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3207 u110 110),(R Z7697 u92 92),(R Z3207 u110 110),(R Z3207 u110 110)⟩,(R (R Z4933 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),(R Z5475 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z6909,Z2230,Z2230⟩,⟨Z3260,(R (R Z7728 u92 92) u110 110),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z401 1),(R Z5071 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1499,(R Z5676 u120 120),Z1499,Z1499⟩,⟨Z2560,Z7182,Z2560,Z2560⟩,Z3543⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5181 u86 86),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1765,(R (R Z5869 u120 120) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R Z7432 u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3762⟩,⟨⟨(R u4 Z973 4),Z5331,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2001 u47 47),Z6654,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7635 u88 88) u92 92),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R Z4996 u15 15),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1302,(R Z5501 u91 91),Z1302,Z1302⟩,⟨(R Z2316 u47 47),(R Z6986 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5093 u86 86) u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1553,(R Z5704 u120 120),Z1553,Z1553⟩,⟨Z2649,(R (R Z7234 u88 88) u110 110),Z2649,Z2649⟩,Z3591⟩,⟨⟨Z746,(R Z5211 u91 91),Z746,Z746⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6164,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u53 Z2818 53),(R Z7457 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3808⟩,⟨⟨(R u53 Z1038 53),Z5364,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,Z6749,Z2033,Z2033⟩,⟨(R u121 Z3036 121),(R (R Z7657 u47 47) u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4605 u120 120)⟩⟩,⟨⟨⟨Z225,(R (R Z5025 u15 15) u120 120),Z225,Z225⟩,⟨Z1346,(R Z5538 u120 120),Z1346,Z1346⟩,⟨(R (R Z2373 u14 14) u42 42),Z7051,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3385,(R (R Z7795 u47 47) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z557 4),(R Z5113 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5790,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7279 u110 110),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3642⟩,⟨⟨(R u65 Z840 65),Z5247,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),Z6418,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2884 u64 64),(R (R Z7501 u88 88) u92 92),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3859⟩,⟨⟨Z1097,(R Z5404 u120 120),Z1097,Z1097⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6798,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7679 u47 47) u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R Z4913 u15 15) u86 86)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),(R (R Z5052 u15 15) u120 120),(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R u32 Z1412 32),(R Z5574 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2465 48),(R Z7116 u88 88),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3443,(R (R Z7847 u47 47) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z635 78),(R Z5147 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5828 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2739 117),Z7368,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u86 86),(R (R Z5307 u120 120) u124 124),(R (R (R Z911 u66 66) u84 84) u86 86),(R (R (R Z911 u66 66) u84 84) u86 86)⟩,⟨Z1947,(R Z6528 u92 92),Z1947,Z1947⟩,⟨(R u121 Z2934 121),(R (R Z7574 u88 88) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3881⟩,⟨⟨(R Z1177 u88 88),(R Z5426 u91 91),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6842,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7702 u47 47) u92 92),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4940 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4968 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R Z5479 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z6935 u92 92),Z2238,Z2238⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7732 u64 64) u92 92),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5076 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1504 32),Z5682,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2582,(R Z7191 u92 92),Z2582,Z2582⟩,Z3563⟩,⟨⟨Z733,(R (R (R Z5187 u86 86) u120 120) u124 124),Z733,Z733⟩,⟨(R Z1788 u36 36),Z5970,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u53 Z2762 53),(R Z7436 u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3778⟩,⟨⟨(R u4 Z982 4),(R Z5336 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2012,(R Z6669 u64 64),Z2012,Z2012⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7640 u47 47) u88 88) u92 92),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R (R Z4179 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5000 u15 15),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1311,(R (R Z5505 u91 91) u120 120),Z1311,Z1311⟩,⟨(R Z2321 u47 47),(R Z6998 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3353,(R Z7764 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5098 u86 86) u91 91) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1558 32),(R Z5721 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2665,(R (R Z7244 u92 92) u110 110),Z2665,Z2665⟩,Z3596⟩,⟨⟨Z751,(R (R Z5219 u91 91) u124 124),Z751,Z751⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z6305 u92 92),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2822 53),Z7466,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3827⟩,⟨⟨(R u117 Z1062 117),(R Z5370 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2046,(R Z6760 u110 110),Z2046,Z2046⟩,⟨(R Z3073 u64 64),(R (R Z7663 u88 88) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4687⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5032 u15 15) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1363,Z5553,Z1363,Z1363⟩,⟨Z2441,Z7076,Z2441,Z2441⟩,⟨Z3413,(R Z7817 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z564 4),(R Z5130 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1607 32),(R Z5804 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2724 53),(R Z7290 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩,⟨⟨(R u65 Z851 65),(R Z5264 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),(R Z6469 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2917 57),(R Z7510 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3863⟩,⟨⟨Z1102,(R Z5408 u120 120),Z1102,Z1102⟩,⟨(R u121 Z2123 121),(R Z6821 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3180 u64 64),(R (R (R Z7684 u64 64) u88 88) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R (R Z4918 u15 15) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z5056 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1450,(R Z5578 u124 124),Z1450,Z1450⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R Z7127 u64 64) u92 92),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3491,(R (R Z7852 u47 47) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5161 u86 86) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1668 1),(R Z5853 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2743 117),(R Z7397 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3732⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u86 86),(R Z5313 u91 91),(R (R (R Z916 u66 66) u84 84) u86 86),(R (R (R Z916 u66 66) u84 84) u86 86)⟩,⟨Z1957,Z6546,Z1957,Z1957⟩,⟨(R u121 Z2942 121),(R Z7586 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3885⟩,⟨⟨Z1181,(R Z5430 u91 91),Z1181,Z1181⟩,⟨(R (R u106 Z2188 106) u110 110),Z6854,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3237 u47 47),(R (R Z7708 u92 92) u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩,(R (R Z4948 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4974 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1270 121),(R Z5486 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6958 u64 64),Z2242,Z2242⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7740 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5082 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1511 32),(R Z5694 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2610,Z7200,Z2610,Z2610⟩,Z3570⟩,⟨⟨Z737,(R Z5192 u86 86),Z737,Z737⟩,⟨Z1802,Z6006,Z1802,Z1802⟩,⟨(R u117 Z2785 117),(R (R Z7443 u64 64) u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩,⟨⟨(R u4 Z989 4),Z5352,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2024,(R (R Z6705 u47 47) u64 64),Z2024,Z2024⟩,⟨(R u57 Z3002 57),(R Z7644 u88 88),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5006 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1320,Z5526,Z1320,Z1320⟩,⟨(R Z2344 u110 110),(R Z7015 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,Z7782,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5103 u86 86),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1566,(R Z5740 u124 124),Z1566,Z1566⟩,⟨Z2671,(R Z7256 u64 64),Z2671,Z2671⟩,Z3615⟩,⟨⟨Z755,Z5226,Z755,Z755⟩,⟨(R u53 Z1883 53),Z6322,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2846 117),Z7477,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3831⟩,⟨⟨(R u117 Z1069 117),(R Z5386 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z6782 u92 92),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R Z3078 u64 64),(R Z7671 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4715 u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5042 u15 15),Z291,Z291⟩,⟨(R u32 Z1395 32),Z5557,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2445,Z7093,Z2445,Z2445⟩,⟨Z3420,(R Z7834 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5136 u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),(R (R Z5811 u120 120) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2728 53),(R Z7335 u88 88),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩,⟨⟨Z869,(R Z5282 u124 124),Z869,Z869⟩,⟨Z1928,(R Z6502 u92 92),Z1928,Z1928⟩,⟨(R u57 Z2922 57),(R Z7516 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3873⟩,⟨⟨Z1135,(R Z5414 u120 120),Z1135,Z1135⟩,⟨(R u106 Z2164 106),(R (R Z6826 u47 47) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3197,(R Z7691 u92 92),Z3197,Z3197⟩,(R Z4923 u15 15)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z5061 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1472,(R Z5582 u120 120),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3505⟩,⟨⟨(R u78 Z684 78),(R Z5166 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1712,(R Z5858 u120 120),Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R (R Z7423 u88 88) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3738⟩,⟨⟨Z940,(R Z5319 u91 91),Z940,Z940⟩,⟨(R Z1972 u110 110),Z6594,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2946,(R Z7602 u47 47),Z2946,Z2946⟩,(R Z4057 u15 15)⟩,⟨⟨(R u32 Z1190 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2204,(R (R Z6878 u47 47) u110 110),Z2204,Z2204⟩,⟨Z3245,(R (R Z7717 u64 64) u92 92),Z3245,Z3245⟩,(R (R Z4952 u15 15) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25370 ok25370)
