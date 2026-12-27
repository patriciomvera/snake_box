import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s20263 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 112156226453532) (lf 548875) (lf 548875)) (node (lf 11879620749) (lf 16846225512) (lf 11879620749) (lf 11879620749)) (lf 132506252353743) (lf 3514795)) (node (node (lf 918813498284261508) (lf 95663552102446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 87970459942926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16913244364) (lf 3211601)) (node (node (lf 1677910037) (lf 1144016568389894202) (lf 1677910037) (lf 1677910037)) (node (lf 8523341871) (lf 990879889018322966) (lf 8523341871) (lf 8523341871)) (lf 136905372803273) (lf 8926216220)) (node (node (lf 270365) (lf 138546787336276) (lf 270365) (lf 270365)) (node (lf 15638012103) (lf 103365099356196) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 136347495596037))) (node (node (node (lf 565253) (lf 123151745450012) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 7674539165976971395084) (lf 97318524477583) (lf 97318524477583)) (lf 14430134467) (lf 3227925)) (node (node (lf 5435957263) (lf 9372080992216517935150) (lf 5435957263) (lf 5435957263)) (node (lf 104465954029718) (lf 114358739402766) (lf 104465954029718) (lf 104465954029718)) (lf 8523538511) (lf 3318163)) (node (node (lf 14563942553) (lf 9372026955618059157562) (lf 14563942553) (lf 14563942553)) (node (lf 4094107681) (lf 7231844337501482516506) (lf 4094107681) (lf 4094107681)) (lf 1663147) (lf 95663149137925)) (node (node (lf 1351717) (lf 9372062999808240975958) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 127555160834096) (lf 1679437) (lf 1679437)) (lf 2072821) (lf 138547391594586))) (node (node (node (lf 1253511) (lf 1080987063388209180) (lf 1253511) (lf 1253511)) (node (lf 7583703081) (lf 108861046964236) (lf 7583703081) (lf 7583703081)) (lf 118761685926038) (lf 3227943)) (node (node (lf 14027202705) (lf 963869282075836468) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 6936696429023057936404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709555343520) (lf 3391859)) (node (node (lf 15944730714125) (lf 9372026965513663807564) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 7674701303260138422298) (lf 1613893) (lf 1613893)) (lf 16175194343) (lf 1035926877187244037)) (node (node (lf 3825541159) (lf 9371981940512506298464) (lf 3825541159) (lf 3825541159)) (node (lf 990906280989769868) (lf 108864402407486) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905641238745) (lf 918829986595848220))) (node (node (node (lf 9597722763) (lf 7600896323561772761134) (lf 9597722763) (lf 9597722763)) (node (lf 1532083) (lf 990874390923231246) (lf 1532083) (lf 1532083)) (lf 136903762043081) (lf 3522875)) (node (node (lf 46732801187861) (lf 9298239976024551850036) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860085) (lf 104463537258516) (lf 68723570860085) (lf 68723570860085)) (lf 130857454854342) (lf 3506557)) (node (node (lf 4228128791) (lf 1144027563506221134) (lf 4228128791) (lf 4228128791)) (node (lf 8486466154191170060422) (lf 990895282852429856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507124957392) (lf 1144026464464650316)) (node (node (lf 1400875) (lf 1130504671874973722) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 15571058792) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436586065756268) (lf 98962086723612)))) (node (node (node (node (lf 1204359) (lf 1135019264605519900) (lf 1204359) (lf 1204359)) (node (lf 96768433094796) (lf 78074720927756) (lf 96768433094796) (lf 96768433094796)) (lf 123709085556881) (lf 3227913)) (node (node (lf 113809185431691) (lf 1008901980485795886) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857885867424645268) (lf 7674638246268285353998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523620443) (lf 3424597)) (node (node (lf 3825410069) (lf 1008908577555562554) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 96767089967126) (lf 8523341883) (lf 8523341883)) (lf 893003) (lf 136348368306204)) (node (node (lf 6509830169) (lf 1117024657037197396) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 103365233573926) (lf 14564335817) (lf 14564335817)) (lf 1728691) (lf 117656670388310))) (node (node (node (lf 1613957) (lf 138546787287068) (lf 1613957) (lf 1613957)) (node (lf 105015105872015) (lf 6936696424625011425292) (lf 105015105872015) (lf 105015105872015)) (lf 48933972254741) (lf 3211543)) (node (node (lf 3288604689) (lf 8855274923874838855732) (lf 3288604689) (lf 3288604689)) (node (lf 8120639529) (lf 5903633724897170210836) (lf 8120639529) (lf 8120639529)) (lf 1843297) (lf 3457383)) (node (node (lf 6107144219) (lf 7896134317226884448332) (lf 6107144219) (lf 6107144219)) (node (lf 1441185969646010416) (lf 8560009910810986151962) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8389501005) (lf 1035923580733145134)) (node (node (lf 1351843) (lf 1117015860944044122) (lf 1351843) (lf 1351843)) (node (lf 12248998395249496195084) (lf 114361557975096) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8121147495) (lf 1144037459715145824))) (node (node (node (lf 1384581) (lf 1117019159478976540) (lf 1384581) (lf 1384581)) (node (lf 16174686383) (lf 127552744914956) (lf 16174686383) (lf 16174686383)) (lf 53332287348821) (lf 3522863)) (node (node (lf 10134659219) (lf 963869282344288308) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559963) (lf 990879888884105236) (lf 105016045559963) (lf 105016045559963)) (lf 16443580581) (lf 3375481)) (node (node (lf 33537319477269) (lf 1008919572671791182) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931139) (lf 118757591285786) (lf 13758931139) (lf 13758931139)) (lf 17114718439) (lf 1144013270325116980)) (node (node (lf 7046832169) (lf 9372081019704308629600) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139655) (lf 127556100358206) (lf 44535523139655) (lf 44535523139655)) (lf 136905574121688) (lf 95663551791132))) (node (node (node (lf 10403045515) (lf 9371783754641110941742) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 7010456380421731205134) (lf 1482805) (lf 1482805)) (lf 1117015867454570696) (lf 3440961)) (node (node (lf 810731505810817156) (lf 7600977394952135344186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107741) (lf 127553281785876) (lf 8389107741) (lf 8389107741)) (lf 66528037642343) (lf 3408255)) (node (node (lf 516129) (lf 9150621001731984375886) (lf 516129) (lf 516129)) (node (lf 5436416071) (lf 104464342564896) (lf 5436416071) (lf 5436416071)) (lf 132506722107568) (lf 1008919575154917454)) (node (node (lf 1400995) (lf 16845635616) (lf 1400995) (lf 1400995)) (lf 62127843434573) (lf 139104664395965) (lf 1135006070465789980)))) (node (node (node (node (lf 1597579) (lf 113255738097692) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 7231790286609372577804) (lf 1433647) (lf 1433647)) (lf 8855378520966094717072) (lf 3178765)) (node (node (lf 927820697673220230) (lf 1135002771931217966) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819308695) (lf 990895281644470286) (lf 12819308695) (lf 12819308695)) (lf 794703) (lf 3211609)) (node (node (lf 10268893333) (lf 1135009369000984634) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 104463671476246) (lf 140200551866543) (lf 140200551866543)) (lf 811051) (lf 810743599364210734)) (node (node (lf 15033704600) (lf 1035945568885227606) (lf 15033704600) (lf 15033704600)) (node (lf 6107537483) (lf 101166881374256) (lf 6107537483) (lf 6107537483)) (lf 8121131093) (lf 123154228576346))) (node (node (node (lf 581639) (lf 1080981565829988380) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 87970325725196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1761367) (lf 3375389)) (node (node (lf 10805715087) (lf 918833286070501428) (lf 10805715087) (lf 10805715087)) (node (lf 16711622837) (lf 6789095454835348815892) (lf 16711622837) (lf 16711622837)) (lf 123709890961617) (lf 3375473)) (node (node (lf 10403070090) (lf 1144026463994544204) (lf 10403070090) (lf 10403070090)) (node (lf 4765294659) (lf 96767358402586) (lf 4765294659) (lf 4765294659)) (lf 7584211023) (lf 837768490630152197)) (node (node (lf 56628003282983) (lf 1117019159478976602) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082829) (lf 104466221613116) (lf 114912724082829) (lf 114912724082829)) (lf 7986798679) (lf 1135039056419192944))) (node (node (node (lf 1646737) (lf 1144046255204073500) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 990873291411587086) (lf 16174686353) (lf 16174686353)) (lf 66526426865737) (lf 3473717)) (node (node (lf 10403111059) (lf 1080962874132348980) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 96766955749396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16376463524) (lf 3473785)) (node (node (lf 10478020867438799962124) (lf 963883575995449422) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 56630687948871) (lf 6789149504627947126816) (lf 56630687948871) (lf 56630687948871)) (lf 17114718383) (lf 102260621656069)) (node (node (lf 12416524455) (lf 9372081032898448162936) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 118760409858116) (lf 114912858300559) (lf 114912858300559)) (lf 1024123) (lf 1116988373152940060))) (node (node (node (lf 13624369291) (lf 9371864819434403758126) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 990876589946519566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 9150593986187843141784) (lf 3195205)) (node (node (lf 98966248267908) (lf 927843783860142138) (lf 98966248267908) (lf 98966248267908)) (node (lf 16980091067) (lf 7231817313704694988822) (lf 16980091067) (lf 16980091067)) (lf 16712016103) (lf 9059926021)) (node (node (lf 4228079631) (lf 9372062995410194464846) (lf 4228079631) (lf 4228079631)) (node (lf 5973286981) (lf 8560181050895361425440) (lf 5973286981) (lf 5973286981)) (lf 958515) (lf 1144027564110495822)) (node (node (lf 12550791339) (lf 16845832248) (lf 12550791339) (lf 12550791339)) (lf 62128917192777) (lf 1139548161054572732) (lf 102260219002908)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117005965339246620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 5903633720499123699724) (lf 34637770711055) (lf 34637770711055)) (lf 1728595) (lf 3211535)) (node (node (lf 1187857) (lf 9298194936729743179822) (lf 1187857) (lf 1187857)) (node (lf 12819161239) (lf 7305793436785970806798) (lf 12819161239) (lf 12819161239)) (lf 745559) (lf 3391835)) (node (node (lf 10805780629) (lf 9298167921729048674362) (lf 10805780629) (lf 10805780629)) (node (lf 4228325425) (lf 6493974574551758274586) (lf 4228325425) (lf 4228325425)) (lf 1958091) (lf 927837185984806917)) (node (node (lf 2617548835) (lf 1144031961552732246) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 108863462883376) (lf 13758980235) (lf 13758980235)) (lf 7852433461) (lf 131950321729626))) (node (node (node (lf 1630343) (lf 131948912263196) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 103363488743436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441748119) (lf 3522845)) (node (node (lf 11879456909) (lf 8265069185507607035956) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280857) (lf 990876590349172756) (lf 136901614280857) (lf 136901614280857)) (lf 123709823844560) (lf 3482023)) (node (node (lf 102264984453258) (lf 1117004865827717196) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 7674692296060883664922) (lf 13624729795) (lf 13624729795)) (lf 7449927727) (lf 98964972666932)) (node (node (lf 15503581351) (lf 1144046255204073562) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301325) (lf 118759872987196) (lf 121510062301325) (lf 121510062301325)) (lf 13872496543863466164280) (lf 1144052852273938437))) (node (node (node (lf 7379454317793767374980) (lf 810743596478529582) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482931) (lf 6789077437138304417806) (lf 1482931) (lf 1482931)) (lf 103972048137830297449857048) (lf 3391803)) (node (node (lf 14161240211) (lf 8855446060660679245876) (lf 14161240211) (lf 14161240211)) (node (lf 4094124085) (lf 990895282047123476) (lf 4094124085) (lf 4094124085)) (lf 108203214782563847118798918) (lf 3391869)) (node (node (lf 2214813711) (lf 1035941170838716494) (lf 2214813711) (lf 2214813711)) (node (lf 127008023044291) (lf 6936804522011184791584) (lf 127008023044291) (lf 127008023044291)) (lf 62129454063665) (lf 1116994971095728186)) (node (node (lf 15637749925) (lf 16845537300) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 118761215164496) (lf 131405532684431) (lf 131405532684431)) (lf 2072827) (lf 918833285130780700))) (node (node (node (lf 9887797105876965343236) (lf 8855364992568851546158) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859493557) (lf 6936696425724523053070) (lf 134702859493557) (lf 134702859493557)) (lf 138553499295948) (lf 3227975)) (node (node (lf 14429659287) (lf 9150512904345811009594) (lf 14429659287) (lf 14429659287)) (node (lf 4228341807) (lf 84672461881366) (lf 4228341807) (lf 4228341807)) (lf 136904835915945) (lf 102258473926661)) (node (node (lf 188431) (lf 123151745499220) (lf 188431) (lf 188431)) (node (lf 7047159881) (lf 118757993938976) (lf 7047159881) (lf 7047159881)) (lf 811059) (lf 126450682986501)) (node (node (lf 12685025451) (lf 16845946950) (lf 12685025451) (lf 12685025451)) (lf 101553901350691461164236816) (lf 140204511707326) (lf 1116994970222805020))))) (node (node (node (node (node (lf 1138821) (lf 1008918473160097820) (lf 1138821) (lf 1138821)) (node (lf 12685025421) (lf 5903597691702104670220) (lf 12685025421) (lf 12685025421)) (lf 132505178595473) (lf 3547567)) (node (node (lf 5301985295) (lf 1144009971320127534) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424759956) (lf 90169483231246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 138553499295948) (lf 3244369)) (node (node (lf 2214797335) (lf 963872580879171642) (lf 2214797335) (lf 2214797335)) (node (lf 1040447) (lf 8560009908611962896406) (lf 1040447) (lf 1040447)) (lf 136905372803241) (lf 126450682527749)) (node (node (lf 6509830173) (lf 139646433181780) (lf 6509830173) (lf 6509830173)) (node (lf 14027399365) (lf 114360215797796) (lf 14027399365) (lf 14027399365)) (lf 2007219) (lf 136348368306260))) (node (node (node (lf 1155205) (lf 126450682986524) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 990876589812301836) (lf 105015240155279) (lf 105015240155279)) (lf 14430134419) (lf 3277077)) (node (node (lf 2214731789) (lf 7600896326860307644468) (lf 2214731789) (lf 2214731789)) (node (lf 104465551376534) (lf 118756785979406) (lf 104465551376534) (lf 104465551376534)) (lf 712783) (lf 3514795)) (node (node (lf 14564139161) (lf 9372062984415078187066) (lf 14564139161) (lf 14564139161)) (node (lf 4094042145) (lf 7674566195271317061658) (lf 4094042145) (lf 4094042145)) (lf 137454927036586) (lf 95666437783598)) (node (node (lf 10773132748219717271556) (lf 9372081014206750490710) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 103366441533496) (lf 44535388872717) (lf 44535388872717)) (lf 16980549813) (lf 139646903238746))) (node (node (node (lf 1384583) (lf 1135030259721961500) (lf 1384583) (lf 1384583)) (node (lf 7583703057) (lf 114358605185036) (lf 7583703057) (lf 7583703057)) (lf 118761685827734) (lf 3309863)) (node (node (lf 7674638256168252850316) (lf 98962086985780) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124558541550600218) (lf 7010483405318030360596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1013430876934635680) (lf 3424627)) (node (node (lf 33537051025429) (lf 9372062994310682837068) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926090784102505085681668) (lf 104463939911706) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 17114734831) (lf 1116991671687872519)) (node (node (lf 3288670245) (lf 9298240000213807661152) (lf 3288670245) (lf 3288670245)) (node (lf 990904631520952460) (lf 114361960628286) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905641238713) (lf 927837185984806940))) (node (node (node (lf 10403029131) (lf 837765194242801710) (lf 10403029131) (lf 10403029131)) (node (lf 1466531) (lf 82472901722126) (lf 1466531) (lf 1466531)) (lf 136903762043033) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 9372026952319524274228) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 107762072190996) (lf 68723570860061) (lf 68723570860061)) (lf 130857454854310) (lf 3539325)) (node (node (lf 270359) (lf 8855446074954330406990) (lf 270359) (lf 270359)) (node (lf 8486466157489772093574) (lf 8560136014899087638560) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 132507124957360) (lf 113255335444485)) (node (node (lf 3959808043) (lf 1130507970409906202) (lf 3959808043) (lf 3959808043)) (lf 1071970524325265550) (lf 14020088513050675347516) (lf 1008905279020367900)))) (node (node (node (node (lf 1597575) (lf 1144026463994478620) (lf 1597575) (lf 1597575)) (node (lf 103365905563788) (lf 5682263784414951669772) (lf 103365905563788) (lf 103365905563788)) (lf 132506252353737) (lf 3260681)) (node (node (lf 113811198713999) (lf 1035923578652672046) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819308723) (lf 96766553096206) (lf 12819308723) (lf 12819308723)) (lf 794715) (lf 3473749)) (node (node (lf 5972893717) (lf 1035930175722438714) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 990895282181341206) (lf 8523341871) (lf 8523341871)) (lf 892971) (lf 138547391594524)) (node (node (lf 6509830161) (lf 1144046255204073556) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 104464745218086) (lf 15638077641) (lf 15638077641)) (lf 137455329755314) (lf 117656804606038))) (node (node (node (lf 122887) (lf 139646433132572) (lf 122887) (lf 122887)) (node (lf 131404458746023) (lf 7010483400919983849484) (lf 131404458746023) (lf 131404458746023)) (lf 12544308436063486623812) (lf 3227927)) (node (node (lf 5436088337) (lf 9297996781644673400884) (lf 5436088337) (lf 5436088337)) (node (lf 11511308765289616048152) (lf 6789077440436839301140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510288977) (lf 3309929)) (node (node (lf 50031738724379) (lf 8265069198701746569292) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441185969646010400) (lf 87971265249306) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1957999) (lf 1116988374025961518)) (node (node (lf 12148056227) (lf 1135030259721961562) (lf 12148056227) (lf 12148056227)) (node (lf 12249124496039062568972) (lf 118759604551736) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8121147479) (lf 1117019160351539302))) (node (node (node (lf 1646725) (lf 1135033558256893980) (lf 1646725) (lf 1646725)) (node (lf 132503030849705) (lf 5682263785514463297550) (lf 132503030849705) (lf 132503030849705)) (lf 66526426882133) (lf 3375413)) (node (node (lf 10403094675) (lf 9150548929844295155764) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 8560009907512451268628) (lf 103916399648923) (lf 103916399648923)) (lf 15637979301) (lf 3408249)) (node (node (lf 33537319477261) (lf 1080977167783460942) (lf 33537319477261) (lf 33537319477261)) (node (lf 918844288368394372) (lf 14765211674) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040911055) (lf 918836583665713157)) (node (node (lf 7046897705) (lf 9372081023002843512934) (lf 7046897705) (lf 7046897705)) (node (lf 5436465223) (lf 7674737355146901635140) (lf 5436465223) (lf 5436465223)) (lf 136905574121656) (lf 1008901980485435420))) (node (node (node (lf 11476787339) (lf 7600977388355065577518) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 7231817309306648477710) (lf 31339638464533) (lf 31339638464533)) (lf 1008925627905540248) (lf 3473729)) (node (node (lf 83572884127876) (lf 918836584605384762) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570810909) (lf 5903651740395191353366) (lf 68723570810909) (lf 68723570810909)) (lf 62129454243913) (lf 3441023)) (node (node (lf 1812127759) (lf 9150666037728258162766) (lf 1812127759) (lf 1812127759)) (node (lf 5973286983) (lf 7305793446681575456800) (lf 5973286983) (lf 5973286983)) (lf 974965) (lf 1117005966212005966)) (node (node (lf 1532075) (lf 1130506871703568422) (lf 1532075) (lf 1532075)) (lf 62128917192783) (lf 139105000128732) (lf 1144013269854748700)))) (node (node (node (node (lf 1335443) (lf 1008919572671741980) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 7674512144379207122956) (lf 34637904994343) (lf 34637904994343)) (lf 8855446076609906966672) (lf 3195149)) (node (node (lf 7600842263877932630150) (lf 1144009971320176686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416508055) (lf 103363622961166) (lf 12416508055) (lf 12416508055)) (lf 1040481) (lf 3227993)) (node (node (lf 10805780631) (lf 1144016568389943354) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044462) (lf 114359276273686) (lf 139650796044462) (lf 139650796044462)) (lf 614443) (lf 837765197128482862)) (node (node (lf 15033704592) (lf 1080981565830021206) (lf 15033704592) (lf 15033704592)) (node (lf 6107553867) (lf 103365904662576) (lf 6107553867) (lf 6107553867)) (lf 8121131061) (lf 123154362794074))) (node (node (node (lf 1171591) (lf 1144031961552699420) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 96766418878476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5973401623) (lf 3391773)) (node (node (lf 11879456911) (lf 8265060178308352278580) (lf 11879456911) (lf 11879456911)) (node (lf 16711622825) (lf 6936669407425293664276) (lf 16711622825) (lf 16711622825)) (lf 123709890961569) (lf 3408241)) (node (node (lf 12483518610) (lf 963882476483821644) (lf 12483518610) (lf 12483518610)) (node (lf 13356277955) (lf 6936804518712649908250) (lf 13356277955) (lf 13356277955)) (lf 7584210991) (lf 837768495663366196)) (node (node (lf 10846892702916925472774) (lf 1144040757645852762) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112713566560397) (lf 107764756545596) (lf 112713566560397) (lf 112713566560397)) (lf 2039929) (lf 1144046255673950320))) (node (node (node (lf 1384601) (lf 1135043453861691420) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 81373390077966) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 66526426865689) (lf 3506485)) (node (node (lf 12013723795) (lf 1116991671688183860) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 6936804515414115024916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15570862244) (lf 3187075)) (node (node (lf 10478020865789331144716) (lf 8855401038958056620110) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98530627489893313900199942) (lf 91270202834976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040714415) (lf 102263507599418)) (node (node (lf 15637749927) (lf 1130488178395004942) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 14765555780) (lf 114912858267791) (lf 114912858267791)) (lf 1040507) (lf 1135002771930857500))) (node (node (node (lf 7453250302387237781643) (lf 7896134300734210031662) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 84671925010446) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1117015867454455960) (lf 3227973)) (node (node (lf 1237015) (lf 8265069188806141919290) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 7674539171474529533974) (lf 16980091061) (lf 16980091061)) (lf 136905372803303) (lf 95666437472284)) (node (node (lf 221199) (lf 9372081009808703979598) (lf 221199) (lf 221199)) (node (lf 7047028805) (lf 108862389141536) (lf 7047028805) (lf 7047028805)) (lf 974947) (lf 117653516222469)) (node (node (lf 11745452171) (lf 1130512370738184252) (lf 11745452171) (lf 11745452171)) (lf 62128917192721) (lf 2089087) (lf 102260621656092)))) (node (node (node (node (lf 106501) (lf 1135020364117164060) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 82472767504396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 5839167571) (lf 3244303)) (node (node (lf 1140973581) (lf 9371981913024715604014) (lf 1140973581) (lf 1140973581)) (node (lf 104465954128038) (lf 7674728318260832927758) (lf 104465954128038) (lf 104465954128038)) (lf 8523571279) (lf 3440987)) (node (node (lf 12416393365) (lf 9371954898024021098554) (lf 12416393365) (lf 12416393365)) (node (lf 4228325409) (lf 6789122479731647971354) (lf 4228325409) (lf 4228325409)) (lf 1958059) (lf 927837189676056622)) (node (node (lf 11208532131) (lf 9371954913417183887446) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 114361021104176) (lf 13893198019) (lf 13893198019)) (lf 16980582645) (lf 136347495645189))) (node (node (node (lf 598057) (lf 136347495645212) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 990896381021896716) (lf 1450033) (lf 1450033)) (lf 119311441649815) (lf 3195173)) (node (node (lf 14026940557) (lf 8855364995867386429492) (lf 14026940557) (lf 14026940557)) (node (lf 1116994424494424216) (lf 8559982885914686996500) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1013430876934635680) (lf 3506545)) (node (node (lf 18143888236565) (lf 1144026463994593356) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 990895282449776666) (lf 14161600707) (lf 14161600707)) (lf 8523735119) (lf 98961684070407)) (node (node (lf 8486285992611741450374) (lf 1135043453861691482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 14765490236) (lf 121509793800333) (lf 121509793800333)) (lf 13872496543863466033208) (lf 1144052852743716988))) (node (node (node (lf 1138699) (lf 8264952088618760306734) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 6936651389728249266190) (lf 12550840499) (lf 12550840499)) (lf 123709622509769) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 9298167918430513791028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 8560136008302017871892) (lf 4094124061) (lf 4094124061)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 4228128795) (lf 1080977167783510094) (lf 4228128795) (lf 4228128795)) (node (lf 127008023109831) (lf 990893083829141536) (lf 127008023109831) (lf 127008023109831)) (lf 13577312605488510992464) (lf 1135009369605242938)) (node (node (lf 12416589993) (lf 1130488178931875862) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656582) (lf 14765654096) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2089211) (lf 927840484519739420))) (node (node (node (lf 9887797112474236461060) (lf 9150512897748741242926) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134702591025301) (lf 7010483402019495477262) (lf 134702591025301) (lf 134702591025301)) (lf 15034196172) (lf 3342663)) (node (node (lf 14429642899) (lf 9298086856935755857978) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 6789122477532624715798) (lf 516155) (lf 516155)) (lf 16712081641) (lf 5637373957)) (node (node (lf 516119) (lf 126450683035732) (lf 516119) (lf 516119)) (node (lf 13490512069) (lf 14765260832) (lf 13490512069) (lf 13490512069)) (lf 679987) (lf 126452763508820)) (node (node (lf 11879669901) (lf 138003474939984) (lf 11879669901) (lf 11879669901)) (lf 123709085573325) (lf 17114808510) (lf 1135009369000722460))))) (node (node (node (node (node (lf 1204357) (lf 1080976068271767580) (lf 1204357) (lf 1204357)) (node (lf 12684927117) (lf 6493893502061884063756) (lf 12684927117) (lf 12684927117)) (lf 123709085556937) (lf 3178761)) (node (node (lf 81605370723237347941498886) (lf 963865983809404974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002839869819446395028) (lf 7305658328797149446158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510305367) (lf 3293521)) (node (node (lf 3825410071) (lf 8265105217603160948794) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 87970996813846) (lf 4228341807) (lf 4228341807)) (lf 9150666052579047833768) (lf 131948911755269)) (node (node (lf 794657) (lf 1144037459110920276) (lf 794657) (lf 794657)) (node (lf 14564270277) (lf 96768163708966) (lf 14564270277) (lf 14564270277)) (lf 2056403) (lf 136347495596039))) (node (node (node (lf 1220741) (lf 131948912214044) (lf 1220741) (lf 1220741)) (node (lf 131403519221903) (lf 84671790792716) (lf 131403519221903) (lf 131403519221903)) (lf 117661905731730) (lf 3293461)) (node (node (lf 3288473613) (lf 837768492777685044) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 14765113358) (lf 1515577) (lf 1515577)) (lf 1040471) (lf 3359079)) (node (node (lf 1269787) (lf 9372080998813587701818) (lf 1269787) (lf 1269787)) (node (lf 3825606689) (lf 7969714100451206758426) (lf 3825606689) (lf 3825606689)) (lf 8389533805) (lf 963865986695086126)) (node (node (lf 1315073083908046852) (lf 1035951066443415642) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59928820162573) (lf 104465953177656) (lf 59928820162573) (lf 59928820162573)) (lf 2007221) (lf 139647037456474))) (node (node (node (lf 1187973) (lf 1144037459110920220) (lf 1187973) (lf 1187973)) (node (lf 11879702697) (lf 118756651761676) (lf 11879702697) (lf 11879702697)) (lf 118211594469526) (lf 3408175)) (node (node (lf 1543675923) (lf 1116991671688134708) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 7674566191972782178324) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 843875) (lf 3539315)) (node (node (lf 33537051025421) (lf 9372081008709192351820) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953832472922519257092) (lf 107762474844186) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16175194319) (lf 1135006071070359604)) (node (node (lf 3825541157) (lf 9372026976508780085344) (lf 3825541157) (lf 3825541157)) (node (lf 990906280989720716) (lf 118760007204926) (lf 990906280989720716) (lf 990906280989720716)) (lf 136905641107641) (lf 95663149137948))) (node (node (node (lf 11476770955) (lf 8264979110216524578862) (lf 11476770955) (lf 11476770955)) (node (lf 1466515) (lf 5903651735997144842254) (lf 1466515) (lf 1466515)) (lf 136904298930377) (lf 3375425)) (node (node (lf 83418980732527781374738436) (lf 9372062981116543303732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094074909) (lf 114359142055956) (lf 4094074909) (lf 4094074909)) (lf 130857387475110) (lf 3359103)) (node (node (lf 4228128783) (lf 9150593980134220103758) (lf 4228128783) (lf 4228128783)) (node (lf 1646665) (lf 103364830920736) (lf 1646665) (lf 1646665)) (lf 1085498367650955440) (lf 113258623877198)) (node (node (lf 3959775267) (lf 16845586458) (lf 3959775267) (lf 3959775267)) (lf 1712209) (lf 1711436586065756220) (lf 1035926877187244060)))) (node (node (node (node (lf 1204363) (lf 113255335444508) (lf 1204363) (lf 1204363)) (node (lf 103365502861452) (lf 5903624713299868942348) (lf 103365502861452) (lf 103365502861452)) (lf 132506252353681) (lf 3293449)) (node (node (lf 113811198697611) (lf 1080959575597465646) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416606359) (lf 7010591488410552565774) (lf 12416606359) (lf 12416606359)) (lf 8523620439) (lf 3490133)) (node (node (lf 3825475609) (lf 1080966172667232314) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 103364159832086) (lf 12819325103) (lf 12819325103)) (lf 909411) (lf 139646432673797)) (node (node (lf 10805772432) (lf 1144050653250650196) (lf 10805772432) (lf 10805772432)) (node (lf 15638143177) (lf 114360350015526) (lf 15638143177) (lf 15638143177)) (lf 2007157) (lf 1117010364258517078))) (node (node (node (lf 188423) (lf 117653784674332) (lf 188423) (lf 188423)) (node (lf 131404458745999) (lf 7674566187574735667212) (lf 131404458745999) (lf 131404458745999)) (lf 12544308436063486623764) (lf 3277079)) (node (node (lf 5436219409) (lf 9371783757939645825076) (lf 5436219409) (lf 5436219409)) (node (lf 12416622761) (lf 82473304375316) (lf 12416622761) (lf 12416622761)) (lf 6510288929) (lf 3457387)) (node (node (lf 6107389979) (lf 8855365009061525962828) (lf 6107389979) (lf 6107389979)) (node (lf 1441185969645944864) (lf 90170288537626) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 7584211047) (lf 1144009971319816197)) (node (node (lf 1482917) (lf 1144037459110920282) (lf 1482917) (lf 1482917)) (node (lf 12249124497688531337228) (lf 14765457464) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523800679) (lf 1135033558256893957))) (node (node (node (lf 1253521) (lf 1144040757645852700) (lf 1253521) (lf 1253521)) (node (lf 132503030849681) (lf 5903624714399380570126) (lf 132503030849681) (lf 132503030849681)) (lf 66526963769431) (lf 3391797)) (node (node (lf 12013707411) (lf 9371909858729212428340) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 87970862596116) (lf 103916399583387) (lf 103916399583387)) (lf 16443285669) (lf 3424633)) (node (node (lf 33537050976269) (lf 1117005965339295822) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 127553684439066) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 102260219002885)) (node (node (lf 11342766245) (lf 9372063014101892137072) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 108864805060676) (lf 5436465167) (lf 5436465167)) (lf 136905573990584) (lf 1035923578652311580))) (node (node (node (lf 13624270987) (lf 8486421103894734667822) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 7674539167076483022862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1117015867454570648) (lf 3522881)) (node (node (lf 810731505810817156) (lf 8265060181606887161914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107381) (lf 6493947550754970746902) (lf 12685107381) (lf 12685107381)) (lf 13282196226605859799080) (lf 3473791)) (node (node (lf 4228079639) (lf 9298239990318203011150) (lf 4228079639) (lf 4228079639)) (node (lf 7047028807) (lf 8560172043696106668064) (lf 7047028807) (lf 7047028807)) (lf 958563) (lf 1135020364117164037)) (node (node (lf 1400971) (lf 11811971120) (lf 1400971) (lf 1400971)) (lf 62127843434513) (lf 139105000128700) (lf 918836583665713180)))) (node (node (node (node (lf 1597587) (lf 1035941170838618140) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 990873291277369356) (lf 26941189316623) (lf 26941189316623)) (lf 8855446076609906933904) (lf 3244301)) (node (node (lf 927837190414786694) (lf 9298167915131978907694) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819259543) (lf 990896381156114446) (lf 12819259543) (lf 12819259543)) (lf 6107619407) (lf 3277145)) (node (node (lf 12416393367) (lf 8486511182484352008250) (lf 12416393367) (lf 12416393367)) (node (lf 4228358201) (lf 14765178902) (lf 4228358201) (lf 4228358201)) (lf 109412288176133264657432618) (lf 918829986595848197)) (node (node (lf 123156108083344) (lf 1117010363385856086) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893214411) (lf 104465416306736) (lf 13893214411) (lf 13893214411)) (lf 8389566549) (lf 126450683035653))) (node (node (node (lf 1237127) (lf 123151745499164) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 101164465455116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 48934106488855) (lf 3440925)) (node (node (lf 14026940559) (lf 9371864822732938641460) (lf 14026940559) (lf 14026940559)) (node (lf 16711622809) (lf 7010456383720266088468) (lf 16711622809) (lf 16711622809)) (lf 123709890896033) (lf 3441009)) (node (node (lf 12483518602) (lf 9371909871923351961676) (lf 12483518602) (lf 12483518602)) (node (lf 13624713411) (lf 7010591495007622332442) (lf 13624713411) (lf 13624713411)) (lf 8523735143) (lf 837768495797583924)) (node (node (lf 11745419427) (lf 1117024657037197402) (lf 11745419427) (lf 11745419427)) (node (lf 121509793849485) (lf 108864268189756) (lf 121509793849485) (lf 121509793849485)) (lf 66527500640313) (lf 1135043454465704056))) (node (node (node (lf 1646745) (lf 1144050653250650140) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 5682272792713718054926) (lf 1466419) (lf 1466419)) (lf 103971162662587912732344344) (lf 3309881)) (node (node (lf 14161207443) (lf 1135006070466101300) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 101165002326036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16376168612) (lf 3219847)) (node (node (lf 10478020867438799912972) (lf 9371909873022863589454) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217821735768226848774) (lf 7674638256163890004000) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9372026984762097385646) (lf 1080966172666970117)) (node (node (lf 11879653541) (lf 1130507969604599822) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 114362497499206) (lf 131405666967695) (lf 131405666967695)) (lf 1007707) (lf 1144009971319816220))) (node (node (node (lf 1155085) (lf 927837186790375470) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 6493974567954688507918) (lf 103916265447589) (lf 103916265447589)) (lf 12765696388194831515674) (lf 3260741)) (node (node (lf 10256777027746147745798) (lf 8486430117691059191866) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 138551150198964) (lf 990876590483390486) (lf 138551150198964) (lf 138551150198964)) (lf 132506789404873) (lf 98959536390149)) (node (node (lf 516123) (lf 117653784674388) (lf 516123) (lf 516123)) (node (lf 5973352521) (lf 990906277968871456) (lf 5973352521) (lf 5973352521)) (lf 974931) (lf 6040485893)) (node (node (lf 12550758563) (lf 1130531062436134972) (lf 12550758563) (lf 12550758563)) (lf 101553310987325458780586000) (lf 14093884496544902529086) (lf 1008908577555300380)))) (node (node (node (node (lf 172037) (lf 1144027563506122780) (lf 172037) (lf 172037)) (node (lf 97318524510351) (lf 5903651734897633214476) (lf 97318524510351) (lf 97318524510351)) (lf 6107603027) (lf 3178773)) (node (node (lf 2214731791) (lf 9372026949020989390894) (lf 2214731791) (lf 2214731791)) (node (lf 104465954128022) (lf 107761669537806) (lf 104465954128022) (lf 104465954128022)) (lf 745551) (lf 3490139)) (node (node (lf 14563877013) (lf 9371981919621785370682) (lf 14563877013) (lf 14563877013)) (node (lf 4228259873) (lf 6936696432321592819738) (lf 4228259873) (lf 4228259873)) (lf 2056395) (lf 927837185984806919)) (node (node (lf 11476983971) (lf 9371981935014948159574) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 118759067680816) (lf 13893197963) (lf 13893197963)) (lf 2040053) (lf 136348368306266))) (node (node (node (lf 79791760605869320014184452) (lf 138546787336220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688745) (lf 104463000387596) (lf 62125695688745) (lf 62125695688745)) (lf 118211661586583) (lf 3227941)) (node (node (lf 11879587985) (lf 9150512901047276126260) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 84672327663636) (lf 1531963) (lf 1531963)) (lf 123709823844512) (lf 3539313)) (node (node (lf 18143888236557) (lf 9298167931624653324364) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8560136011600552755226) (lf 14161633475) (lf 14161633475)) (lf 8523735087) (lf 98962086723589)) (node (node (lf 1384489) (lf 1144050653250650202) (lf 1384489) (lf 1384489)) (node (lf 990906280989769924) (lf 127555966140476) (lf 990906280989769924) (lf 990906280989769924)) (lf 13872496543862660726840) (lf 810743593928343580))) (node (node (node (lf 1006739467) (lf 9371756733043346669614) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 7010438366023221690382) (lf 12148170915) (lf 12148170915)) (lf 136904298930391) (lf 3473723)) (node (node (lf 1220629) (lf 9371954894725486215220) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 103364025614356) (lf 8389107771) (lf 8389107771)) (lf 108203214782563297027211302) (lf 3441021)) (node (node (lf 270363) (lf 1117005965339344974) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 101165807632416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13577312605488510992432) (lf 1135009369739460666)) (node (node (lf 15637815465) (lf 1130507970141470742) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 127557308317776) (lf 936862535504150670) (lf 936862535504150670)) (lf 2056379) (lf 98961684070428))) (node (node (node (lf 13758472331) (lf 9298086850338686091310) (lf 13758472331) (lf 13758472331)) (node (lf 103915996881045) (lf 7674566188674247294990) (lf 103915996881045) (lf 103915996881045)) (lf 16913268957) (lf 3457357)) (node (node (lf 963853893275631750) (lf 102260621869114) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 7010483406417541988374) (lf 8523341883) (lf 8523341883)) (lf 16712016073) (lf 117653515763717)) (node (node (lf 516111) (lf 131948912263252) (lf 516111) (lf 516111)) (node (lf 14027399367) (lf 127554087092256) (lf 14027399367) (lf 14027399367)) (lf 111830139851395718072385586) (lf 131948912214021)) (node (node (lf 12684976269) (lf 2056412) (lf 12684976269) (lf 12684976269)) (lf 132505178595533) (lf 140204511707326) (lf 1144016568389681180))))) (node (node (node (node (node (lf 1138823) (lf 1117004865827602460) (lf 1138823) (lf 1138823)) (node (lf 103365905563812) (lf 990869992742436876) (lf 103365905563812) (lf 103365905563812)) (lf 132506252353741) (lf 3211529)) (node (node (lf 96216999387275) (lf 9371909855430677545006) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 91268994875406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510305359) (lf 3342673)) (node (node (lf 2214797333) (lf 9298122885732774887482) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 7305658333195195957270) (lf 69823216705583) (lf 69823216705583)) (lf 909421) (lf 136347495137285)) (node (node (lf 6509830173) (lf 1144040757645852756) (lf 6509830173) (lf 6509830173)) (node (lf 15638012101) (lf 101166210285606) (lf 15638012101) (lf 15638012101)) (lf 2056371) (lf 139646903238740))) (node (node (node (lf 1351813) (lf 136347495596060) (lf 1351813) (lf 1351813)) (node (lf 105015105904783) (lf 6493974566855176880140) (lf 105015105904783) (lf 105015105904783)) (lf 48933972369429) (lf 3162391)) (node (node (lf 5435957261) (lf 8264979113515059462196) (lf 5435957261) (lf 5435957261)) (node (lf 8120639541) (lf 127552879132686) (lf 8120639541) (lf 8120639541)) (lf 1040463) (lf 3424615)) (node (node (lf 3959660571) (lf 927853679062138956) (lf 3959660571) (lf 3959660571)) (node (lf 11806195463340117327904) (lf 990879889286758426) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 7584194637) (lf 95666437832750)) (node (node (lf 12148056227) (lf 1080987063388209242) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386436) (lf 107764488110136) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523817079) (lf 1144037459580928096))) (node (node (node (lf 1253509) (lf 1080990361923141660) (lf 1253509) (lf 1253509)) (node (lf 11879702673) (lf 14765096972) (lf 11879702673) (lf 11879702673)) (lf 1777753) (lf 3457327)) (node (node (lf 1812111379) (lf 1144013269855010868) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559987) (lf 7969714097152671875092) (lf 105016045559987) (lf 105016045559987)) (lf 16443580613) (lf 3252619)) (node (node (lf 18143888187405) (lf 113255738146894) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868501719538221060) (lf 114359544709146) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16175194287) (lf 1135006071204577332)) (node (node (lf 3825606697) (lf 9372063005305799114848) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 14765506622) (lf 1695823) (lf 1695823)) (lf 136904835801273) (lf 963865983540641820))) (node (node (node (lf 13624254603) (lf 8855274920576303972398) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 6936669404126758780942) (lf 12550824099) (lf 12550824099)) (lf 136904298930329) (lf 3408193)) (node (node (lf 83418980840614172431630340) (lf 9372080995515052818484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 14765162516) (lf 8389107765) (lf 8389107765)) (lf 1908841) (lf 3383707)) (node (node (lf 270351) (lf 9371954909019137376334) (lf 270351) (lf 270351)) (node (lf 4899528773) (lf 990896382364074016) (lf 4899528773) (lf 4899528773)) (lf 132507124760752) (lf 113258758094926)) (node (node (lf 1433771) (lf 138003474546720) (lf 1433771) (lf 1433771)) (lf 53331750412365) (lf 1711436586065690684) (lf 1080962874132037660)))) (node (node (node (node (lf 1335435) (lf 963883575726948380) (lf 1335435) (lf 1335435)) (node (lf 103365905514636) (lf 6936642381429482881036) (lf 103365905514636) (lf 103365905514636)) (lf 8855446076609906966728) (lf 3326217)) (node (node (lf 783705509597364358) (lf 1116988373153300526) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819308711) (lf 101164599672846) (lf 12819308711) (lf 12819308711)) (lf 794711) (lf 3178841)) (node (node (lf 5973155865) (lf 1116994970223067194) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 990896381692985366) (lf 17114325179) (lf 17114325179)) (lf 909355) (lf 139646903238684)) (node (node (lf 123156108083344) (lf 1008923970718351446) (lf 123156108083344) (lf 123156108083344)) (node (lf 5302231115) (lf 127554489745446) (lf 5302231115) (lf 5302231115)) (lf 8389599349) (lf 1144031962157006934))) (node (node (node (lf 319495) (lf 1008923970718318620) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 990879888347234316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12544308434414017740820) (lf 3293463)) (node (node (lf 9731956877) (lf 7600977391653600460852) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 5903651739295679725588) (lf 12416622745) (lf 12416622745)) (lf 6510223393) (lf 3285391)) (node (node (lf 102264984453258) (lf 112156226519116) (lf 102264984453258) (lf 102264984453258)) (node (lf 1441185969377509408) (lf 91269800181786) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 8523751535) (lf 1144009971319816199)) (node (node (lf 1368103) (lf 1080990361923141722) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 127555697705016) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663) (lf 1135033558995271782))) (node (node (node (lf 1384593) (lf 1135039055815114780) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 6936642382528994508814) (lf 16174686377) (lf 16174686377)) (lf 66526963769429) (lf 3424565)) (node (node (lf 14161191059) (lf 1008905279020679220) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 7231862348601457147924) (lf 105015911276699) (lf 105015911276699)) (lf 16376463556) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 1144027563506171982) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 56630151028807) (lf 90170691190816) (lf 56630151028807) (lf 56630151028807)) (lf 17114718415) (lf 102263507550266)) (node (node (lf 11879653543) (lf 9372081028500401651824) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 114362363281476) (lf 5302181903) (lf 5302181903)) (lf 136904768684216) (lf 1080959575597105180))) (node (node (node (lf 11476885643) (lf 9298077843139431333934) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 7969687072256372719630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1117012018962432152) (lf 3547567)) (node (node (lf 98966046916740) (lf 9371864826031473524794) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100906021045) (lf 7010456384819777716246) (lf 139100906021045) (lf 139100906021045)) (lf 16175145191) (lf 3539327)) (node (node (lf 221207) (lf 9298276019115222040654) (lf 221207) (lf 221207)) (node (lf 5436416069) (lf 107762877497376) (lf 5436416069) (lf 5436416069)) (lf 958547) (lf 1144027563976278094)) (node (node (lf 11745452195) (lf 16845766704) (lf 11745452195) (lf 11745452195)) (lf 62128917192781) (lf 139104999932092) (lf 927843783054671900)))) (node (node (node (node (lf 1597603) (lf 1080977167783411740) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 81373255860236) (lf 34637904994319) (lf 34637904994319)) (lf 8855446076609772716176) (lf 3162383)) (node (node (lf 927837190347636870) (lf 9371954891426951331886) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12013854871) (lf 104463134605326) (lf 12013854871) (lf 12013854871)) (lf 8523571287) (lf 3359067)) (node (node (lf 14563877015) (lf 8855446063959214129210) (lf 14563877015) (lf 14563877015)) (node (lf 4228358193) (lf 127553416003606) (lf 4228358193) (lf 4228358193)) (lf 2056431) (lf 918829990421299246)) (node (node (lf 123156108083344) (lf 1135024762163773526) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980291) (lf 107763951239216) (lf 13758980291) (lf 13758980291)) (lf 8389566517) (lf 126452763508826))) (node (node (node (lf 1368199) (lf 126450683035676) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 990895281510252556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311441748167) (lf 3490077)) (node (node (lf 10805715085) (lf 927840485325258804) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280873) (lf 7674539170375017906196) (lf 136901614280873) (lf 136901614280873)) (lf 123709622460577) (lf 3457393)) (node (node (lf 102264984453258) (lf 1008918473160212556) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161584323) (lf 101165404979226) (lf 14161584323) (lf 14161584323)) (lf 7449927759) (lf 98961684070405)) (node (node (lf 15503515811) (lf 1135039055815114842) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 114361826410556) (lf 121510062301381) (lf 121510062301381)) (lf 13872496543863466164312) (lf 1144050653720461432))) (node (node (node (lf 1646761) (lf 1144052852273938460) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 5903633721598635327502) (lf 3959857203) (lf 3959857203)) (lf 103972048137830297584074776) (lf 3359035)) (node (node (lf 12013756563) (lf 1144013269855060020) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 7674692292762348781588) (lf 1548349) (lf 1548349)) (lf 57731273252903) (lf 3375485)) (node (node (lf 2214813719) (lf 1008919572671840334) (lf 2214813719) (lf 2214813719)) (node (lf 118211393151171) (lf 96767761055776) (lf 118211393151171) (lf 118211393151171)) (lf 1974385) (lf 1116994970222804997)) (node (node (lf 12416524453) (lf 16845488142) (lf 12416524453) (lf 12416524453)) (node (lf 113813078204559) (lf 127556637229126) (lf 113813078204559) (lf 113813078204559)) (lf 1007675) (lf 837768490630152220))) (node (node (node (lf 81000833945388945089052676) (lf 8265069182209072152622) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447573) (lf 6789122473134578204686) (lf 103916265447573) (lf 103916265447573)) (lf 139103322218701) (lf 3211591)) (node (node (lf 118207768879251) (lf 8855364999165921312826) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8559982887014198624278) (lf 1564735) (lf 1564735)) (lf 136904835915977) (lf 98959536390151)) (node (node (lf 4228046863) (lf 1144031961552699476) (lf 4228046863) (lf 4228046863)) (node (lf 7047094345) (lf 114359947362336) (lf 7047094345) (lf 7047094345)) (lf 974899) (lf 8926216276)) (node (node (lf 12550758539) (lf 16845865020) (lf 12550758539) (lf 12550758539)) (lf 101553901350691461298454544) (lf 17114808558) (lf 1080966172666970140)))) (node (node (node (node (lf 303109) (lf 6040485916) (lf 303109) (lf 303109)) (node (lf 105015240155303) (lf 6936669403027247153164) (lf 105015240155303) (lf 105015240155303)) (lf 6107619411) (lf 3195157)) (node (node (lf 3288473615) (lf 9372062977818008420398) (lf 3288473615) (lf 3288473615)) (node (lf 101167016493206) (lf 108861181181966) (lf 101167016493206) (lf 101167016493206)) (lf 1040475) (lf 3539291)) (node (node (lf 12416458905) (lf 9298239979323086733370) (lf 12416458905) (lf 12416458905)) (node (lf 4094107697) (lf 7010483408616565243930) (lf 4094107697) (lf 4094107697)) (lf 2056363) (lf 927837189810274350)) (node (node (lf 801734203301724323) (lf 9372026971011221946454) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 927853687049044106) (lf 14765391920) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712114357) (lf 138546787336197))) (node (node (node (lf 1187975) (lf 139646433181724) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 107761535320076) (lf 7583703087) (lf 7583703087)) (lf 118761685926086) (lf 3309861)) (node (node (lf 14027071633) (lf 9371873829932193398836) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665770) (lf 6789122476433113088020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123709823778976) (lf 3359091)) (node (node (lf 33537319477275) (lf 9371954907919625748556) (lf 33537319477275) (lf 33537319477275)) (node (lf 945866985711370435) (lf 103364428267546) (lf 945866985711370435) (lf 945866985711370435)) (lf 7449731119) (lf 98964972716084)) (node (node (lf 3288670247) (lf 1144052852273938522) (lf 3288670247) (lf 3288670247)) (node (lf 936861435992506508) (lf 107764890763326) (lf 936861435992506508) (lf 936861435992506508)) (lf 13872496542763149099064) (lf 837765192095219740))) (node (node (node (lf 1812045835) (lf 7527109347266800336942) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 7231799294908138962958) (lf 12148170899) (lf 12148170899)) (lf 123709622509721) (lf 3506491)) (node (node (lf 46731190542357) (lf 9371981916323250487348) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064504349) (lf 990896381558767636) (lf 33539064504349) (lf 33539064504349)) (lf 128108608413863) (lf 3473789)) (node (node (lf 2214780943) (lf 1135020364117262414) (lf 2214780943) (lf 2214780943)) (node (lf 8486430125394151096454) (lf 7674692299359418548256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13577312605488510795824) (lf 1144016568860000314)) (node (node (lf 15637881001) (lf 1130491477735243802) (lf 15637881001) (lf 15637881001)) (node (lf 1071971074416656526) (lf 14765719640) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2072701) (lf 963869282075574300))) (node (node (node (lf 13758505101) (lf 9371873826633658515502) (lf 13758505101) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 990879888481452046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 138553499295948) (lf 3490125)) (node (node (lf 1253401) (lf 1116994970223018042) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 7674566193072293806102) (lf 516143) (lf 516143)) (lf 16712016041) (lf 6040027141)) (node (node (lf 1318945) (lf 136347495645268) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 101166076067876) (lf 14564270279) (lf 14564270279)) (lf 2056437) (lf 131950321729620)) (node (node (lf 12685025445) (lf 15570108515) (lf 12685025445) (lf 12685025445)) (lf 114912858316945) (lf 3416479) (lf 927853678659469340))))))
set_option maxRecDepth 524288 in
private def p20263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198c33d46a18d421aaa321c6a10c8518fe350863e8ce31b54338457d8d8a15f2307c6bf0af900f6307803c8c1b183401e46078c0e00f2302c60500790afe2eb82be8583175c16042c58bae0b122f0c5d10bc1179e2e885e688eb175423a4cb3806632ca629c03318a5328e1fe8ca289af176426b4c5d83ce317236cc5db0db10a2601c8288986317646184c1f8bba307a074c02501d106ee01b81ba86c300e41b0435f80720d7a1aec03906b90d8e01c83628bf7176c2fd45f78bb617da2fec5db0bf90b562ee82d48103008c04040ef804a03ba075c02501d5024e0198092812f00cc04b4c01804a300207ec03501f902560198094811f00cc047409180660242076c02501d903c601280f0869700a41a542d18bba0b42169c5dd05a517c62ec85f08bdf17642f745ed8bb217b22f5c5d90bd532d60198cb4997b06145ab4b8f815a0da41fb406d811e01ac0368522971b2e3c2ac8b8c97432e845ce85b517210cee1b0833b0b15286650c8aa902822baa0fbc1f703ea162c65dc4210846006222cc10b0042116265ccb6517460c945c9439f802a00341cf4cb78a6a136a65ac0b507a232ce03680909963167427d85c8995f124c24f89aa995b151427986e495bf2b7c650c03908852e2e54b821517150ad615a8ca097f316745fc84ce995732ac1928b31027a28ca655cad502762cda654c441194f16042e64adf8886110419d835e947728ec56f814716cd065e090819693d711944f54a238276051c5114ca5822e04542e64ca38a8a0e541ef4ca18566016264fc5030566172a526ca65140605045264c9d964e2c040b58a7e9937001c0048130993306040c28842992f15141fe8566880715142018566984717446114c958b0210e42e645e38ba2178a649cb8115ba09ac5d14c918046009c1064c8f97ca0caa2f2c5d10bc92fbe0f18bee991b07e42914c8b83022b345188141165532262a284010acd321e27985410ac5308e2f186579846195a642c30105fa1c4a641c303188128a650f8a2902822c7250fc13b028e287a640c6e30cda0ca2620c5d11882178a22cc42908b110de21b858a98ff095c1364c798b3e31e263ec51b0acd31ee323865c9807300c2be4c79804a009c12c82b105091ebe3d7803c98ef00f43d7807a98eb1514200856098e700a46324c7188261992636c45d0b91319e130829a98cb167427d84ce93eb176c2ee822306251826363860900790fde1fb8c67007927ce10f81ba8aff1cd42bf85cc8da71a3c313c6d30c4d27ae23380588aff047c2bf46c18db61b042be445988b20394348c6910c3f1b5430f445986e211623d7c6130c0d1d7620680588e8f00d401b82a28d871b3c361857c8c9b1b6c32646938d8e1a4a30bc6d30c2d184e36a86128e6b04842bfc0bd00b1135e63885170afe319463684fb0ac6158426785cb09a2076c060802900b2305c26b85dd13ee0b9c16e81ad0e69135e28b84e3007217743d7875d09ae0b640d6874689af27d44f584d713e531c628b857f0a0215841c485c898df02fc02c4c6d89f615fc2e481230b9531ae23e89fc8c7700f40d2863b0c0d182e01e860b0d29319e633860898d31a4c633c6c70d0518f6363863c98cb145c2bf84fb0ac607fc2684c63816a0162630cbe50651317e0918058826b1774099c135001a04ca62ec2490a8e08d262dc2a30536034408a80fc832b02fc0ca805508290c462ed855106211986330866f0d3d316609181db0182016262bc66f0cc11aa635c86a88dcb0d6c27046578dca195c2fac5d30bea15dc15f4c5588261b5a604c5d705f604b462a82c10a26302262ac2fb17cd0d46262835098a702cc04846ad8c1600f232ac6a10ca9145635685148db3150c2fb45ff8bfe1b62628c3e90abd313e0f88522989b30e429146978dce1a5a5f6c35b032511b62ee8bec88d311a402a846c9897177418785fa9893177418785fc988f15142914c45873a0e6c00c4c438ba61784620c649187f174c2d685350be930f62a5835b09c930ee1ca8c1c8bf316544624311862217e234ec1d3039a1342300c6010d391a6636d869898730e641cb8018986f00540984c3580e20cf406c801889bb13743754c338bba098416a467d8d7219f2618c4770bdd30be2ae8c2d8db21b6c3594c2b8a5e30a62e985f48d4f2da457081471479192661186e48c07180c32444dd8d9e1a9a1a8c35109b9309e09182ba984b1a5c611c6e70dad191e35c86468c171abc3054c2184ca162c06a829c85130ccc1af427f84fe160c14440cf817a065a066c0cf019a162a60fc25b05a12dc612c829c96db00942cf80f0867300e419c839506b92dae5b58b7106ce2db25b5c36d06e62daa60ec5dd03d6148a60dc54b18330e542914c1383ce304a60bc03703a20162074c0cb01d1305608f818c982715341194c1196fa15645bb4c0f859204ba606c0b7031918ee36a863a9817047c0ca4c098af611d2603c5d90b4217b2602c38b00b1300e36186cf0cb5300606480ee97ff01342354bfd8aa60f8a209c6e70cad103e207805108252fee377832d0cdb180c3364bf9870a17225fbc2610b152fd62f3850b057d2fce2ee826105a12fc637486598db619625f7c257057d2fb613081f105a12fae1c3850497d3164c15385ba97cf175409682c297cb19945f1c6e70dc9064e2a681b909c906460c8804d0325) (ReplayFast.packedGroup 6 0x35fa02dc18f00fe155c6c2805b030a2a040b9817916562c140688cb701fa06960298d3480b7063c2ed8557095202cc243825303b6016c51a8a31064212bc51c8a4303f235fc1e8854f0a45016e0598557090e094c0e781d5037a063c2758187169e2d4c0d2861500f2016c04744eb8166155c2438253039e07540de818f00f618542758b4f16a6069631e8199034913ae0598557090e094c029805700fe12a425784ad0dce35fc2358bd8890f154411185fc87e3123c439424384a6076c0ee85ce836314641e0407f80fe063e25481908313104c332832a80ff063c1218241047e32dc3738ceb036201fc1f88189030e121c0e881df03ae2e3401784af17ba2e0c0cc87cd003e13ac31d43f180a6090c120823f16ee30441f583f103be074c0ec87190e3a2d745a98b4f03323624668407f8362063c11f8cb70dce33ac2ab807f030a2ddc60883eb09561c6c38f8b79071a065402c8cc50a0901fe0d8818f047e17dc28c851b196e1b9c0c2807e890f0c942578ba880ff08ec5bb8c1107d60fbc435807f077e0d5626582088363063c121823f0bf632dc37385570952103c1d081850362105405a80bb150228c402e80790c22185c248808483630e2c1be838916fa10fc5bc84430b0217241488b5d0b6a223c243887a832b171c282418f996e1b9c2ab84a9031e35fc0ca8b9d0712105405f8cbc831f32dc2ab84a9030a36140d883f3031d06c665b81851b0a0d542ab84a903620fbc0c743558aae12a41f5818f831e2dda0d8ccb71b0a06142fd85570952063c5bb84a90aae063c21883f109562de46c58253009a02e40598a311502006c015805d00f21854308866f0c2e02140bc8b0508762dcc148829906aa2d745a981b11b1218226c5c053037a076c0ea81cf16ba2d3c5a9801f033200bc31d8d89821204145668b051b0f0324075418f817a063c1294d85830a12a40c88b569b0702dc0cb4c2f8a4a30ba6c0c36d0c11065625484ad032a2d5a6bfc0c1082a015c1294d7d8a4a165c17385e289c715340dc84e28cd71aac3354d7b8b4617c26bcc3b10a4510d608580c5086a03d26bbc6830c5718ac07a40d781ae162a6bac0c501c935ce12c858a9ae310ec07e4d6f886211aa6b6c0cb01d535ae146858a9ad30a5c2c5463f80c60202312c63f0c49186630986189acf099400c408580ba02126b2c061015e02422facbe3082617d22b9c5730af2358e6148d6197e20afa617cc2f0bc135066228d409abf1a242dc4d5d8a0e30a2601cc030d5d2d5604f809d16a92b3e05580a114e91a8600e8021003e2b3a342c6a10d09356e059822313ea01b26acc5910b26231a6abccbb088116262c484408437078c10d4d5580c2023a36ac37b0da9354e34486ea9aa30b9c2f24d4f85ca0caa6a5c1eb1a9634aa6a6c11d01e1352e2c182d29a6709846994d49863e2d726a3c0b1012935162a58d43836e13926a0c54b0a4534fe03181309a7b05ac53d4d3b81c209ba69cc58f0bc9344e130830f1a26312269bc25705b20b0269ac04d04a534ce18681f105a90eae1c883aa8da7115c06286d301e934c634b86309a5f03642128011026134b62cd85c89a570bc42f64d2987421202693c2e91a31349606880fc9a4704cc58f4ccb8562332a690c19102662caa68fc54f1891344e28d82d48b3f167c68946e58a961b9268ec0e110a1346e17086ae999709646654d198b2a179268bc5a30bd934562cd85cc9a270ac42e64d1183ce082a687c1e7046934362d2858a9a17079c2914d09835a0a1a683c2cb0b1534166228522850316941404d0387f60e54677c54b19dd26262d284ce923f06b426848e1810614fc10d48a98b1e16544c442eb85d6238416f891e85d70bac17188a8831f014c0c74d01809a105a67fc25b050533f6164813299f7187c3034cf9835a1352168c1eb05a133de12d858a99eb1ba42ff85e099e701ac04b4c1f83d6307a678c11f00b133be1ad83da99db0cdc1a54ceb8a9217da674c5990d85339e0c88b6899cb19242f14ce38d1a1b82670c5e318aa0b0266fc67d0d15337623b85ea99b7055c5884cd98b4217aa5fcc4fd17f1335e034808e99ab17fc3654cd3824611ca668c60d0c8606ca667c11b01d933360348096850306b41404ccb8b3e0a0a664c0f50c4e1812663c5a1099d33162318cc38b3a1732660c069012104be068812e997f0fec1ca83da996f15442fb4c778a52178262dc18116f12fd605a809497df02fc0c74b8f950205845314a1f8b36172a4f9c1dd0a091b9e2a785f68db702cc04a43dd8a320f7236ac33306c11b3e22585b68d9b00c45c746c7803631da362c5d117e901b6019806c8d7f1d1c62d46b9898a32da35bc149143d1abe2eb8bee8d4b00dc4f946a380c6303a161c5d70585038e00e80e289b3131426c41a5803e06920d1c01f03450d160108344868700841a1434780420d1a03cc01b00f101de00d807680f7006c03d40f5805a03d2073c01d01cd02160158084836700bc0d940e5803a03921a9c03106a50d56018835489b7131426d46338db618ca307c6e70c1d19e637386a48ceb1abc33a46738d8e19ca320c6c70c8118ae363862a8c431b1c310466f8d8e19e231cc66f0c711a36351868c8cff1a8c33f46378d4618da28ac6b90a291aae35c86b68d131b3c366464f8d9e193a343c6cf0d11198e33186868cf7)) (q (ReplayFast.packedGroup 6 0x9ee13d8dd09bff154c66b4dfd80ae01441294dfb8b3a13426fcc54504a537de2a285649beb11742214df38166335a6f8c0bb077218fa505c335069501c60ee8a0a80df01c403785229833151460c4db184ae1abc6d8826e98df044c6374cf78bba33da6f7c395194608746f6c0b300d90e3e1c783a69bd708fc2ae4cdd8b3633726f4c443192a10fa6f3cde712aa12744cc4de7894612644b0423782320632117c2370a3608ba6f2c1a9033d378e0588cc09b9f14946684d7580fa07b403947af8a82138236ac1011ae9184e6e783cb0c251a56356869508ad0ce61ee86d506660ce42a583de81b30d2c199833507b5035e06c80d680ef017404d80768c5b06640d9435d86fa0f4c1ae405f8282017c05387af1ba502461e98090886b12cc0908472868f10a419884350c5a0d1a6eac1231ba9378605b80809a1b0964686433386660dec1a54ddf870a11aa6e9c0a7074601da337c05f00ed184e34186810cde184c6e9836906a537760ef80589bb713ec2b14dd9970603f214ac2950b15018603080af0101375e06480fc9bab077c15d4dd3800201da6e3c0cb1b8d36060188d80800b001400480588007000c003805896db2db40754dd1819a03aa6e7c36907960fd26e6c04d00a211ca6e5c0ed16db2db4066406787760d2a032c06500ce148a315c0c50c55372608b8d249af7008c05b805887a30f441ea85228cef0d9c1988353068619c433b45fd8a9e17f2357c2d905f21aba1ecc58f0bc50f5e1798d7a844b0f5c1ec8522843b087411285228d230e84040426b818e09ac07140e581ca1a4422a4dc7823a03aa5ffc05117fd30160dd800f011d075e0ef81d709a1282e0608c0484f709ec6d346b78d6e282c09f8a0e87e7028c1f94d55815e35526e2c283053a361e0888d869b87046c6b64dc18166088c1294dbf851e343a049c0610125116609d80c708b10b1628a865d058936f6027804d057536ee02a8057057536e6089818c9b6f04640784db58582053c31b865e9b67032c0774db18826192a6d7c2a71abe30fa33ac00d010118b633a862c9b5b0b1428984749b5709442b34da9824e243a6d3c11b01e12a763748659058113ae05d84ea950706ec14f49d78a02158248fc12912111e160958d368e87030420a473b98e20cb2305c52f0b4e30a2266c5a5123d0a5e016829714c510f63058454852f0a5c2d2843c8993045c21d84c786fe11ba21ec29700622a7c21e8aa3022e10ec1bf859d08dd10f66008a53005e2a1c1498a8f052e131c214843d1539131e39d826b150613242ce8aa70b6a1e1221ecc0114a60a5c2ce84c7154e0a5c0178a8705262a3c2da87850e8610a41358a9d099a2a0a14bcda71502044c0178a8700622a7c4eb8299052e0a4c610843d01f9369e0178a8705320a4c54b831b151d10f621e858a9b4b098414e4da389aa076426740e9823a03a26d0c0b119ad367e05e81969b3b0e541fe8cee9b370e8423d4d998b3634aa6cac54109e615826c5c2ef1a2d31fe2a18c4897ef044c07e4b758bfe35f23eac5e119aa16da3e8c7d118961f524ffc18516e927b633c86d68fa71b7c355855a8fa3127c3e447c786b610fa3e2c4e70ab51f060968b4a8f7b17745fb46c18fa609b62d0826c8d6b30a428782be884f193c34486c304de109c2dd46518b721a2435a460f854e31fa27ec4ef0a821582136c26d0f9e1f2424f86d90fa909b66038cdd0f8213f43e887c50f92175420e83911b2a1b0427487cd099e13446cc834103420b5c2938d8b05e634ac0ff87bd0f7e0a9c12b826d0ca2192c33e860f074e15644f646c19b2a1f243e2841d0baa13f43e88d8b13fe1f1c3e682f31a561ef43df82a704ae1b046ccc5a71b31365627387c90f8a10742ea84fd0fa2362c6ca87cd1b360bcc69587bd0f7e0a9c67587d50b4e0bf42dc8d539aa630a26cdc52f1b3333ac3ea4d9589ce1f1e3e885a9098a362c1798d2b0f7a1efc15382570d831b0436585b889fb1f246ca87c708ba13f46c94d9799da0d2c199843e89fb172427884fd0b9a1b9c2fd829115bd365624b84950faa1b9c3e14d93893e1f52667cccf0b99364663883289b1b176c6b94d8b9b1a362c3de4d8d9b1a1f4c6c7c2f3180d36362ca87c49b1716643e24d8983020c0c5fd8c289b0b14946bfc2e90bcd357e6af86ea9ae304845f74d3585622dc2668c59705c2178a662c11d08d532f62ca85e0971b034c06a85c10b1503de009800d01ee355a0d1c26b03452e0e06a80d30b152d4e03080af010235940478b4f872a21ee2a98d0a90e702c40c6471f822e35c2073c0c501cd1c7628c83be8e330ed4291463d84ce07d4169463b823203aa308c01b014e18121f9c14700f50fc6309807887c3169426a43dd87ba0f8203fccb704a5016e03f805b047e32dc373849107e1016e0c7807f0aae12a402d83a107de32dc1f9861116ee2e6c2568bd9034a11aa308c4a90dce103a1f9c05100ae094c5ab8b9b095a0e245ce418b8182105a02dc18f00fe155c254805b07e612bc2568cb70316184402880570712094c5cd461188d6014c0268253173e2e6c275c3b9082d062e5ce818b17b10fce2548b5701720fcc5bb84ab16f232dc129848780ae014c23543f3996e062e05c85db04a635fc0fd80570a9e35e420b405b831e155c254805b03160fcc5ab8a3116ee026c54084870dce) (q (ReplayFast.packedGroup 6 0x9bc20e89c31a76216a4e1c6d90c8a236474d826e91b323644d38d3b10811916755864513853ace3fa81911d6304cc749c18102522caa731cb7b15ce051c52349c39b1e398c48c46458db232dc7558e93083a270c6c788430c8a22524e1cd8f13853a4e7558e9313553abe23e8b5a9d573a446258eaa9d5b12744b14c81854e3202755c6d9122e32dc4328533047e164461784e919d62452754c1811d4f049c5954e918bbe1f0623e82bd1d2204cc3e088349d4b2a4c0bc8b0c9c7f07ac16a4b5b832216cc4678835054e03840c08e3f16b5229e16b82e71bd6229a751c2fb05853a8654a8b0f02be2d9a74fc5910a52178436b86971c4204947128c090fe93a761fe8e49872a0efa71cc2db1c7134ee16d812b083a164412b8e491a75216e322885a9d37176c3f182a71c161f2c5a78e99893a204a74bc2f11b213a560938b1c9d230af40c08e909d2709642ed82f31a12046c1404645847e1912723c06f1c6528760a68a1c84df20d446782a704ae0bec137469b8b221a6c46c884105ca391c69d469b8b223a4c16d8e411ca21a6c3278d3b196e216a749c7e3054e382c65b87ca865f0cbc168c261061e0bc41684e91832204cc0938b26961708fc5854e8f85f20b6415381890d5d397e11f8e5e9d1b0a9c7054e5f8a66157a482c029004e13521c3c3871b2d0cbe2c88909122e229c1538e5f0d12193472e8905122a0cbc65b8864865f08fc29982ff1d1a1acc35e86990cda0cbc7104e8d8a4e31442ae88f309ce1b9272fc6690d36388465b8865047e397a669cdbb19a5109e20d842681b703ec21180da9d17049c0c081508af3104c2bc4e8986f21a52743c0e1029d39d616e8e749d0b13c437245798a2215e415f4e83825a049c41f4e819b0e34d273fcb6705922d8273ec0e10e9139ee2a983de9cf3165473ace750bc939de29f85149ceb1b5c604c4130d2e0b7460444e5806e00e42724e73847e14cc729821b02b20cb2711c52d1c4539c636e85e49cdf0a44220432f847e0cba736c1251a65053e0c08129029d39ae0928e249cd3066c0dd4e678a5a13a42d484da9ccb08fc5614e63861e307a730c2e91c05038e06380e2885f0074010842e9cbf05d4197c15d065d397627485a90b710dae274836a9caf049c72b4e5b85b608fc71c464582560b6c17c85331c9a1914333821b02ce0cb272cc15304e2193c31a4e37898a38da72bc2fb1a6d1a3606680ee83df098c0f74661825a38843308d368ca71a343294e5587d20e3a729c2f903c60b0a69dc2a71a75394616d82f903c6393e0958e410cc20b0a71cc1e305f238e22d5c5910b55393634c86591c9711d428982c28c9b16443264e3d8a6238f2724c6cf0c95391e72086970c9534ee12b8d3a8c1f0b643074e458d2e104c6044e4380c604da720c12b1c4136b60dc829e8d9f1a5c2098dac8b5716ac3674e3f9b7a369c60a8ac89c7b0fa42ad4e378b621b0a213c44b08590ece2c8842686970e141a5433583ce0cd40f3837b035a0eca19ac37b066a38da71dc0270046083a71cc1271c7125e620e812d072225e45f34e398586104c3328ac29c6f0dec2668387069538d61ca83c09c67035c09c4d098b4a3422718c2ed08d918ce31986669c5f36f460a4ac385fe06041964a2b83022c7c5618141145538b656c8a37028e2d82715c32314b538a60a68b608d9b0f2c366426f8b320384172826e9c4f0c8452dc16302ce296a53bca5915f605e453b4a5982c6059c52c4b1b82862c6a712c1eb04b60bb41694c1f85da307a628c53118a1388e274855c9c43107430c4e1f825206045574e1d83022afa70dc1a51c2518661c8847481031864042406580ca020219ac3350a450ef628c83bc961714cc2ae4a9195222d840af8b0a88db0c342364c37802230da70cc129164d198e01e866307e9385e02886b180aa0632326c5ab089616ea137c18104de0cac326866686b300e41ac801883a307440dd46798cf21ac270ac11701f9384e05e818c9c23035c0984e0f883a11d219ec33d0849347668e88e298a708c462982389c1b06d41174da39b4614142674e09878a0f040148c3897d70044212469d8d3a13445f584d493e707fc26884d5070e27ca702cb65167e056454941ef83de06d40cf4d5f8b4e163c33386650bfe2f8c6ae85e286d714cc1b5463d9a3618f229ccd5f0c150b160f185390bae0b126f5cc490a3638226ebc6d70a1e38126c8c1eb17e535d613082d29a37003c00981308ca319442ae4ce599ca30a23aec40b0eb9334624f897c98ab334462a8d1a8c5704043154613814e184a0fbc5dd03ed0cee01c833a8ae70b646c8436b8a4a37aa1a3c36b068d03de02380f68a1b14342b94c6f806a31ba135c10904d5068e0e281a2832b077c0ca4d6d870a11ba6a5c3991ae904460888dd680cf0e140334cf985e2352a042c09b01092d560508b54959f02b456746b98b5a1ae2352c1cf0d491efe3e887be852f04646b640af80560a5a049c0af01250dee2d28cf885130dec1444e0b85b208fc6c84c8185ce08fc6408d7c9c130c3c5f949798cbe180423a494992f21b9c24e89488c1f164c30743b39a160ecc10440e5821603926c8c2f91b221aba703c2491a21381620982be9c070604195450b893e25e2283c5070a16358a62fc38d08e509ee0ed8c5e8237046c13d4e01871211ba6d8c2d91b61) (ReplayFast.packedGroup 6 0x158462c85ca9d5f30b472f4e9f82523a660998b4a9bbb0e2c6ee4e91854e164c2dc4e77847e0cb2727c3030ff937e60598ded1bf20252726c59b0bd539062e284390b1538a65ce8ad108522e5a6f0cb6f16f210a45664db1863a2e92076c00d009a03b21fec3fd0a8a15826cec6ab0cb9313e2ee8c4e8cc31654330426f8bb209ba6b9c1471c5103de02080f69acf165463b4d0b8bb2342a0cac38d0329358e2a38249066935760708db09a9f01546a74d51883a106c4cc44ef89de134a6a7c04d0821331e1a084e7198d34ee0f182be98a3149c6284d1785b60b7442b4d0f9b1e1faa682cd8f11ad33d66c788d098b709242b24be785b60b643f04b5b85b60b643f446cb8a5e156a34dc6cb0d9217fc5f1869a963b151468243c38a320f0a2bec6890af92a762ec887a9393154c68749c3894a265a4e0c249191118660958618931f0d6c222497983ce08ca49ec93d024612f249ec4bd1c0212fa49bc4070ad124ae0f5820a9237141c672491986820e3a48ac5451385109e2c8842691db14942f048dd89d21362467c0631bc1229e12b8270912b0c1c29e81e31ac521960938309153a30a2421c3e50ad11f060968be70cbe315c30086e30ed10e4e1c98e768ed3178c2848e0e8d3f146c105469b9aba17821a4c349067d198617185e4858b1314162463384c6359a2d1cbb9177a16d45d1444b816a335a1ccc18116d10cae0138025050d09be2d18d72836b06d4195826f05e20e621b5c3010d690cae1b5849f06550dae0da847904de26ac1b58b5b05da2eea1b5c2e910690cae137836b05e218cc19589ad0b22272463b86d70d2e3884094884486570dac13782f106d609bc0f5863308960b5c2c88261061e0b5409286611c421a7c30086390dc217941958e8711b519861b58eaf08970bb4137436b86d606d41cc436b836a11e4330836b1392112c46e46618c6609bc2c8866106d6272429485e10dae389434b81251c4119861378deb135918ce0da893f0c660bdc0da8937093a17f44954633836a24fc0da826f08f6200c187819103022d9a225c2e717750dae6f5826f86d63ae4137439988f617ba1b5c26f0b4e0bf41d987c106d60e6416b8661119e107422586328cc30e6417987c0889704ac7278e4d0a1e112a2e9c4ef0dc90e6613787c1093e0ecc68b88ce86d70ecc0da88b305e606d41d98d17116509be1b5826f135a246c60382f307310cbe17d866084df0dac13786d90ba606d419788ec84df1b642e9826f0d361da22e9c5d305e60daa3b4c1b5116634ec40145d3980e0dae0da85910ba60b5c1b5893f135a246c4e485e50dae1a5c720884486d70b5c2c88cb70ed2246443285e50dbe1aac36c8ceb122e0dac48a4769996e0b5c0da8e911085174e0da84790ba6246c4e482dd1775174e3b485d31d32229c48c4843927a26ac44a81e305f225e23b4c5d30ed206d440188431d3e20d23b4c2e905b62462361cae717be10a45e945d3836a11e45dd450d8ba6143235ac53d1851112e3748c28836b06d42258665894a127c4c74645854e0b9c6af8e60889719142d981b508d2266c225819118b6211232dc52f0a4a3392319c7f507661f8a288c2a71a9d0cae4218d510fc507de0708acc836b19140da851103ee362c1958633093e0a9c41a82e506060604647860a8c67127c467432b935a237442282a701c21b0c31941f783ee09e4181865b0c8a127c4678835054e0b940c0832b0cca2f8c6ce465b8a22362c0da41f78a2206d432289c503ee2374153884501c21ad432d46c385ee3a5a35ac84503221da40c08d331b662b3232dc9ad03ee211446e80e10c67237442282e50302053c319832a83ef1e9c3d482610bb2168c0fb8c191d69144658e89c10a223ae21d9c2fd0b4e174c1d9457d8cb61ad2288c49f0a211436286857d0d86315c35ac6eb0d69144617e85a70ba6233c1d9c2a704ae0b6467a83b30a1b14442864cf585b20a9c17e865b0cd234dc0ae832a9383270458ec1b50c8a04cc67a8b1d1d73127c4844b1d893e064441a82db0302049c1798b1c9b3b30fc75a8d9d13493a6e0c08127163d33d6099819112363aa44224caf81c22b9a4e0c645123626b41ccc8dd1a7621120dac1b508fa06440b48b7a836b191465781b50f823a6c75c8399138132be65789c8938319142c88525138233d430549c18b22225c11f8533185e139c27486e513813aee0c08b7a9d73191475aceb5094e127c4ab4eb5935a12744b34399861a11f45e341b58c8a06d41cc4e9985ba0b6446d41b58c8a06d423e87c103223a6c5bd8eb5072a2d6c0c08e989d6b11f40c88eb516f53ade549816716c91da617f8303112d06d632281b50733271413cc49f134d06d632287c108fa27f43b48e9b03222dec75a8395073206d404b8eb2836b0e6412c830d1a6611b40da813104f2035a75ac9fd189e3ad41fe8bf51d653ad64fe83c116a63ace0b38aa4989f151c6274eab97722ecc2148adc9d37242424f891a80f3017404d80789bdf151c6854ca3870a11ca561c38108851d1e5bd8bad064a2e7a0dac399072a1464290874718a60a740da80fb1871270e6f78c968ed300a40118e9d0f4e1e4424d876891b3325c1118ca290b719b456146459d56191442d88d913860b4475949c391b611f442182a701c22eb46d38ae691b326ac168890890b732dc36c864511b2)))) (q (q (ReplayFast.packedGroup 6 0xa4389826f06f61cac38885a7078916362c689048e13012c0228023004e01240f582530411195e025849f0e4d109e07084268c9313bc292852f009631e419582d70ba61d3c3ac8595190a169c67245d3860e195a277c5d307c21924277804b06021c8a277c02700521ce42cb8c6509a613bc3c184e70ef6169c6d746f38a8234221f0c02700520f8232bc1e3135119263bf85d38ec2174c639804b0c921cac3ac86570e11192632486f30655192638b864905ce0b74399471780961c4c1d987108de7169c0258c850b2a0b5c6af86490e260ecc283850d0e22095477182a51cc21bca324c5a70096321432486b48ba731cc2e982ed0655174e38b83010e361b5c5f186b5187e169c3d584a70b5e1dac2e9878c8e37008c0138d1905ae07ac106471780961cac38882a705ce1c5c253871a8e2f169c2ca804b004600a474e87170a52359c36e86890b72193427387250dca320c3944761893e1e62277c027005213ba137c027005209ba3afc02d19911d4e699826117da06e435f47498a4a179a39fca81160a1c3e0b58b2a8e030b745ad4625963e34f457e426f8b3a13520c9ca0f158204f45594139830a2caa025c047008a01240258138804b1edc3c3804700921d2415d8e7d054e1c3c0238045004a063470e41398326016465b8003000a09bc09c8625093e1e1c24f8cb70f7616540988d331cea1d7a33dc525188518960c980590af316844824139996e1e8c2bc82bd061204e4380818d1d3515e63a981311a650f16184825705c2246a137c19300b200a465b82f7061a15e413787530f46129425384930f121d943c88bed0f2e16b429a83c50f420b7461486e90bfe34e43ce8c7918ca1cfc6e78798878b17643bb83c50f3a0ecc686873e878b11741e2432b8b4a0964195426f8af2064c02c849f04dd0f162cd8e6f0b9909be65b848b093a1e9c3b78787196e0c343af812d05ee008c014826f0e920cbc69b87610cbe315c46c83fb0c6e1b8c3d983c5138e35f423b885684df169412c826f06560b5c73c87ba8af3064c2bc805886a70d4c0b9816f14bd15e62c0890486a729ac0bc8af0832732dc01a80330072064c2bc83530ee20f745fe83950f4a1264245878f0f52111461184011bea33b46d14353996e15e41a94327864e31c469b45798af2127c25387668af300e40c98033006a2ff41ca8579088a33b4611803900660f7401a849f09261e4c2008df51b4515e6252849f0f150d4e24e87a4807b0cc401e867b1ade0d4a110c221039e15e20d1c1a30c4a09aa78cc30305f621a26e8cd4d0b4a374278bc5d90bba0bd2743ce8710413c5637288f49e1f16743fc8f0f1e27127c3f94f11894e1ff2787c7fd0db216943eb82a70ffa16343fb85a10ff635f436e86891cba33ac47a4f0d831a13025e5c3cf079a2f2a781c0b31e0531a61ba83f518d21152785c0bf03193c2605b812103193c1e0898d249e0b0ee423d4f038446335a780c0b718293bfe0588c1497f72fec61f4efd8aba30b429b4efb80a6063277cc0b1046d3bde13b8da68ae70a9c2b94ef5823e384a779c1d303753bc60898e12846708cc1894eef896e35c22d8c5b109b53bb605b82369dd712cc0c84ee99b9a3b9e1c484149cfb39f43874d1d9a3a262a772c45d1a593b3e426885509d2214275cc505032a0e2c2604c638712318a743c1b50ae939ee5bd84af17b5375e2788dfa9b870b742f34d618c66162a68bc5290b1e13a43e98c768a07140428180589847160461147d5954a2c540af8b7a8ca32a841e78bd48a73163c3ea431f94862d1c0a08ae4862f0dfc1c483da862b163c292852f0b4e345c18f8315062e194218fcd170b1e149429785a70c1614e418f86ec9a2f14942c78ecf07b119ae11f866b1cbd342627984e099d3166c3de4c23806a00e42224c0b854e39824e6c2630b1526d66de8c0a822b0454692496b92d6127c4da49c785ca3a1a4b5c9cd12d626d24d4c53d138d1ae61ca8e7a8aeb15d44d444dd987e137435c464b84e2192c2098e5686a316c41a8441b883616bc2864965883a33a22bac575093a1b9c4b245798166094a1d6c5d70bc61b7c36b85791d710ea61d685090751271e61189c70ae235824e3cc290ad6308a29bc5250bc50d4629b835090b708fc42d4575893e271a140c2ed1c4a096c6848dc30501141e2bd85750ade0b7417e85071236375c2f149259a2e1ff417489249dc716940138025050919ae335832c9dc3150c2b04edf830a2dea73fce7f164d3b7605686629db7271424589b89db312744b94ed7893a26fa76ac133059236924cfc99f093226e2769c48b09222582768c11308813b3e29785a70dbe1b7436b86ab0d122f8c2ae85b90632182a766c49f1d9712944ba431f8d560c7c2ae4ec9889e06d2763c1af0d7d3b1623e8b7a9d87120425c4d4586b6263c6778d4501f63112760c4a712b93afe24f895c9d7b391436b4eb983c60e4a670c2e3024e33942bb8ce092df25bc24e89ba9d5f3abc63b4c259bfa03042084bf185ae0b4a4b5c49d0dce25aa42dc85b0dc527b616e85e48cc338846128d668caf14f40f1830705c6195c33046498c9234623eac5a90a4a13a43ea45e18a4a399c4f685e0923b0dac5f88e52921716742a18c5891eb242c24e849f11ea1b9c48e412f80d204ba6edc37f06c1314611f8c5098b313ec6ed8cb117f2) (ReplayFast.packedGroup 6 0x1fd237ac127025a20d2332c6f50cca266c24c89ac854300d401b82a08e1b2fb447a41d3806e074c02c470788720a7a382cd4d199d1bfe24f84a710210f9e1f783e7102d1bf6420880307d2204a37dcb31168e1be62ac8b4c8deb124c247848b13311bc625784ad17b1148e56185c8800b000c0028136844f089c65a85228d9f0c041b586ef0cda380a329c58f13d9191e0c48d368c6b3af46e145e78b4a0ac42e545d58b2a1da22bdc40109810afe12b82d9057d153612c82b10509106e2cc8257083508e62a681f1061a06e4699872918a601a411c457780aa34022b7cb130746286a272ca1707462b9226dc1d903be0a12045c08b048e25e20f4c1e91bc911d62ce858a887f166c2798c871b2a139450f85c90712048c02542c18af60b021d6c2f90759055616e8154885f15c429b43ad85ba0eb20e6c1cd1cd10eae16e8e5318ae11d4371856f0bc90e762a584e5187a0d6c0db82730b0a1d841ce8cef07c60a6e05a806c84e71b9461e81d3036e0d6c2a584e50ef610fc4c780fb022e1d4c01183e282ab14942f386df0dae1b8c32384130cda1c8a0a9c3ab085e054c0aa427188ba32c20a9c15304e20a6c27d8272853718d43be42738b3a1c0c63686350ee612543b142718b3a1c1437884fb0eee31b438684970df9054e2ea86cf0a4a14b400f801d02a6165c1738d7d0dbe1b7435486ab0c9e167413982710ca60a9412a85770e9a172c2738b0b09b61c840d7830d0535054e36787370df61b3c292801b003a0ba42f386e1050218dc3a6812b02a51b3e2ca878719c623b2362c0bb08211a2e16e82fd18521ba432c85ff0bca15c4362464b87d21cca0aac3ab02aa0ba437f41558dfe0eac3ba801b003a192c0c081548c9718e43718d26885f0eac21787068c6b16543c386870dba349a217c2e9003a1e6c0a786350d0e1e042ca878687571d041d587810e820eac3cd85a1180e34ac16b87070d9e1d5a1d5c78b0b3617b416b8cdd003e00746c78d9907561cf437f87510b32095c32543ab85ae007c00e83ab0df210bc37a43ab85ae006c01086cf0e961cc42cc83ab0f0e149c34587550cfa012427d83a903fe210a367c01b003a04ac367877902a51e2e2cd801b003e00746c78d990bda1cdc3a682d704ae1bec3ba812b0d9e39623c1c40d04a215a23a0c7410dce1e0a1d5c01b00420eac66f87868f130ac412c81ad053e1db66c382848e831d043b647838f72127c3cf4741893a1e7a381c4fb18e9194e00f801d05c2229a217c257085d17563ca85d50e0510be20e8599085e194c13845d58baa0b6c47a82e505021d023bcc635083a1a1c21745d5803600743c487790d9e23d42ea85990c6a1d0473581528bab1e2436788f50f061eb43bc85710ada15ac2ea8d8b0e811b3e2b8856f0036007409581530d9e18c23c4c01b003a04a40a986350d0e1de43c3c41d085d1e0e3ca87790f06165420e842f0d0e39c23c1c2e90e05008e0118c628a07008c281477f804635823bdc0231a891dde011890a8ee3008c62c476f80462c72319c0230c650d6601183588ebb008c3ae476b804631ba13dc02304f501c601180708ecf008c6a047658046355a3b0c02319751d6e0118c34856b008c15a4759804627aa2bfc0230afd1cd601187348ea7008c622474f804630e21b3c023182d0066011801880b3008c02c403d86ce00f23a2c2c905e915462a8854903751ce65c7817702ca2c12399c5291d5d1c6e2d2871a8bab17544b2472b8b0a15ca2f0c58f0bc1024605a8090811b0e740464729861a1d4a06dc26501b51c9e2d28cfe8e4b169467b42838b4a0a0a391c3051ce51c6e12c8dc48e2f16543e043938baa0e4a389c2db1d151c462938e548e17008c1c681dd0e691c263848b6902fa2a02384c16902ce2a5a35ac2ef08d91a9658a816b15491a8e0ac8a608347055c58a41998332068a142c5a50509195e0118c21189919260118ddc8c0b006c04d86048c830344351462d80a2013c282461b8046172465381df19e117e62d385ad1361174e2c7859512fd16362c785970bf115e600e801b141915ce08e8dd08a130bb466544ef817e08da143cadd028e28e212fc25f16d20c645ae425f864a36c20f9c5a504be0a1a046c1f3011a01ca23ac65f18ae180437184750a12179a118c1f104610f86011805904f607742e5404b80460304038827b0b95012627d8dfa808b0a74352829e804b070c1e68215010a186c320862c80470f8402580450092008c12985790e120092269c521077d0f1618782f4804b0bd471d4023804631cc36c802484df0984151420f97962a6c1e58a98808f16946c64029854e3572011c5790052008c3d88657047e09bc1e280290f6a011c0248e3b041e1d6c176874505760a9c5c843c58046012c022804904a50cae12b88948047195c011802918e615e43da8e3b0476324419581eb0e8a15cc3ad40278b3617b2011c0290af2008c63987b480470b5c32b80290046009c2d3820f0eb607ac17682090e8a0c041b5823b054e3182107c5a705ae195c014830703c61ad437486590586049c385402989de155c38483c50c92163427785250a5e083c39985d305ae00a2107c9050b3a0f1427785250e221d6427785a70a4a0f142c6852f00520b5c1858ce4805300a401384d309ce008c107823b185d1c4617085d2878b1634277852f0096)) (q (ReplayFast.packedGroup 6 0x176c08b80fd01aa034c23a42418bf6176c16482f50b3626c412044798a320f845ff86b70f0d0f8625984b7036102ce0598c4b02650dce0a58149142d0db6258840e8483035c23a8beb1c6507661b9836d1799073e083810d821a2b52059c59d0165040e2ab840f08f1017e0b98aa0805f00bc1928241146a017c56a40b393ce02cc2f6848081671ee44f384b3196e155c08183e10166064c39f415382c62be2081c82f196e1ee4081826d13ce12cc0c9823f0d45040e3dc89e7096632dc2ab810307c202cc0c9875112361c3a081c7b913ce12c425985bf19d616cc0a985f70a361b9c1b1878d0b8e082426581d90aa2064c0e7810319561e6456649e78f7211942fb851b0dce155c4f389eb097e1044060820a93d71b9c65b8d4703261a921f0c46708ca0f824f3ce4d105d1f8e5a58ae70282291a3dcc6e717fe32dc3dc8483041e064c04a873e8b7f16fc55b87e3164516fe2df87e3027a284a2dfc5bf1589086e63d821a8f732ffc37381970f7126c616781328f73155c20787b89353155c20781910f71266e52d8b648f03241c0a3807e8ed31fd43b4878f0ab21e045bb498f861e04ca3dccb7b148e2f6c3dc8ae692cb3c3c17a87011c09249e4938ae68e1f28643878a4c925f04ec0a48b3e925b2d9459581431599210e23e88d88f1b1fd437d884302761e3218dcb5706362e4202fcba700be2cda017c02f17091e665b78a3116ae2cac3cc805e884b109423a477381521dca493cb7b02762d2a48fc141028628e248dc13b028e2892488cb171612156458946178ab22f2204fc617013d11e623c88d887c30f8402182528be3166c2f846a58d4a2d2a191c2230db50c861918cb916ae0c845c8477781720f820abc7f50df6055c3bb86a30ab22c5a485c13f02762b6a482c90516562c140b68b68920f28cc5248559148524164828b4302c22be2482c15b19b523ee65b809480ff23ec56840538f6a014c03f45778aee11c247dcae90ab22b92474c92f093a249a13bc5a504ee172a46ccbdb173e15645f048a78fea1bec0ac8aa08e7f1cfc4538a7302be2be2457c389082d00be017802114662e5c5c88ad11662070402f48a782b2055c531489581660f820d1c1a316f51e36568855915d11a8e3c68b308347068c5a5462596ee2b9409d8b4681e7189407986a3193913962728b7a90871bec3fa813b15c920be68982f489f313e402c47f598222d5a1a9cd1b193604c43a9835289a72c040bb8a7e846b134c11a41d383a608a406147e38276051c51047a78f4e29423e0c25905051eee581816f16511ee60a383e68f6f32dc5414057870a282a029c05700a51ed6028804d08dd1ece1c6850500a7014c237462581e62bd2302c79d0c4a18123d8cdfd034a11ba2a8c19b0aa118160b186048f0f3b9c1df44e594462ae409e8a148327045c3c3414589ca064c0a28a1d155d1eb60ee87208f431c043d082e905ce1f5a3d5c27d04111e1e2ed8dd88dfb2b5c09d8b3887d71bf41f58ac88dfb38b40a5814914290fae6b98a2e8207040c3c343e78aae1bf41f383eb0ffd0d8e1bf83628b7f050451645bd8b7a15ac2df47a7828e281a001c0c300051e8e30a80768f43241c47d849512211e7e018802f00562a12010c01d0042006c50847878f0e2aa40828abe8f3b05740b18af68f3705bc57f46258ab218923cbc3dd06fe1e5a1a9c06907bd0d1e1a983468f33071c0df8b508c4b057431247978a9e1e561ef877d87ba0e6c1b0462582c62bca0e7c02d039d185e054877c868f18941a38a6502ee2baa04fc09f0ef918160ae8aec8207041c081409f815a027a042c6050c2e02120e7c031005e2c1a01bc037039e01623c8ce2714b11e3e5ab8a8b02be2c223c6cb5702ae2c2239cc739152e2da40af8b108f1704240858baa8f0f0424083810115f51c86019872086a70d1c1a9816502c229523bdccb70dce351a1b4c36917ba0db45ea436986ee0da45eb409b8ef629d404d8a268f032a840af8b12820704340818aaa8efb2d545678a888ef7028c04e8a048ef314942c78efc864708ec1918cb88eef2d1c5bb815716250c8e1918d488eeb2ea41928b76813f027c53e4773813e02945014771818a03d23b4cb1702be2a9a3aac59d099d123625485d9031e1d5423e89e6890b1234242883e8eab1764254847d0ea91d5e1bf843b022e11c23aac4af13f51ade0908dde8b17161408981210881017e1b7805e8adf2e1c0df8b9089cb064c0a586b6875301d41d441458286051450641939452064a1a9caef163e057c5344347868e05c40ad816d14ad0d1e312815902ae2972145c439052909d60c281810fc5083e0c88cdd0dce166c2ec8e4d096a12cc36c8cb70bf633ac2e682a5182a046c2f68051016e02c4145829119fa2b7c2c5833b19da135413a8c4b041e1d5c3b4875506a615bc27283a3068e29023b4c769179d083e10783cb0ed32f645728b13068e2f523b1cbdb148e0e8c5e94757915e21ac4748e0b12591d5652283a317a10f2e1e683cb153d1d465298abd02d62ab2244c48910591d3e2ce87708e9b117426043a78a4e1aac33e83a7198e156a3a5c74f1839192608f80bf0c911d060658d3e804700cc011473d866219cc1a24737801a023a398cb8317ed03ce0798c9d02ae057c5384723968e12bc5954497905e125c41a47218166016237ac6f5123e) (q (ReplayFast.packedGroup 6 0x1fc0528d830fea041c00e803d022e328c3ab83a108e60d9433a87f5091a12bc5a98b9b17ba2f3c5ea809f0392073a052c07b007a1d5c08b8ca30e3a13842fb8d871b9a065c2ab87f5041a3a1c24984af1d9e2f7204dc1410df501ee01e89111b9a065c0b187f4807b0644231846107c6155c2188445087210ec08187f503b209dc2ab87f509d60e841db803d01362dac2bc8a31159a2df45ab8b7316de2a040e483cf039e0da439e80df0f4500f63fa8023037a155c12283c716d615e45188acd16ae2dcc5b78369014a1cf401e861501be01ea0ecc8af081e02d41b184830b3635ac50f41cf8062181c3388330807b00c401e41038aae0f8c08184450876073c457840f016a0d8c1468a1f0905073e2ab846107c6040c2758445087609dc1d083b70c26073c1f981d913de059c0b48a8b0ab22e521f9ca0102ce05a45538559179107660ec81c9015200c40108d810c0e18543388331147e0fcc571461393f2059c0b48a9f178215661228345816a0f54387433186620d120e7c439020e073c4ec85c51ad5040e222843b07c609dc2188103026a0a3450f8483074204d42ac8b530c821c222acc907041a1a842ac8b9b0c262e622acc5590ee91a865ee8bd70c2712bc30944458aae02e435084450fe91a8605c85570d4211162bb8135048a0f5403483d101220b3422285811c8d1a860b1891084ef09dc6a645778aee1dca348ceb316f519de0688d3e8ceb15d40da81811041187636a861d0caf189c2e543e387c6064433a8cd91086195c62f467587c60e240c884730caf048c3a346338c660a72328c5db051518963128813093a20d209ec13d0ab21e6a312c48b0922204230bc617108a127c41a46178916124c41f40e78202039a2e5c1010ee10e5e2e38dd486930e5c1a440cf8226033a2dfc2a10cad012e1c4804a83bf077c75c455186123382193c2d9064d125e2968d1689132d2c0ba8bc6890f27a40ae89e4890b2dec0ae8b4a82b32a945bd8159169511e630b8bc287c70f8c2e384791c9a210a23cc9fd08c62fbc1f1828d16f6058c58a428d851a3902238c16714e10f8e5d6819107c62e7a0f9c1f3026511be75a84931da50f8e1928b7a877b0bfc78c4385806a10e43bf436d85f6393a1b4cb730cee2dba1b1c5170a3a0f8a18dcced0666111218bcaa5079a2f6a12fc25f06362e52122c0b51dcd07ce2ee8d06833b172c50f85a505e9066618082fd10bd064e3f68e8d0fb1054e6b28d5500c20e5454e413d96322ca42ac8b22821b091c122805881fb03f44228485106503f624b84850911034e0ce8206817302cc595816f160902ce0ae8152815b2dec523813d1695019e6be8cd517d100be01785db0ae500be3738cb70aae019c3d8855719d600bc06980ad08de019c3d98dc906da040a033c0d3005e02b408b846f0bf603f400a8067001a372465b80930aae0db467583630bb62e340c985a50b36171462582990f3e040c05c82030402094c35081bd090e12a44b286910165040e3fa815d0df502ce1b4892d016624bc08640d3815a045c1de847901a6153c1ca84c7062e32fc23840d3815a00bc2a885fb1b92045c07e81030532034c1de847904060e140fd820105a607cc14881988aa3040c056802f0172045c0c641998f42249c0cc43bd805e040c05c80ad022e19d407e405f80be2d1a0cccb8117122e8c56e8199167d040e056811708f238040818479015a045c2fb8d6d077911e62a880ac820700bc2ab810307121b9c362410388f202b408b802f0bb6155c37380fd1c9a2e3408184650d8a2362059c0b30c4915de0b3816314c502b601780ad0aae11bc37382031aca32dc05c825303b61e443b942419aca1cfa056c46f005e155c056857704821e043738d648aef1b9c017846f1aca1e3c38480f319fa38ac3b9447988de15da120c3b9048102b6373802f1aca11bc2ed8557015a0db423c876900c61704708436d87720db223cc6e7005e3594237873e815b00bc3738d65015911be784802e87970f2c32843c38b060a7a1c2cc3108d1055e17a8205050902ce1e586630156028454040ad954a05e458a4053814202b4545402f8aae02cc0178053022e17dc373846f070a0f0a029c5570166014c23c8557016633ac3d985bf08d21ed425887970dce33040ab4797816611a425887818aae33ac3d987688b7f02cc01784790b7e12fc1fd893d0f021e1e65b8bf48f031e3c53b83250ee72c140bc8a808ea32a2c0be8b94805f155c0598053005d1c3e113806c8d6f1e743dd402f8dce155c059802f07121ed4208402f8dce00bc05987b511f516fe0598468805f11e40598ceb0aae1e5c1b185bf022e37246b685fb0522008414c879f0f661fd403f8107005e229a2dfcceb0166155c3d984790ed115de25f846888f302cc09087b503190b1e05280a717350a1e1438b6484830e242588576841b1e043fa41d58bd60bd2059c0b303aa332a0a3ca1b028e2ab20eac0b303aa07fc2a641d58bee02cc28d81ad041102ce16385570dce17dc05983c30aa20e1423c851b196e0694120820d03aa1c846f5842582661cfa163c5f70a36082c120c0b3048232dc37385fb058e10945ff8cdd05e9109637388fa858f176c16380970022003421243c38a320f0c1df84b10b7d09062a885570dce17dc059847904821cfa04dc773013516fe5ff8ee68aa3) (ReplayFast.packedGroup 6 0x48a1c4c541087d0e1609d8a5086c313941648a3a802f005c1b0438399da11d21bec6890c9a253a1bbce810a990da620383c086cf0b9447343658b2a230a1b1c0a70cc50d7645a8e5110b903a673180e9015907562cd81d4835306a40f743579b1e230a1a7cd9d1cbd04de2d281368693361c6454347948e2eec0a68ae6867b0a44190433181aa0cf2191c58f0b6d04de09b85cc860b16542c788fe83cb175c12b8599180506ce32e8146821f13142e885250b1e13a42d485370ef21b7c36e86a90d561a2473384d90ab639742db81bf069e0fb41e4810f0c1a145432181e303ca06ca177c59f0ae6332a175c1ad1bad0b061608e4a8547074415142e1977210cc58642b985620bcc38d42b7883e18620eac1d50be10a362a084f50aca0df43d7428b89d21de213dc27b027e050c565427b957605245944279967a242c5b1426786ee13b434283f884bb151c124856683eb2b745b2813b167d06f617a825d034e0a120cfc1bd177502160fa8267033d00ae015808484ef14642b0426f8a2e14741ef424f88f22e5204dc07f0136241a126c6d9196e090a125c1c1038e2e12122c245089e112446542459182113446241d9848a1bc40ec42458de22de2109c3831415073e10981cf1bed084e2a283df1bee13cc3be420d89e63bca0fcc3db1bfe0f72048c3c30b990046048801106b907662558b7682e32cac540817116d1073e1c083dc80f701ec2698ea0837b2dec0a48ae680af0bac3f3884f05c21fda01bc057006d06c62ca8536826f0ae409b419796f612b45ef41618f4e29fa0afcd790acd048e1808c8f06d5040e2d382fd04ae15f45f440c384c20a740918dbd1b760d9c13740a5871a0e242b2407b80f605840af8a9480f72c3c0b28a60800b0014061807b014a1e4c63f849f0f510296052846108c6065c03d40c3814a118c230807b1b3e065c01a8033000e0024061409f806600e41ee407b800a000c021c9a70086127c4e240438dce3ab2002c00505e202946cf81851d89001600286d9000a027c2cd80a500f6118c2308043041e109204fc0050bb6029400185731b3e0614101847d02662c9c2728102800b027c052846308c2367c127824904a2065c3908313000a00d41a3419d8496093402c4197849e094402c409f8926027a052c0a50db2065c05280030dce258c24e89a6832f029436c80a500061b9c0c5c48b0922256a0bbc18519cd05ae28c8566814b0294231816b02da118c052816b02ee393423d8c9709263ad20bbc463014a05ac0bb849313560c0c0c586d717c6129c61f8957195a26920c5c2d71a3105de23180a5093e05aa0b6c4930a1505ae0bb816b09161ea40b6416b8f4a05ac4b04177878e124475a416d92ce05ae2a285630806140a0a3c2f91a7504de15b8058814b027c05285d90ae6000c0c8813705de09e40c28acd19a2051c070848b11a1051e2458838826f17642b980031b1e33440c88279026606145668b2b02060384083c49f11a1040e3fb812d10710296001847d03223b7c0c88ebb1081027e0018eda80af0bf41808866806f2484182889c800700dc66c8057006e17640018557013e02945a7847a819f051c5824057806e015c66c40c3826e1cfa02bc09f0aae000c052803705e237342f48d9f0bb204cc02b87091966087202bc32300ad02960d28dfd08e5027e04f80370006367c2f4846308c2010c384409f8006118c23080370bd2010c2ec8d9f19fa015e145873e808700cc44a4037813e010c05280031b3e00dc0618203026a371c6f98553191a0e5402b84830ec639ec7318802818711f424440a58006367c04f8f0308fa121204fc0430006367c01b83dd08fa10ec3ea404b86ae0062021c47d0006367c01b80430bb617dc1018573036226a2021ce7b1d6900de00185570712062c3a18395006e176402183d51919010e2ab800307121d0c0c58395006e029406080430712027c02584728087010c01c8bfd04a5029654e81a4806f35c42ab800307121d0c052803703160e5406183d5183a32340998486818735c439c404b88c6012a052ceef0aae000c1c48743014a11f467e8158814b088c4fa83d51bd900de0018389018200d408b827b00e200dc50f8472813f166c2394037813e000c1c48117006a030401b807104f611cc633819c813f10ec2ab80030712062c3a18395019e027c0fc86e70626177416483d108fa056204fc22317f902260b98a7a810f2e2c1098217150d000e0c8800280d72b8451e8141168500f601e806b02da05c4531406b94e605dc57c403d952e2c440b58b42800701ac01e800318be045c0918ed480df14741df406b807a000c62f81170171000e001809e80470e546594003807a17041f180030776081426a4003807a13c427f85c10b8e118c1c683e30aae000c01a8439087601ec02c834900d6008c1ff8087026a0294145806f1ad208bc2aa408788fa17646a5838480d7118c01a8059018611f42ec8385011201aa001c03d09fe118c043803d071a13fc2e08463017202940348002814b04d47084087804615da035c43905160e144e6808700d615542df407b8ca217ea01ec3e300f6155c1c4803d1b9a11cc08b8ee9086a02940818cfd0e71040e2ab807b07120f8c01e84351b9a3ba423981170e7e02961c4841707aa11f42ec8b4f00d901ee03d809f88f60f8a03dc07b1b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c0c08213121a149c3738cb711e2218c1f482ff1b1e2294172866a842711dc75882130dce12743ff42139d620b7c109832f0dce12741b2cd8f0fb50b7e373849d1019084e373849d0fdd07de01081f702b6084c16f836d107d0b7e01081f702b6084c23b82df093e0ebc40542df893e1ff2109ceb1026611dc16f8d8f07f2049c184836503022c7c592839f062610a412e85471a16084c59043f991fa22940c080e105ca32c448782a716ca2b3477b8b5c873f363c0998b1f155e0c4c07789c10a8e0e7c68542df9226260c7418d0505be095c070818105f636d21b6c57b0dfd0d9625384c10802251a0fbc02102b60d940fb836d004211dc09985d90952127c3f9881f1b1e1f845f383b3083620ec416859b1dca111434684c101720e2c1488d9708b10ee60c082db1d2907de1b2813306060604749855907722cac09381f7121e182c377866d1b1e144445241f78bb2166c0fb43b98302243416d8127049a33d20fbc1331656049c2cf88a50d1a07da1b2c47706ca1ff4405883f075f20ac1978d0e86cb04cc0c08eb109f1093612b80e11b69056e010813785e2301a065c435027d008606586d906ca0fe41af84c1019602e409b8d870dce32dc5fa80af0bee14ac67583e5049a12041db83b90042056c41e849d1035056e1d7840902b620e43fb812d0755056e29284e90fa6056a204c7cf0f7e1f0c16e810e849b214c4b5852509c104de2fd824d0b3e0a4409b43f986ca04ca126c0c104990d7e1af84c101960d94099848107721e1c1fc4405895e0bd21fcc3490e7d0d9662580ca86bf1b9c065414f87161042065c35f0196053c260848107f615321afc0cb029e26fa18eccd70aed08b62538488826f0bd419040cf97ea08b411340cb898215f40a784c107ca033c24083b7077204dc0658839103e20fc41d85250a5e056c36f86d70d562f8c2af86cb0c16139c4c480f70639032e260814f019e12041dc813708120edc1af80f70196322a1afc5d307f60f941af8365094e256a1b2c2e9094e11cc281435f93722584292853111da1b7c355855b09ce262209bc40508120f9409b835f107220fc29283650dbe1aac36584e7056a173a1afc409080a04dc07b83fb056a37a42e7842501f20fe41af8c371915033e0a784c109020fec067882d107e128440840cf89d6379a065cdf10196361c068856f06e5032e099857700d2335c098830d0196033a225c44b0aed033e067817b0d4d15f62038480829f053c260848107f61bfc2bcc49d1039053e260848107f6053c24f8ed88a471494365414f893e053a18ec31d1bc1053e2608481080e101420483fb029d13de6c380b8829f0edc2bc82e90a461b8431b84f70302053c06e8de08af30ee46f3813701ee322c1b98cc119fa1c222b7c13119fa158e03487088ab33aa447e455585d2216c6c245238bca1d2445441d1996e3124689830f04c2152468d86bf03a2148a2a8c2e91a7236144b5454d894e257a291cef30b9d145607d841e8a070ba4292852f0e921b5c3718be30cda0c0c7328c29187e15ac2a888630e1a23c2239c95b128e14943a485950dc6320c33689591cca11ca27fce45120113e64898e83165513de24e894e89eb08ec279c18105d20c0c6af832c89d7127c27584ed894a264a275c52f0a4a3b3425285951b0a0ba43718c830cda264473288850aa208e4481436591da35f41b244e190761fe426ec2dd0c690ebe1d7884689b3127c41b448d8a8e316a227c44f0919135617185510ad615c443244d3893e2002257c1e704921eac70344919abe302a246c9a3093226fa244c4a512a111e60098044875f0ebc47a4473847221d2234c9b9025206044ef446393be0c944f0445996862f145b48bbf08b22b82230c4611066126441f4461893e1294416431186221f42227c49f13850f3e09983ce889b14b446e413d8d6e1cfc6e086a30c0a04f2224cc2d1c79056e47685950b1e209a044c15b0892022458f444982ba059c534443f835e13721d7c1550f99056e17b815a85430a84319421f888a10fa081c2d90205084e1d7821283a7087c0e942a38b02186a125c1131819001622e80048333066443882f911dd05c62a1856682cb092c2b7415b82e205940ad8a7283eb36f412f415f8a86057a0f6c1411559050e151829c801f003c003800d03da1dba05dc54300ca02ec6d5413f83ea050c09f8acc87930f2453c413b96d22b8409d8b4281db0ee42074097812e03b404a40398886105c22080390a46186a21ec5a71aa616ea069c0d303750f3e17a843c813f027c1e7444588ba345221fc59b004e00142e6443d84f607d221acdf106e5050e497814316550dce143837314620534566413f827e2af2082c1050ebd10463168410843327644f2813b13d1021e0438b95170a0864545442588ba32a21f6c4df1de5027e1f681491635012e04f804b07b9107e22180390ec9105e2c08440878328dc1e08b3a87e716d4744438d871a0fca11ac71d0469100e5f28c2887ff13c43aa43f989ee13e21f9c6fd16bd0fb6558813f157d034e0cd80d2871b0e3409f8149156d0e365918143158909ee172838c84f309ec13c43e386ea10f21e7cb3315a604ec5ac43c9949e04ec53340f781e203bc6a680f6878711a45bc43c182822b621dfcad5166e050451a43958232372a1c6c2db05d222aa091c2a70b4e) (ReplayFast.packedGroup 6 0xcc01a8342887b129c76b43ef883a07921a7c52707de0d3c357442f83020932216c701085a09ec3fd442d84f60b9c16e87d6880f234c24f88e5093a1b9c45e436387460d8a1fec30305f623ba1fcccb702710fc676089bc87db04a420843e3857a04cc0c88ea9073b185c373862487032fb41ce434382621cfa190c3750c210b1e37f81678af220fa029c16700a62d5a00bc38107da137c00b405380a60642064c0c90c75036646484a511ad014e5cf800180022e742598320800300045848035088e008416384311b0e00045848f07166227bc568805301b228ca029c00116123c1c598814100022c247838b3100a61dec23042c780022c2401a8447004212d45cd811306860a5c783867714660b1c4398ad1021600741ba844700022c2425480af15160f343a882910532059434a83e30cc62e8471483a1070d0d0e0008b09006a111c0108b3100022c24089817310e62a2a06ccb5300a705cc5454001864200040b78b3080032e7c0008b97085e12a42598b9d07fa0a5c5688b9b13de02c45a98da11bc628cc2a983c7058e014c1d086b101b1014e1ba8433018a04046bb83f480030d0414b80011c5212cc5cf4001852e2b44080842f173610b425489ef087a00045a98a33058e2e7c25983f9173900062178b9b087a10b41b784a900a60fd434186810ce60d0c00083f1080d10f61e38de3079a2a2a203ca33080e3032216c3a1074610b2217c4b5173d10b64678a3286432d5c0b3c16702c62c220b3c16702ba05a45458b31172a0344148806902fe303c190440782262c241fec17915150fe62198c68833b151c3ae819d0acd0d2e24c88cc801713ec632859d009232c41a58c9f00161e0c3ac42518db209421b4c0f305922a42128c25104e21c0c1fc42678932055a128c6d90b2a1744138804909ae26646a8893b11ae14a417385e30dba09444d98e3704aa099a128c7a50a821d3a10dc4ff13050106020845d0725010622e821a807f010401f818c809313ec02442018afe01047094049926e101c13b825106d20804024425187fa173c1288041023e0082128c93707fa101c1288f0c87fb0ff42038ee108ba08b2215c2ff1ced104674189128813343412c8706879f117425e43c98dce252a1d6c45d005d0e4e01084bc836b15d40da8336819b0334382438d994a37621bbc5a70fc22f9c093891d10b22d3c25388b6843700d4650414785f2086c0a343378a1625244c242838ae60a0a18ec5e71996167c2808cc4856700142cf41b385ba078c1d6856d0ae20e4c0d941b185ba06c2109c52d0515055e1098157126909e62c785a70cb5099e632847519620cdc1a542418606196a10cc0210975084e24f893283f319642ff842f028d055e3738929093a24ca09cc1450f961f443df87c9032204cc0968138828b1f246c987c90d821efc36c87cf0a4a137209fc839093e214209ec2a70879027e24e849f12e1008e01180210dce1b64017809e804700842588037004604fa050ce830ffa04a448940238f6a11841168023027a0282011c7b50aa61ae465f84c7023a05140998c3700450516645821916a504fe2ef8480827b1ed42648e150e6e0f72011c02319ae330411c81f881bb19844c640a1863a02e204fc473132601be24e8952806f1024010846708ba12c403780370bba098462585730a12027c2e385c505661ef46ec8d2f1c7e04f422c80dc813f117404f845d08ce312c23284b108c217742b985df0902028409f83731a4a35542bb40a18bba15cc2848c4b04c20f3c0f58c8b0e3208b46aa82030a960f743c685c10675027e625805788b2267a01bc02108ba015c1588d4d013e10240108057056235342ef82f50b8a04cc037846708ba116401b85db0dce376405082410289015e2ef802100de119c22e82131a9a015c04fc02f02ad015e20480210bbe12c422e846508ce01bc24081330426353417a84a900ae116401b86e7013e02862398830813f0e842d9809f028a0e346b283c901420ddc13c81cb04cd0dde2e087770641084e10985db062606b41bb42138ae6084a1e7cd25064b1d146d242138b4a09642f3841105de376426d8313037a33ac3db41d38be60ef2037c4090042119c232845d096201bc186846d1a66349424481f280df32dc03782b11a9a055e2ef83ce80df04cc2ef8481196e0c9403782f51a9a0374292813f0ffa137441f40dd90a226e468e8e1e80df32dc2ef89250266111c12c81d308d2149410985951aa2178c36e8687085610b41a080dd00de055c665446988d22142192cecd196e177c2ca83251a9a0f3e1e78460864b177c2f384e703a611642978c2f13d20c944f841d38ae6074a244c5c51b49074e2d282590bce10441778dd902ae074a01bc921006e262c428889d05c6078c38b89b888e71264251895a8427084c4c14459893e13b221acb6902c62c420fccddb03f110962a28794882316946ec8d3483a7074c14f440980421b6422e84d70bbe120448a822c83e734bc0f9422d9bce08b41fcc49f1bcd0ebe12e839f9bde32d462e436d82aa22021adcc1315bd0b7e00c841f0192036a136c54b19de1f1c1ad8d4308461d4a109c4dd1201056e27384e91e29008601081f702b61b6423b821305be1fcc41c880105f61b9c65b881104da078c11f88e10c061af462842df842604cc23b82df1d5223aa16fc1330302)) (q (ReplayFast.packedGroup 6 0x363c40d443f880a359c40644058dae2f8c21f436b86d60c0c297846318510dae1818c3f06d604e42f98405058d0dae1b584450dfd0dae1b584638b5e0fc2222c49f060211120a2c55b1cbe0512222cc3f070220da21fc4a7093e12944168811060630fc1c084d8880b2fb426c440389c6212a1f8c3f1101e100c37388328807127c41643f1893a20b2121c54f187503060d282431c26008406084c287db04d405089e4877312d4010436785d20d9a02ac18d00aa03e456f41d184da0eb40e8436f86de0d8a06cc49f01b10dde6a68db700410cae09481388573127c24989a6833313ec2b2409f813e21a443186e7093a218204fc49f10c5019615c8c3105e20ae46c7832b19ba0e840cc8065013e127c2ec828b06ee229204fc09f07e10cae1d08065058d0ae61d0806508dd0666032846f026e066423b83ed1d31091e24e88d6833302241ce41778626348a0abc3bd16d1019609b8065011217645a7815706260ef415c839d0322166c2ec80cd026604ea0abc0890bb22d3c18983bd02ee06d2044c47719b101966c7813700ca134c40540658b42055c2ec819916a6019418982470c7e3054044424796a602dc04480d71c8501962a98065048e36fc045419982ae369c0cc855302660cac645408b8aa6022a195c11f182a384c0588dbf12f106661898199026601aa0abc15709260caa0abc32b02ae0e746c788b3051615d410f836c82af0cac0ab83579b1e127c4584157826e0cac1ab849f094a055c222893886db12940ab435785161fb41d982548657202c19583571286363c45a82e5054e0db4178818911dd0db64058d8f116a0b945d14357927e17642cd8d99043e3934099838d0b9a12cc05c432b891624ea191c12b1539079616c81e485e7044c5f742eb8302049c75182fb0e750a2e18181810c162f94288426d88ba083c0108e4c84ab095437388e884ab24c40b6c49f028f0ee412a897d028e26041b684bb028e260412a897d064623f40b686d717c60bf421f860b11860bac4bf416d828e260412a897d02da0b5c19188fd0a6e373c2e988c305fa0a2a12ac2550db2260a12ac147130205b416b832311fa0bcc4bf85d30b4e141c17e843f0a1a230c12a816d103e051c4c082d7064623f417e8d5f0b4e13cc0938e61026624740d682a511020a146b184051dda118a0a3c32b12fe051c4c183b904da25f4179c2711d9509b6195897f0772051c4c1816d05ae0c8c47e852f06ae0bcc12b881f03aa04cc0938181094a219459589750b5a129c25a84b312f609b44a343b9866e207c0c3832311fa049c6904147996e22040b682d7064623f437389470a7e020c1ab8257028e17dc11f854312f90cae40f816d06560bcc461432b82da0b5c19188fd03130a9c17d81810312395a0b6c32b130205b42f7436d910214cc292832311fa0be411f81f918aa1acc461855d09ce1332195c32311fa0b740b68bba83f30b740fc416d865625fc1b6898302da136c01b84b30b3e10fc461416d86da05b44c1436d865625fc19188fd06da2604107881f02660ee21b6c32311fa1b6465b836d12f90cae195888109760cac440832311fa0bf426086e90bfe194c20189808983169c6148c3f0a7625ec4a38bed1d99100e40f86e90cb20c8c47e85ed0b4a395c461432b864623f4201898309820caa201c6d90646100c47e432b864623f429e85a70d160cac1ab898089830b6c40f440392fa08fc2604323903e0a0426383231bd6260a191c4031102230c1728181024625fc263832309b7009c4c044c78806220416b8c4b1306207c17684c7118625fc2d382a70d9d131e625898306460bc44c04403897611b411c897b0b5a0c0c201897d18560bc471886e913022dd44614403903e0604181823912f616b429a8d331a36131c4c086b5189e230c1608ce912fe100c28844c79a66346c2ee8c4f058210fc68688c2898338e440f44bb996e260a24dc2bd0612049c0998b42887f0c0c173832312fe0a9c6af8e61103d0c8e18182eb1186165c173816d001625f42928c41094e3b344bd8e85128d0bae181828b899a0bac3c484e7087e25ea0a2c4e709c604e2081c10310561b6422e882706461fc46758823196e20940a2823f1d1a1f741458d8f10510a2e29682dd05150c8e0818c4b1055040e22e8827088e169c18184bb02060c8c3648be3185230fc411853b07022032191c5a717d20c8c3ee8d8b1051040e41385a7088e1fc408187dd103e130441485d90ae6126c37586890b7a0a9417987c089370dac61f849b0272208c5f6880c8983169c2c7869b064512ee181845d104e169c22384e7097630a426086eb10521a245f48d8f0fb9130622e88270b1e139c25d8447027a13343ee44bb8a6a14ec41186e510190a6e28d829a843308fc0294007800e08620cec00703390e4e003839285bf001c16f41f7800e07da136c00704d9008e003802286bf001c1af4021800e008201bc007006d12be0038648821b001c08644a1800e3822244c0070e950a8e00382a288eb001c3854469800e1dfa22cc0071af501c6003807087b3001c3b34343800e1d82160c0070eb50ad600382b4833f001c39a412b800e1d4a00cc007003101660038058821f04ac2928d7f0dae1a5c20982c081971654399403f8fa60f6201ac0cb033d00ce298810e800f00fc003400985e20b4a003c009000e) (q (ReplayFast.packedGroup 6 0x3960cb81b4812b02542a2806c80330cfc00c40e385b2062206cc5f301b1032e171810e8177176c05d40c986c20faa062c51f053502a625883b8814f099400980d1028501c623a80710971028e0948da880ef01dc4fe8b5280ef01dc056409d8252049c48640938c4e0c8203bcef90fc5013e00285cc8077013c77d40358282038a018c3951c5d007e01a801f00622d9200fc03b003e3a9201dc9f716a600d451c80a7176e032c0c840358076007c4cd818f006900ee02e8bb9006a12ac5db84ad16ca007c586816f01462cfa01ac05d003e0b8401a8077003e00ec064899a8077007c77f8ea4806b01dc01a801f161a024c56e80c5003a2e8c082805d1772007c586809315ba04040548eab08aa195c347403580ba2ee400f8b0d01262b74062810100760dd41b88379176e2ecc5de8035095e2e8c07a862f0c52195430f84cb1926039c22882aa80ef017403b80e5003e110c1f8407780ba2ee404980e502362eec755801f161a0ccc1d083b707762edc51c8375013a05bc59f812f0c2a1a0c03b83f515260f1c6f1412f803e2c34049862b15b9027602e809c8237007c58680930c3a2b72072c05d003e0b8202ec1a100b9032604989f716a60a1a063c1810739028e00f8b0d13ee378c6d083d5044e05ec5d84093803e2c34049816f167d024e14b805d803e2c340b18b648063028c0498a38803f007c5b28eb702d205745d88b3f1e060cf200fc0c903f62edc00f8a93079a00c200fc01f15ba27dc5a9812f123e2cfa018c1a117722b7408581fb176e0dd4089818d1c2602c405b8053152628e40188bb1042e00ac0e381bf02362e8a018c05305220a645c48165042a00aa00fc05d167e27dc00f8a3916a6072a00fc1a1038a10c45dc81fb176e0dd42558add00ba2cfc06380e51d56042c00e80a7043a19bc1d08333176a00c40ba8bb105222e8c00f80a907e605145c0421d8c2a06845dc81fb176e0dd40e2843109562b74085869308ae017459f862101c605d45d88291054e2e8a02ec1a103f62ee456e810b003a2edc1ba84ab038a10c40688d3f1472029c09780af152601740be861517621a4c304829108aa02a4755412f9b4211b4097405d83f62edc05381a11772042c00e83750956071421880af152601740be80771ba62ec41d08bb3052202a434a83870b4507ee06582f2838b3c1c59f81c5039705cc54941c582222b747838b3f13ee1dec2308b53123d06860c884b31775053e089887281570dfc23540a9974607140a78b80813b2eec010839c812727dc05580a9013a2edc5c98a9300c20ec40fd83d1043a024a0a7cba3039605162658bbc803f2b7400f81a11746324c13f81c504d61bdc67d411b85262e22065c4b5177502060da86d901020e7406586e7023605140a78133043e127411f8962843f083c373821103022c6436d8d8f14ca087c04182a5117223cc17f8326829f3664065414587c63664484411b8196049467c86f481970e7406581291356046c4d340cb88fa032c4d58081073a064464c82ff1c32263c5b340cb8196046e04085550739032e040839d134e06440c082e905fe12744b183ab122e090c23f8e7e81030f8c65b8889013e127468f887680f3020403c40018002046c1a080cb0a620f9c293814510ae214c1b586ed0d56156c628813909ce13a4201414587ce05141b586ed0dd21aac2ff85231ace139c26684050fb9051608d882b0682046c2ab80cb0a620f9c2938d67029e1b7c0a28ece8683032c253800102360f9c065852710ae20ac6b3814f0dbe139c33e89190ea90afe2d4852709d2113433c8e3c82370004694811a829f149c2248d6682370e740a780010236214c41485db01960f9c1d685310a4e0e842ab8bdb1a9e2db43618341071e167433f85c90d761f1208dc14f019614c41f38527069e0d946b386df0cfa1aac388855b0682139c15f85db075a173c08d86c286cb207c24e80ca869f053c06583e70742155c207834f07d220821a7c5310a4e359c36f867d0d561c442ad834109ce0fa43aa8574829f33ac00083e701960d3c2c8814f0c960fe20a7c001074216cc1f3855710962f6c274814f17c10d3e414858f0a62149c24b8c77087e208a000cc070b42000215fc49d107500062f5834f057e0b1c6758557196e04e411f89f300010d3e6cd85ea857f3934163820f057e0e72168c20f057f0eb401040cb8196206c1688819057e20741d0855706ca084411f8053184a118c6c78d9910261f6c1a787ee86cb0afc1fc881c857f0f9c293852f0196206c168881906d61bb4355855b09ce157c11d8e5f027219f42cd84cf06820d9417887ef05fa032c40d82d110320f9c1b586ed0cfa149c3558e5f027214bc2af823b0ab6139c2cd84cf06820d9417887ef099a1f6c3748659057e144c1d3436587523442168c2d10196206c40e8d8f09761f6a168c0cb10360b44065881b0fde32dc09c8e8d06c910fe36f81458d560512065c0cb087e20721f4c19113fd032e65b813907ce032c40643e787d220441f483e70932203a1f3c4450bbe0e841f383e51d860e841f383e909822074222844708ba206429c8ceb102910162028d7c89830fa421f844488c7083c1d68006888b0fa440d844508c512ee2d3836b0dd6193c3448e9109ce168426881a10c1e34ac3f7446387d21f6c408880d026e0cbc3f7444587d2) (ReplayFast.packedGroup 6 0xbc405081d68053356466c8377180e0b5c05484770b4213f409b810702a2051c46b8913107e00a44494151815204cc0508313043a20ac12a88c70436261c4808883072218c417d8257030205445a083a50589087610e810f06ba22b210ec5b3054e075c3fe832f1015075e0708ab103ae309c01880208167129424f80b2842f000440342158322031c5bd421385220e3464a8294829b06040a64207887a257c24f8972832b066c40b8495106101fe2ab8007032a01fa0fdce17007614120f9cc4b03e61b9c09682fb129a363c203881905b210ba0f9c6e711f105a60bd8169160907a6254819103b1077616d82bd11a2027421741db87ae07520e7cc3f094e26bc1c0895a8397228c24e88a4807f149401f41c984b61db20e1c07708e22c9a0dfcd4d06ee36dc25e41b983b6094a0cec4391a19066e400800110710536093824c816b08fc7098052812b177465a80b5189e025202cc29f055a0abc02c414585fe04e207ac2f501e9041e2f580a904b9021e1178087027103c617282e911b5034e6c38926817b09840994031823e00c204dc0bd0b9d022e089816f143500ae4fa82231bf1006e0188e131c2e00ec0c68459016202fc02b80d301e2006c0158c070116026c28281b91825026e08380790135041e4b581071a3a066c471410792d633440d081068117006c07880d31c2e00ec22c82f1062604cc0df407999fa3a5c099402b8036034c02b818d0162385c01d81910062384c0ce8c07005601e41898cfd19f101e674b8133077a2a340b98b348057322401584a7048e0a9c24e89bc805700ac4b882a7117d00ae75f82a7093e22da00dc0f1031a385c01d84590062384c05f80b100a6053400d8bad15aa05145d48a8f146a3bac3c5874517562e941e68375042e01e401583a30392070c5d38baf09962dfa00dc14d0162072c029808b05ea1d14166801b06322a5a00dc053017e006c18c8bc28037014c0e380b1015e02fc0c884a9079a0c64570810900362f1c1ba8eeb1789006e00d809907ee0d8c1278355177d072e02981cb0117022c00f41cb8e8a0c6451e414d81620efc0a6817314a60504504414d80a6071c05f831f016202bc04c819109522af45398a25003a0534084801f0fc60bd477581eb16920f341ba83f706c6026c1aa8b44838b05cc0b78a628367162414e40d38076385c0c680bf1c26015c67581710a0a116401880f10366026c0698cfd0bf506ce4b580d7032e0686070819b854e2b520cbc147093a0f2206bc8d1093a1b9c45d408b925609ea02bc03100ae166c2e68eeb1c99015e078818d1c2e00ec22c803100ae022c24081910062385c01d845900ae035c22e8dc9068e0c9409940d7831a02fc25c8190811702fc09a859d01ae022c77585cc8117346c25040579c2e00ec22c80310fc63bac66140319c26385c01d818d057611640cd80311b4e015c68985f7041e146c17a820a80af02c405f819703423bac05880bf00ae065c06d8e17011606cc0dfc3bd00d506ce11781b91c1a0a4c1918ade811702c470b8291051e0c4c045835a832f366402b82611dd638fc2408291051e11042108d4b03d20b7a02bc191032e385c02b822d01360f742e181b30bba0984278833a836706440cb80570136170c11681a10bb21cc40d98553062600f20d9ce1709e21e520d0c2f5034100c60cd818d017e02c470b803b08b20aec70981b3006203dc28b851d0bb60f7c11641b3832239340d98d13032e12e41cb845d0136015a0d9c2f504f60f020cdc03b0576066c0d28e1708b2384c0d98133059a167410484cb0b9106ce68d819b032200ec15d81330592384c0c680bf0162385c22c81b3037e08d438e848907fe029a0dfc137090106ce25c81a5800a17140a1419b833604ca0d0c27b003d066e709803b1c2e11644954197817a0e5c2b440d380fe241c0a6801e80c707ac6ba8deb03d624ac4678d91016e06340908f01007636e4167829f08da1774103806301a6066c60d841f04590626259803682c70dcc1ce415d86da099c49d4145803e28d40a68ad4828704cc69787bc817b050c13881450802305405e80b1039d051636c82710459050e003840d08160ad2024c2710db208b46448049071212c4232846704e210943d68c74809301242404013801a004c28a412f8626154c6d6829f02361e52059c12f0166265a097c46105d211844cc812f00ae14bc29284d51206050c2b585ad0a6e264437182390cda39944424143933204bc02b846104822664297852509aa240c2cb828101b104be332822d0802151423089990e06159c27a89948167266411686650166015c644823b028626542d38461025e0b5c17285ed0b4a0362097c181060636245fd850f0a7a2644175812e8287322420085450ac207742ec8d95004e166c4eb81f3071a10941008d5b120902ce4cc83030bb2050c2cd838d1b1e036409b8027120604cc23082d7024e02cc1268146828726546c7899901b20a2c230412f92061ca4442411b84523012087c0890fd6127c3f040f58e02007a044c7e1011212643ef4089873a1b9c36c87e700021f6407a80890fd103d636c87e7196e04e411f86e70fc21f6c2f985250366014c3eb81a501ea11747098392820b16cc1e140f58fd6101c6248deb061e0c442a482d70fca08fc74b82130fd102b60568b530e7d039e09b8e9f028d)))) (q (q (ReplayFast.packedGroup 6 0x12744a5871712d900ce00284b30dce32dc01982d702fe0bdc04080a3013e223c0658138814739dc33385ff03f20c1429b4081800225ba019c30f0bee3c241f0845b096e04843738cb71a8e33ac01980b50002226443e886f07960d3415f40338dce32dc6a380af19d60b5c0bf82f70b1e14dc371866d1cee027c040831b0ec61c54435803310d9020600084b90872011c1e2407b94fe028c099808100f60da40a4814b14a21d0450340819b0e0202051ca7f01e629c46c38384813b0984186829c810319dc0b0407f8cee034a03ccdf303e9016e1ee843b0aed009e00d845f1da1000e1a280ce80030004001866500b617ec6cc80e10266083c01381530e7d009e02d859b1b1e009c6cc81330bb203341078c8a80b7000c000805b0aea123c245899480b7363c03c807f0002064400181b5048a0412001c00100060e72013c0010739000e00180bd0006160c2f68d8f0006160c07280010322322c00080031b1e160c0728027010217ac17885d9040607f4051805b02be02ea02dc05b0139028e37380010102064436c80ed0e45009e1788001004e080c237802702a600040c880a313920ef409d40278002064407180a31456009c1de40e58bb21a32051c313004f2a7413182650255002668d813101a2107a001cc070002028c6c78027001217ec37380f70db2064404082f119fa03947748003013a1c8a072c0e5191603b40ec4027800206440048081004e001469686e70b3617642fd8ceb03b2084c1c58ade8147002437380010c49019642a8015893e20ea004c0090846003400a85d90b4211a2004cd8f0002039c004806508f603bc726800108f601fc0c880a316cd03be03280e70012363c0778313000211ec0c885ef01c60c8c0f7820509ca185a032c0e7001200042ec806502460c4a032c0e7001201fc000819100ca079c0ab406580ca002408385d91832038a083c0010bb2041c091cb4f08dd00260f58008820f01fc0008191077a05dc04e813e81cf04dc09940e3800211ba070c59b0bb2084a06cc1910e11035e08b8dd88147028c18182fb1159028e03c830305f6248a046c2a5009d0226070833680f316cc00081b500f216cc1348001054e061404689b519a6035c0448b790002028a06bc00101ae3b240a340d7811a09a400085b3136a061400085b304d2334c5bc40a39d9204dc3f84079830600040c885b304d201e41538b5d1b7636f466981e90db21b9c20a4079800209a42d980a30322061c1538b5d0916334c6d38079028d028e03f849304d200040c882a716ba00040c885b3000220ac6698ec916f102360c2800103220a9c5ae408985b204b417d864680ff0004063407981c23b245634007852202e2000c079000e336423b80010dce09b408386d9032900060038cd919d611dc03c8cb70bf61b64373813905ee01fc0cd8d8f026e10740448001108e25ac3fb84c50b520792000c2170002064a03fc8250002095203cc0790db2001a03ccd8f00f2001c03f808d0dce09b44ad84a31325023603f807911a225ac0718137121901fe66c8007026e363c0998079028e0234054837719d632dc37380d701c22af403f82a70145035e0e58e5b10b101fe56a8dbd006206e403f408d800e041c0e881da80f3363c09b808d000e06fc099807901ae04a407080d912d6387c1538031156103660708007041e387a03cc13700f2041c0ea4079826e301c003813319d604a45a580a90bd201e2046c137011a065c003408d811a039c06c810785a2001a06cc007093a07ca046c007026633ac2d98cd9180e1684054812900f327cc37d818103f62caa038c5a504b210da014c4bf097205ac13b812100e1001e6c7800719b20ddc23b85a1180e0bc40998029009201e44778913115a028448089c71a62388203cc5d902da0c0c24f88a5051603844878abd15c2084c0b78aac80933c4c3fe4029980e0bc40038cd906ee0b5c23b8049021e01e418481330aae0dac24f86e9028e066c32c841b0d5e0fc409c80db005101e641f880b065e20aa024cc0705e20b5c66c8477009209541fe8079029a22d203cc127030209341ab4049824e336460382f10266001c2ab837708ee16840248181093e126c55e8b2b028e0c4c07084a7016612cc0188e17116e2fb42e68d971b4501260038527024e301c178813305ae16842ec82fb0092051c463821b072212743c282570c62253c32f87130c0201d430c82b7083225dc1398987058a220c43d808d073611a2024c2fb0302049c66c8c0705e204cc1bb82d7049a235c728849d10ba22fc01480db069500a60d48322800f00a409b800700920c0c24f890d03ba051a024ccd908ee1fdc4128839021e0cbc4024007826e00a460382d719b202a42d084fd009201e4087810702720c0406c800710921fe441384c50b5a0fba003c53d0b26048c09e817f088e001a06cc83b028e0ecc3f940798b4233646038079009204dc0148377020e074c18980d903ae028c55a80e102d9075e153813b00622e9206cc13b01b212cc018801b0367044c0d94151893e20e2014cc0719b200a40eb821d043e0bc40a8421f931601244c6421d880e012447141d790a22154024c4fb0092026a0a8c5a119b20ddc23b8c0700f203840508151020e25044dc832f1241054618983bd156900a62d98cd906ee168460380291316238c42882a700f2) (q (ReplayFast.packedGroup 6 0x10a00ac06f002a010c24f899280df0054038806f132501c6373847280df005424c86e700dd017603d8129138e18c431c86970dc61752021c99f002b005402189b9002a010c055807b1a321b5c60489210dc218dc00f8851138e0bb447140438156127c181807b0b2a179436b8be3039d005602180ab18960052021c0ab0086031c4b58005072601ec02e85fb05ee176c2a881810ae61b8c5668b7b0cda007406f80a91cc20cb45bb82a918961b3404f807116e5009e22e8026815702ac06680ab0dce127c05d40238046048a0a8c45d0041015e22e8057072505362188ec70b6104fe781892a821b0ae476d4005800a17ea082c17502fa29ca07ac5fb061e0112077c5170a3e08ca02bc0310366015a06ec06902620344061c169086900e6058803880270d4c21180d100261c9406140bf80f6007a05ac0dd128501ee17482e700f60a04087407b85d20112033c07700ce01ea03ac19101d60e7403b807b02e6070a022c015008a019608280ee80a3352c1ac40458dce0112024c3f1094a0392022c015020e127c0724015802a014405a8064802b0054022839d009201942cf83ad093a20e2024c09f00920b7400f406580ca01462f98051009204fc24f836b028e1ba42ff81b080cb014400a839d00920b7403286e710a2055409c8553009203d42cf846508ce062408689fd0669019640b881d075a167c03a4051808a005600a8051093e20442538051829a059c00ac015073a019465b805102a202fc405415187da2d3a032c065002a0e7402482dd05fa09e44e0815080cb01940a6ccb7002b0e7400a804905ba007c04f8157029a0fc20abc1ad099a169467585fb0bb6001436c839303be1a74204414d802a012416e801f013e169467581390db20b7400f89f300a608fc24c8838802b012409c82f903c60b7400a804910561c5c0284015809204e416e814d0dae34e400a414381d60852063c5fb08ba050a027c191018e2d82022c00b009203d426b85a5008a167c12c82b1009e0a0a082c49d020d01260828f0f073a055c024803702b63c4c3fe85db02660e340d1415b820a0e740ab8049006e0f3a024c0490fde00ec70b8f1102ae3c3c65b86d9040204e410c87f682af055c3f7849d0fe5055e0ab87f90dce05741f881050ffa1fdc0ad831482bb1b9c25287fc82af055c024c6e70091055e3f786d91e21054e35486ab1cce388c0d7823b046105360f183070a7a17d20a5c0b3196e2682059c5f30165033624e80cc828700141c94137889602e207bc13d199a0b5205fc0e510aa163c63b86e30cda14a426e87fd0742098405f81251a6604e407b8055090903de17f817f01ee08ec0f58bf1065903de029823f10a2322416340bf81ca21542c78c770dae1a5c1c88e0f105502d624e883e813b04dc03ac09f003d014641f800780a2001c03a81f71d7501d60c08051017d001e0c08051017e060402880b50296001a033c173164d001e4de84470302014405a82e9003e019c67e8b2b08220bb446b82a7000e2d72033c9e9016a2da417d82ff1226224c1768239075e235c4d989b90b52019a028c18f135a01d4028845d0b3e009e00d80271c2e01341514051816a0ba40a38d190dc619b40c789ad003e01d40bf8051013e094400d80311372044c215809d112501462d2859f028612cc0288f090fc501d605a814705d226f469c86dd0d0e1a2403a89990b56109c27384cd11ad01d605a814705d226f40c789ad003e01d407b82ed026602845a540f791ae03dc6574075828e05fc25980130c7601d446b8031034101d605a82e91a721b8c33686e10c6e1b5c209801f05da244c09980a105f61c4c55e82c316923984196807503c210a42da823b04122d142658b4c829700dc5bd40bf81d62dea028c237016202dc05f805117fe12cc3958db7008e08b419c8e350ec60572030c3dd07b2376a019c7e300c200ca0a4caf902f229ca09ec1f119e504ee2e684af0b910006000820681eb000407a40f1800203c209bc001085904b6000835e825700041b341238002113a08ec0011121041e000883c820b00043fd40f3800220a2077c001103503b6000880881d7000423e40e7800226ea072c00110ad038e00089d081c3000445040cf8002272a066c00112d9032e0008972817b00044a240bb8002273a05ac001137d02ae00089b6814b000447340a38002235204fc00105e90206000848280ab00042404045856201540d380810f820bb4022809f1a1a064405286d9014502962d28ca51a69028e00083131bde0b04198847d0345027e0008c6a808b167c02a82b101021f040ff81a704b21694235828d014a011428b80d6808b0a7414f8045039a08ac052408180aa09f418e40558b3e0ac412c8285023a02ac379805501d6361c23c405585620964142811d0ae6145c052846a800b312c00286e719d6020425c80bf00a902060028cb70dce351c2fb851b19d61b642ed80811c2e386c56f824b0415020600080130c7633f470b848105ea2b7c6a58d0d052206f41a1400589661b9c65b8d47010200141648032810304842fb818d1c2602dc34f4033969605cc5524005896612dc3738cb71a8e1b640198081000a223424e887881030c5c47b400582fe1b6465b86e7000a00cc4b584b71a8e33ac040895b07963a3c144837b11a1020600081e30db21b9c01982d705ee) (ReplayFast.packedGroup 6 0x17742ed8003014204a409385dd0166129c2c588f11e160634058826e8033000c00c817502e605bc4ee814f13a9006600189e302f605f44ed814f13a500462ee80448007121c03a839300060564001873f0032027462580108033045c00c401180061cfc0088117013a00662d2819d1bb1004603a8023003201d2001c4f716a601d400880030042139402240038006004404e819d0171004603a80030022006622e80008023004403a80a90979004600180750e9a0002001c003009e027403a84bf1896008a001c04f013a004400c80031865013e03a804f097a013c2d280d70345013e05c80750042169406b401b9e0e3894089818d029e384c5fb80d51e0e0444022801b008f011c2d28295053203ba00dc0b7020a01aa00cc51b0a4204f40f880c507b5005e0c1808880270b241658001012a01c428c80131be605a2009c09f02d10006625801708de005c00982f718960a0400c82c9058e006c000849f094e257432288b6803704ac00f4019802e312c163801700260c3462582610502177402d80191c5e385c060801b0232044c11680db053e2b7c221804f00aa06dc02840198026312c00b85dd05020c3402d873f0532300413081eb05a608b41a480d300aa036c10283b500420eec6a580850e3e10e400c405b96a6351c04b8c8a809f006c08986a480970bdc0648c010fa900ce00f805d092604aa014c16d00c5005e02581eb0bba005c08680cd0051005e009830d002e04e4019816d043100ce025801303d617741c980330152013c01f8d1b186e15dc02d80d100c1013e0258393050200cc0548c4b00260bdc00b830d0272043c02781eb0bba02e408b8055183613241ee8b531c9235b4081859909b2127c33d81068067004c242803f0d21005e0258013061a0a0400b83fb015200cc1c9813700fe03a2019c4ef02da00cc1648062802f004c1868261050217740348e2f003605b4026811300c633f403c816b0a960e0414f806d002e0f7203cc6fb02de2442034c04b0026312c14085dd072612fc6a6802300b62d4c01f8c8a8097312c0258664809f215464080e480970644009826103d6177402782d301720a6407d839d01a60d24040820516a601f478280850095013e0c88013050200fc2bb8c010cee013a02ec0f10739013e00981910592058a01fc2c90bba2d4c09f401384c20a040f582d50026084401f819101b201e466b403f807e004c108826103d60b54027805d0702029c2b1813080bb013c034826103d60b5402e8dc9025a12f202ec0c3009f01a41408e2f0036044c6d2403f850207ac13082d5002600fc034804f00ba38bc7838da480bb0c2c1cc404f84c2084407b804f0e1100fe130801300d20a0401f804f03020bfc5b4404f9c5e006c07c829c807f004c625804f01960bfc01f404f802601a4625828105fe00fc4b88955117e0a9c605837d0cd100fe130821101ee020c54b4013807e004c027849f0239013e034803f093e004c0f58bf305ae0a04181888f09222162009c1eb17e60b5c140823900ba163400980a50a4a0c0c02784a704f225a2009c05d093e0a042c6823903d62fcc16b85f9048209840f582d50aa617740ae8013016501760348281093e0294051828b01cd00fe0348c4b0502001c02e803f010e0002052c5dd02bd021e62580e3050202942c982a70472033c2ee8b4f0aa602f40af8e5d0a4e054c368403f80d2312c00381eb17e60b5c140858d0bca12743708637007e22fc4e3894e807f01a4625800703d62fcc16b82810b1a179424c86dd0d1208e42ee803f119a052c4ce82a70b5239742dc815d09ce05da01fc5530bba2d3c0f58bf305ae0a042c680691896001c2f286e10c6e08e413082d5024a004c1f2815d010e00fc05a408791be271c4c3405d90ba038402e888280d309840f582d5186e0a0406e8e2f010e01a40a782a0810f037401d82811c5e09840f582d51a36312c14e8ef11e0e021c1638381139206ea06ec70904c207ac06e82d480e307ac2ee810d01be03da014c07100aa00a20c3cef51c260464393403f8a5a13a401f406f8df201ba0c2c11300350306090801a802b084400a8218804f155c01340158aae0302005c00b002905de246801482e3155c110416d8aae386a0b5c55703f500a601480148137026c00a4095812a00520b4c19900290586138801482bf0ebc00a415d873e00520adc1710029003e007801482af159c00a415598fa00520a3c20d002904ee0b58014821b311c00a40df9bde0052066cc190029031e36c80148177155c28240ab8a8e005204fc249002901c6200801480df15a400a4027802a01bc013849f023a127c0a38595093e149425388750702013c4454027989601bc013801500e2224c24e887f0952038444f858f0a4a1cbc396888311da1b7c36e86ab0d12027c1d08d03113614b429c85e109d2388c72e845108a6070476e855a813f312c0708893110621c4195866080e3225c2458892804f312c4498c4b00de122c44b8c4b01c202fc02082ed004e04e2037cc4b0166224c24f8499110d019e1308e3e80b3096402c404f80f6320a021c4b70275005600a8043032e262a021c49f028e00560558015095201ec021806f009d010e03780150916061425481910086019c41c4043802a010c0c58cfd0bf901be00a84a901d5010e00a84a90219005600a806f094a))) (q (ReplayFast.packedGroup 5 0x9c008801e804f01ec011c0f502860094072836b0dd21a6422e8015027201140118064804b00040224023820e17745a780ed01e639b4710401d802202fa00dc09f0136051c04840198002001a008c045080a0bb40874003832204cc001400f81a602b2003c133000b000c007816f02ea006c0a78b11001e05bc001803b000a01d400c80a9003600445a9814f1df202c40c6808b03da12cc70b802b01ea01e400382c700720e0405d401b801e05bc0b98a63000601d400c84b30152001401d8e17001e05cc6c381131c26063422c80990036167c04e81851a66014c057805f1546294c5048055004e0dd408583a1047a1b1a00dc0030226063404c8e17007611647098d8700ea006425980a9001e05d40b98021015e2a5c02f8aa314a6014c504826905220dd400e810b006a2a3c31181c70d590066001803b1c2e003c00880750032006c0e2876b097211740ce802080370064002800f000601d401d8e1702de05cc003802f09721dac5314005800a008c001800f02de05cc0088075003600947098f0b02b612e4003819d14c5006e002800f02de05cc001801b1c2600960898a6280370014007817502e62a5c0018e17007601d4054815b02aa04ec259800500461694007816f02e600440ab80ab0626298c089829100360a540e48459084206ac03982de800b000c01d8075000a17ec015815b01520062002c00f00ea009400180b1031a04840a7844300222d4c0458ef9007605d40b7800516222ab4054802b0282055411282c6804b001c0074023801e01d401080c702c2001a010c0010139001e23080b30252001a00cc0031df200445a9800500321f8c07a400580ea000c058818d024212e477c814f00222d4c002844307a61f8c163401980ee1182007c0031c2e00ec007811308b2384c3b5814f1b0e01d42548a73015e2d1c55e8053003228940be83cd003a2d0c1488299166e2cbc0b28109004a0dbc59684cb1689003e0a4800300ea003c25980a9004200ec0088b5301623be477f802b031a03fc5a4805315f2289459b8b47157a10cc01685cb038e024a007c00f0042000c01d8e170d4a02c43bd807708c20b1c02c83810235003e008809d001e00040018395004605e457c40238b66000c03a8a5514961a9408084a9015212cc5368a6f06ea10cc369400f813a09846998d130042000c01d801101623bfc6a3808f001e009c14f811b0702048c2aa846080430084033809c8043000c01e8eff16e100665a3806f00a5004600880190bb6161c2ee800300ea385c01d8021009a162c089811f045a04bc05489fc8043177404e85851c260634058804713a605e44ed40118022) (q (ReplayFast.packedGroup 4 0xc099846d001600ec70b8063005218f40c38ef5033e061400d400b800a001c09980031b22003401f800b001e00dc0a88122801f012c33b87d480170014001813505dd001e0038003001a002a003c005026a000c003400d800a000c6f58132800f0bbc00c400380060062000c0010265000e00780070006098400282c90d7e0644006800503221c240618171022a097a003c011001e001400382c91e0e0bb40188da48023003c003800505920e4c6e481a51b49003e159809d001e00141648056801f0acc78b819101d6003c5bd8db304ea005c573400d80261c22005c03300130114000800900160e72004c009008a312c0248045017e00341648004801b01141308045183e00240228c4b003a20ac2ca88ed0dc619b403d800d004238fc0088139028a08fc73b801500a605fc6e48df30e71004600480451896008400e8011105616544768e3f0d7e06bc36f86a90bba08e4426852d029a0d44273881d0eaa2fe45a78382802300240228c4b003a20ca006c009008a312c07e4009808a007c012814308ba00442a98041004e001400484b5001a0d4a008c023189602fc0088166804f117402084b90076385c021876b082d007e0228139003e009c371866d004a008c17f859d00f602fc11f808d0651009e62580230a4a32f4415401f8046) (ReplayFast.packedGroup 0 0x1200140008007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20263 : (runProg 6 (evenMask 217) (s20263,get4 s20263 0) p20263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h114 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u86 Z2786 86) 114) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s20263 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4841 u78 78) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1114 86),(R (R Z6712 u64 64) u128 128),(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2064,Z3337⟩,⟨⟨(R Z276 u78 78),(R (R Z5269 u106 106) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1336,(R (R Z6945 u64 64) u128 128),Z1336,Z1336⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3690⟩,⟨⟨(R u4 Z548 4),(R Z5550 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1562 32),(R Z7198 u46 46),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2709,(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5766 u106 106) u109 109),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u68 Z1854 68),(R (R Z7530 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2933 121),(R Z4577 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4861 u78 78) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,Z6773,Z1161,Z1161⟩,(R u121 Z2123 121),Z3415⟩,⟨⟨(R u4 Z341 4),Z5312,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z7026 u64 64) u128 128),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u47 Z2418 47),Z3756⟩,⟨⟨(R u68 Z590 68),Z5583,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1618 32),Z7299,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2751 117),(R Z4213 u106 106)⟩,⟨⟨Z864,Z5815,Z864,Z864⟩,⟨Z1924,(R (R Z7687 u64 64) u128 128),Z1924,Z1924⟩,(R u121 (R u114 Z2977 114) 121),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4885 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1200 32),(R (R Z6868 u64 64) u128 128),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2238 u111 111) u123 123),Z3501⟩,⟨⟨(R u68 Z379 68),(R Z5373 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1470,Z7072,Z1470,Z1470⟩,(R (R Z2505 u111 111) u128 128),Z3835⟩,⟨⟨Z657,Z5704,Z657,Z657⟩,⟨Z1712,Z7364,Z1712,Z1712⟩,(R u117 Z2833 117),Z4293⟩,⟨⟨(R u4 Z978 4),Z5846,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1974 u118 118),(R (R Z7781 u64 64) u128 128),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3092,(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5224,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6913 u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2276,Z3596⟩,⟨⟨Z459,Z5413,Z459,Z459⟩,⟨Z1507,(R (R Z7144 u64 64) u128 128),Z1507,Z1507⟩,(R (R Z2660 u113 113) u123 123),Z3878⟩,⟨⟨(R u15 Z711 15),(R Z5731 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1815,(R Z7449 u46 46),Z1815,Z1815⟩,(R (R Z2906 u118 118) u128 128),Z4510⟩,⟨⟨Z1023,Z6252,Z1023,Z1023⟩,⟨(R Z2028 u111 111),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4791 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4847 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z6730 u64 64) u128 128),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,Z2071,Z3353⟩,⟨⟨Z311,(R Z5285 u109 109),Z311,Z311⟩,⟨Z1340,Z6976,Z1340,Z1340⟩,(R u47 Z2404 47),Z3710⟩,⟨⟨(R u4 Z560 4),(R Z5559 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),(R (R Z7237 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2724 53),(R Z4038 u78 78)⟩,⟨⟨(R u32 Z777 32),(R Z5783 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1862 68),(R (R Z7596 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2944 121),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4866 u78 78) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1172,Z6783,Z1172,Z1172⟩,Z2151,Z3424⟩,⟨⟨(R u4 Z351 4),Z5336,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1412 32),Z7038,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2454,Z3789⟩,⟨⟨(R u15 Z603 15),Z5654,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7305,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2761 53),Z4234⟩,⟨⟨(R u114 (R u86 Z897 86) 114),(R Z5820 u109 109),(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨(R Z1946 u46 46),(R (R Z7722 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z3001 57),Z4672⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4895 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1212 86),(R (R Z6883 u64 64) u128 128),(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z2243,Z3543⟩,⟨⟨(R u65 Z415 65),(R Z5382 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1476,(R Z7078 u46 46),Z1476,Z1476⟩,(R u114 Z2601 114),Z3858⟩,⟨⟨Z664,(R Z5710 u106 106),Z664,Z664⟩,⟨(R u114 Z1744 114),(R (R Z7391 u64 64) u128 128),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u117 Z2843 117),Z4310⟩,⟨⟨(R u4 Z989 4),Z5852,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1978,(R (R Z7796 u64 64) u128 128),Z1978,Z1978⟩,(R (R Z3099 u123 123) u128 128),(R (R Z4776 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5234,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,Z6923,Z1288,Z1288⟩,(R Z2289 u106 106),Z3616⟩,⟨⟨(R Z487 u78 78),Z5521,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1516 32),(R (R Z7172 u64 64) u128 128),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2671,Z3882⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5744,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u4 Z1825 4),(R (R Z7460 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R Z2911 u118 118) u128 128),Z4526⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z6348 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,Z2033,Z3203,(R Z4797 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4851 u78 78) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z6740,Z1129,Z1129⟩,Z2079,Z3372⟩,⟨⟨(R Z329 u79 79),(R Z5290 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1373 91),(R Z6997 u46 46),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u47 (R u15 Z2410 15) 47),Z3726⟩,⟨⟨(R u68 Z574 68),(R Z5564 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,(R (R Z7264 u64 64) u128 128),Z1594,Z1594⟩,(R u53 Z2732 53),Z4190⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5791 u109 109),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u53 Z1879 53),(R (R Z7642 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2949 57),(R Z4622 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4872 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R (R Z6792 u64 64) u128 128),Z1177,Z1177⟩,Z2189,Z3451⟩,⟨⟨(R u68 Z365 68),(R Z5355 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1424 91),Z7057,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2491,Z3826⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5671 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z7342 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2809 53),Z4257⟩,⟨⟨Z924,(R Z5829 u109 109),Z924,Z924⟩,⟨Z1954,(R (R Z7740 u64 64) u128 128),Z1954,Z1954⟩,(R u57 Z3013 57),Z4714⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4900 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1224 86),(R Z6897 u46 46),(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2256,Z3568⟩,⟨⟨(R u65 Z424 65),(R Z5393 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,(R (R Z7117 u64 64) u128 128),Z1495,Z1495⟩,(R (R u114 (R Z2608 u113 113) 114) u118 118),Z3862⟩,⟨⟨(R Z676 u46 46),(R Z5717 u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1782,Z7412,Z1782,Z1782⟩,(R u117 Z2847 117),(R Z4389 u109 109)⟩,⟨⟨(R u68 Z1004 68),Z5872,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R (R Z7811 u64 64) u128 128),Z2007,Z2007⟩,(R u57 (R u53 Z3110 53) 57),(R Z4781 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5257,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1313,(R Z6928 u46 46),Z1313,Z1313⟩,Z2293,Z3633⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5534 u109 109),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u86 Z1535 86),Z7180,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u114 Z2694 114),(R Z3894 u78 78)⟩,⟨⟨(R u15 Z719 15),Z5751,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1833 4),Z7472,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2918 57),Z4552⟩,⟨⟨(R u117 Z1064 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2047,(R Z3209 u118 118),(R (R Z4816 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4856 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z6749,Z1146,Z1146⟩,Z2083,Z3384⟩,⟨⟨Z334,Z5305,Z334,Z334⟩,⟨(R u91 Z1384 91),Z7009,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u47 (R u15 Z2414 15) 47),Z3735⟩,⟨⟨(R u68 Z583 68),Z5570,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1611 32),Z7295,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2744 117),Z4209⟩,⟨⟨(R u1 Z814 1),(R Z5795 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R (R Z7672 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2956 57),(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4879 u78 78) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R (R Z6847 u64 64) u128 128),Z1181,Z1181⟩,Z2219,Z3458⟩,⟨⟨(R u68 Z372 68),Z5366,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1436,(R Z7064 u46 46),Z1436,Z1436⟩,(R (R Z2501 u111 111) u128 128),Z3830⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5684 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1698 65),Z7356,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2819 53),(R Z4274 u106 106)⟩,⟨⟨(R u91 Z961 91),(R Z5834 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1965,(R (R Z7762 u64 64) u128 128),Z1965,Z1965⟩,(R Z3074 u64 64),Z4729⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5200 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6906,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2268,Z3591⟩,⟨⟨(R u65 Z431 65),Z5399,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1501 32),(R Z7133 u46 46),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2634,Z3874⟩,⟨⟨(R u15 Z707 15),(R Z5727 u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1805,Z7434,Z1805,Z1805⟩,Z2878,Z4410⟩,⟨⟨(R u68 Z1012 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2022,(R (R Z7836 u64 64) u128 128),Z2022,Z2022⟩,(R u121 (R u117 Z3136 117) 121),(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R Z251 u22 22),Z5264,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1327,Z6936,Z1327,Z1327⟩,(R (R Z2395 u106 106) u109 109),Z3645⟩,⟨⟨(R u91 Z529 91),Z5539,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1555 32),(R (R Z7187 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2701,(R Z3993 u78 78)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5761 u106 106) u109 109),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u4 Z1838 4),(R (R Z7482 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2927 57),(R Z4569 u106 106)⟩,⟨⟨(R u86 Z1104 86),(R (R Z6652 u64 64) u128 128),(R u86 Z1104 86),(R u86 Z1104 86)⟩,Z2056,(R (R Z3259 u123 123) u128 128),(R Z4823 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4842 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1116 86),Z6716,(R u86 Z1116 86),(R u86 Z1116 86)⟩,Z2066,Z3339⟩,⟨⟨(R u15 Z301 15),(R Z5276 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1337,(R (R Z6958 u64 64) u128 128),Z1337,Z1337⟩,(R (R Z2400 u78 78) u106 106),Z3691⟩,⟨⟨(R u4 Z551 4),(R Z5551 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7200,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,Z2710,(R Z4029 u78 78)⟩,⟨⟨(R u15 Z762 15),(R (R Z5767 u106 106) u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1857 68),(R (R Z7556 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2934 121),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4863 u78 78) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R Z6775 u46 46),Z1163,Z1163⟩,(R u121 Z2125 121),Z3417⟩,⟨⟨(R u4 Z345 4),Z5329,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z7030 u64 64) u128 128),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u47 (R u15 Z2419 15) 47),Z3763⟩,⟨⟨(R u68 Z592 68),Z5585,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1620 32),Z7301,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R (R u117 (R Z2752 u113 113) 117) u118 118),(R Z4214 u106 106)⟩,⟨⟨(R Z885 u22 22),Z5816,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1937,(R (R Z7696 u64 64) u128 128),Z1937,Z1937⟩,(R u121 Z2979 121),(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4887 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1202 32),(R (R Z6873 u64 64) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2240 u111 111) u123 123),Z3505⟩,⟨⟨Z384,(R (R Z5374 u106 106) u109 109),Z384,Z384⟩,⟨Z1471,Z7073,Z1471,Z1471⟩,(R Z2506 u128 128),Z3837⟩,⟨⟨Z658,Z5706,Z658,Z658⟩,⟨Z1734,(R (R Z7369 u64 64) u128 128),Z1734,Z1734⟩,(R u117 Z2834 117),Z4303⟩,⟨⟨(R u4 Z982 4),Z5848,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1975 u118 118),(R (R Z7786 u64 64) u128 128),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3093,(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5227 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2278,Z3613⟩,⟨⟨Z461,Z5414,Z461,Z461⟩,⟨Z1510,(R (R Z7151 u64 64) u128 128),Z1510,Z1510⟩,(R (R Z2661 u113 113) u123 123),Z3879⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5734,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1816,Z7451,Z1816,Z1816⟩,(R (R Z2907 u118 118) u128 128),(R Z4513 u106 106)⟩,⟨⟨(R u53 Z1038 53),Z6260,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2029 u111 111),(R Z3180 u64 64),(R Z4792 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4848 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u86 Z1126 86) u118 118),Z6732,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,Z2073,Z3355⟩,⟨⟨Z317,(R Z5287 u109 109),Z317,Z317⟩,⟨(R u91 Z1368 91),(R (R Z6981 u64 64) u128 128),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u47 (R u15 Z2405 15) 47),Z3712⟩,⟨⟨(R u4 Z561 4),(R Z5561 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1573 15),(R Z7253 u46 46),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2725 53),(R Z4042 u78 78)⟩,⟨⟨(R u32 Z778 32),(R Z5785 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1863 68),(R (R Z7604 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4867 u78 78) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1173,Z6784,Z1173,Z1173⟩,(R Z2157 u46 46),Z3425⟩,⟨⟨(R u4 Z352 4),Z5338,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1418 u27 27),Z7042,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u47 Z2459 47),Z3799⟩,⟨⟨Z609,Z5656,Z609,Z609⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z7306 u64 64) u128 128),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2806,Z4242⟩,⟨⟨(R u114 Z899 114),(R Z5821 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1949 u46 46),(R (R Z7726 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3002 57),Z4698⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4896 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1215,Z6885,Z1215,Z1215⟩,Z2245,Z3563⟩,⟨⟨(R u65 Z418 65),Z5387,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,Z7080,Z1479,Z1479⟩,(R u114 Z2602 114),Z3859⟩,⟨⟨Z666,(R Z5713 u106 106),Z666,Z666⟩,⟨(R Z1760 u106 106),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2844 117),Z4373⟩,⟨⟨(R u4 Z990 4),Z5868,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z1982 47),Z7797,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R (R Z3100 u123 123) u128 128),(R Z4777 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5247,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,Z6924,Z1302,Z1302⟩,(R Z2290 u106 106),Z3617⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5524 u109 109),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1519,Z7173,Z1519,Z1519⟩,Z2672,Z3883⟩,⟨⟨(R u15 Z716 15),Z5747,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1827 4),Z7461,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2914 57),Z4542⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z6412,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,Z2038,(R (R Z3205 u118 118) u128 128),(R Z4798 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4852 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,Z6742,Z1134,Z1134⟩,Z2080,Z3373⟩,⟨⟨Z330,(R Z5291 u109 109),Z330,Z330⟩,⟨(R u91 Z1375 91),(R (R Z7000 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u47 (R u15 Z2411 15) 47),Z3727⟩,⟨⟨(R u68 Z577 68),(R Z5565 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z7282 u64 64) u128 128),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2735 53),Z4198⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5792 u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u53 Z1885 53),(R (R Z7651 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2950 57),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4875 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,(R (R Z6828 u64 64) u128 128),Z1178,Z1178⟩,(R u47 Z2196 47),Z3452⟩,⟨⟨(R u68 Z366 68),Z5356,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1429 91),Z7058,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2493,Z3827⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5672 u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1689 65),Z7343,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2810 53),Z4258⟩,⟨⟨(R Z938 u27 27),(R Z5831 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1957,(R (R Z7747 u64 64) u128 128),Z1957,Z1957⟩,Z3052,Z4718⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4901 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1233 u96 96),(R (R Z6900 u64 64) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2258,Z3569⟩,⟨⟨(R u65 Z427 65),(R Z5394 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,Z7118,Z1498,Z1498⟩,(R (R u114 (R Z2609 u113 113) 114) u118 118),Z3866⟩,⟨⟨(R Z677 u46 46),Z5721,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1787,(R (R Z7422 u64 64) u128 128),Z1787,Z1787⟩,(R u117 Z2848 117),(R Z4390 u109 109)⟩,⟨⟨(R u68 Z1006 68),Z6040,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2010,Z2010⟩,(R u57 (R u53 Z3116 53) 57),(R Z4782 u78 78)⟩⟩,⟨⟨⟨Z225,Z5259,Z225,Z225⟩,⟨Z1314,(R (R Z6931 u64 64) u128 128),Z1314,Z1314⟩,(R Z2294 u106 106),Z3635⟩,⟨⟨Z493,Z5535,Z493,Z493⟩,⟨(R u86 Z1544 86),Z7182,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2697,(R Z3982 u78 78)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5752,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u4 Z1834 4),(R (R Z7473 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2920 57),(R Z4553 u106 106)⟩,⟨⟨(R u117 Z1065 117),Z6544,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2050,Z3211,(R (R Z4818 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4857 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R (R Z6763 u64 64) u128 128),Z1153,Z1153⟩,(R u57 Z2086 57),Z3385⟩,⟨⟨(R u4 Z335 4),Z5306,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u91 Z1389 91) u123 123),Z7010,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u47 Z2415 47),Z3737⟩,⟨⟨(R u68 Z586 68),Z5571,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1612 32),Z7296,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2745 117),Z4210⟩,⟨⟨(R u65 Z840 65),Z5801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),(R (R Z7677 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2973 121),(R Z4637 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4880 u78 78) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R Z6852 u46 46),Z1182,Z1182⟩,Z2224,Z3489⟩,⟨⟨(R u68 Z373 68),Z5369,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1446 u96 96),Z7066,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2502 u111 111),Z3831⟩,⟨⟨Z653,(R Z5686 u109 109),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z7358 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2820 53),(R Z4275 u106 106)⟩,⟨⟨Z966,(R Z5835 u109 109),Z966,Z966⟩,⟨Z1968,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1968,Z1968⟩,(R Z3075 u64 64),Z4730⟩⟩,⟨⟨⟨Z175,Z5201,Z175,Z175⟩,⟨(R u121 Z1268 121),Z6907,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2273,Z3593⟩,⟨⟨Z436,Z5401,Z436,Z436⟩,⟨(R u32 Z1503 32),Z7135,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2635,Z3875⟩,⟨⟨(R u15 Z708 15),(R Z5728 u109 109),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1808,(R Z7440 u46 46),Z1808,Z1808⟩,(R Z2880 u64 64),Z4414⟩,⟨⟨(R u68 Z1013 68),Z6172,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2024 u111 111),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R Z254 u22 22),Z5265,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1330,Z6937,Z1330,Z1330⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3651⟩,⟨⟨(R u91 Z535 91),Z5540,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7191,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u114 Z2703 114),(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z5763 u106 106) u109 109),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u68 Z1848 68),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2928 57),(R Z4570 u106 106)⟩,⟨⟨(R u86 Z1105 86),(R Z6660 u46 46),(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2058,(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z4824 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4845 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1119 86),Z6719,(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2067,Z3351⟩,⟨⟨Z304,(R Z5277 u109 109),Z304,Z304⟩,⟨Z1338,Z6964,Z1338,Z1338⟩,(R u47 Z2402 47),Z3694⟩,⟨⟨(R u4 Z554 4),Z5552,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1567 15),(R (R Z7201 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2717,(R Z4033 u78 78)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5773 u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1859 68),(R (R Z7577 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2940 121),(R Z4579 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4864 u78 78) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1165,(R (R Z6778 u64 64) u128 128),Z1165,Z1165⟩,(R (R Z2131 u106 106) u109 109),Z3418⟩,⟨⟨(R u4 Z346 4),(R Z5332 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1394,Z1394⟩,(R u47 (R u15 Z2420 15) 47),Z3784⟩,⟨⟨Z599,Z5586,Z599,Z599⟩,⟨(R u32 Z1623 32),Z7302,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2755 53),Z4218⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z5818 u109 109),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1940,(R (R Z7704 u64 64) u128 128),Z1940,Z1940⟩,(R u121 (R u114 Z2981 114) 121),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4888 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1209 86),(R (R Z6877 u64 64) u128 128),(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R (R Z2241 u111 111) u123 123),Z3538⟩,⟨⟨(R u1 Z389 1),(R Z5379 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,Z7076,Z1472,Z1472⟩,(R u57 (R u53 Z2518 53) 57),Z3841⟩,⟨⟨Z660,Z5707,Z660,Z660⟩,⟨(R Z1735 u50 50),(R (R Z7376 u64 64) u128 128),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u117 Z2835 117),Z4306⟩,⟨⟨(R u4 Z984 4),Z5849,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1976 u118 118),(R (R Z7790 u64 64) u128 128),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3094,(R (R Z4774 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5228,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6917,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2285,Z3614⟩,⟨⟨Z462,Z5416,Z462,Z462⟩,⟨(R u32 Z1512 32),(R (R Z7162 u64 64) u128 128),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R (R Z2665 u113 113) u123 123),Z3880⟩,⟨⟨(R u15 Z713 15),Z5735,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1818,(R (R Z7452 u64 64) u128 128),Z1818,Z1818⟩,(R Z2908 u118 118),(R Z4522 u109 109)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6292 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2030,(R (R Z3181 u46 46) u64 64),(R Z4794 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4849 u78 78) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z6733,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,Z2076,Z3357⟩,⟨⟨Z323,(R Z5288 u109 109),Z323,Z323⟩,⟨(R u91 Z1370 91),Z6983,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u47 Z2407 47),Z3713⟩,⟨⟨(R u4 Z563 4),(R Z5562 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1590 91),(R (R Z7256 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2726 53),(R Z4045 u78 78)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5787 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1864 68),(R (R Z7622 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2946,Z4610⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4868 u78 78) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1175,Z6787,Z1175,Z1175⟩,(R Z2159 u46 46),Z3427⟩,⟨⟨(R u4 Z353 4),Z5339,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1422 91),(R (R Z7052 u64 64) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u47 Z2461 47),Z3806⟩,⟨⟨(R u15 Z615 15),Z5659,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z7319 u64 64) u128 128),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u53 Z2807 53),Z4249⟩,⟨⟨(R u114 (R u86 Z908 86) 114),(R Z5822 u109 109),(R u114 (R u86 Z908 86) 114),(R u114 (R u86 Z908 86) 114)⟩,⟨(R Z1950 u46 46),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z3010 57),Z4701⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4897 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1218,Z6886,Z1218,Z1218⟩,Z2248,Z3564⟩,⟨⟨(R u65 Z421 65),Z5389,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1481,(R (R Z7081 u64 64) u128 128),Z1481,Z1481⟩,(R u114 Z2606 114),Z3860⟩,⟨⟨Z669,(R Z5714 u106 106),Z669,Z669⟩,⟨Z1765,(R (R Z7397 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2845 117),(R Z4381 u106 106)⟩,⟨⟨(R u68 Z999 68),Z5870,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1986 47),(R (R Z7802 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R (R Z3101 u123 123) u128 128),(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5253,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,Z6926,Z1310,Z1310⟩,(R Z2291 u106 106),Z3619⟩,⟨⟨(R Z490 u106 106),Z5525,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u86 Z1531 86),Z7176,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R Z2692 u50 50),Z3884⟩,⟨⟨(R u15 Z717 15),Z5748,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1828 4),Z7466,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2916 57),Z4545⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z6489 u64 64) u128 128),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,Z2040,(R (R Z3206 u118 118) u128 128),(R Z4814 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4854 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z6744 u46 46),Z1135,Z1135⟩,Z2081,Z3375⟩,⟨⟨(R Z332 u79 79),Z5296,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1379 91),(R Z7005 u46 46),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u47 Z2412 47),Z3729⟩,⟨⟨(R u68 Z580 68),Z5567,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1607 32),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2736 53),Z4205⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5793 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u117 Z1900 117),(R (R Z7659 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2952 57),(R Z4629 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4876 u78 78) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R (R Z6838 u64 64) u128 128),Z1179,Z1179⟩,Z2198,Z3454⟩,⟨⟨(R u68 Z367 68),Z5362,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1430 91),Z7059,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2495,Z3828⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5679,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1692 65),Z7344,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2817 53),Z4260⟩,⟨⟨(R u91 Z954 91),(R Z5832 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1959,(R (R Z7753 u64 64) u128 128),Z1959,Z1959⟩,Z3072,Z4722⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4902 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z6901,Z1235,Z1235⟩,Z2264,Z3586⟩,⟨⟨(R u65 Z428 65),(R Z5395 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R (R Z7127 u64 64) u128 128),Z1499,Z1499⟩,(R (R u114 (R Z2611 u113 113) 114) u118 118),Z3868⟩,⟨⟨(R Z678 u46 46),Z5724,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1790,Z7428,Z1790,Z1790⟩,Z2857,Z4405⟩,⟨⟨(R u68 Z1008 68),Z6068,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,(R (R Z7822 u64 64) u128 128),Z2013,Z2013⟩,(R u57 (R u53 Z3122 53) 57),(R Z4783 u78 78)⟩⟩,⟨⟨⟨Z228,(R Z5260 u109 109),Z228,Z228⟩,⟨Z1325,Z6934,Z1325,Z1325⟩,(R Z2320 u46 46),Z3637⟩,⟨⟨(R Z517 u27 27),Z5537,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7184 u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2698,(R Z3985 u78 78)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z5753 u106 106) u109 109),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u4 Z1836 4),(R Z7475 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2921 57),(R (R Z4557 u106 106) u109 109)⟩,⟨⟨(R u117 Z1067 117),Z6564,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2052,(R Z3233 u64 64),(R Z4819 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4858 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1158,Z6764,Z1158,Z1158⟩,(R u57 Z2089 57),Z3412⟩,⟨⟨(R u4 Z339 4),Z5309,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z7015 u64 64) u128 128),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u47 (R u15 Z2416 15) 47),Z3739⟩,⟨⟨(R u68 Z587 68),Z5580,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1614 32),Z7297,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2749 117),Z4211⟩,⟨⟨(R u65 Z849 65),Z5810,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R (R Z7681 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 (R u114 Z2974 114) 121),(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4881 u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1189,(R (R Z6855 u64 64) u128 128),Z1189,Z1189⟩,Z2230,Z3491⟩,⟨⟨(R u68 Z377 68),Z5370,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,(R (R Z7067 u64 64) u128 128),Z1447,Z1447⟩,(R (R Z2503 u111 111) u128 128),Z3832⟩,⟨⟨Z654,Z5691,Z654,Z654⟩,⟨(R u65 Z1703 65),Z7360,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2821 53),(R Z4281 u109 109)⟩,⟨⟨Z970,(R Z5836 u109 109),Z970,Z970⟩,⟨(R Z1971 u118 118),(R (R Z7768 u64 64) u128 128),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3077 u64 64),(R Z4768 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5207,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),Z6908,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2274,Z3594⟩,⟨⟨Z440,Z5402,Z440,Z440⟩,⟨(R u32 Z1504 32),(R (R Z7136 u64 64) u128 128),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2639,Z3876⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5729 u109 109),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1813,(R (R Z7443 u64 64) u128 128),Z1813,Z1813⟩,(R Z2881 u64 64),Z4416⟩,⟨⟨(R u68 Z1015 68),Z6200,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2025 u111 111),(R (R Z7842 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4789 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u86 Z264 86),Z5266,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1331,Z6940,Z1331,Z1331⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3675⟩,⟨⟨(R Z541 u79 79),(R (R Z5543 u106 106) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1557 32),Z7193,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u114 Z2706 114),(R Z4013 u78 78)⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z5764 u106 106) u109 109),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u68 Z1851 68),(R (R Z7488 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2929 57),(R Z4573 u106 106)⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2059,(R (R Z3263 u111 111) u123 123),(R Z4825 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4846 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z6727 u46 46),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,Z2070,Z3352⟩,⟨⟨Z310,Z5284,Z310,Z310⟩,⟨Z1339,(R (R Z6970 u64 64) u128 128),Z1339,Z1339⟩,(R u47 Z2403 47),Z3696⟩,⟨⟨(R u4 Z557 4),Z5557,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z7220,Z1568,Z1568⟩,(R u53 Z2721 53),(R Z4037 u78 78)⟩,⟨⟨(R u32 Z774 32),(R Z5782 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1860 68),(R (R Z7587 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2941 121),(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4865 u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1169,Z6781,Z1169,Z1169⟩,Z2140,Z3422⟩,⟨⟨(R u4 Z347 4),Z5333,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1407 32),(R (R Z7036 u64 64) u128 128),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u47 (R u15 Z2421 15) 47),Z3787⟩,⟨⟨(R u15 Z602 15),(R Z5653 u106 106),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u32 Z1627 32),(R Z7303 u46 46),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u53 Z2756 53),(R Z4222 u109 109)⟩,⟨⟨(R u86 Z895 86),(R Z5819 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1945 u46 46),(R (R Z7711 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3000 57),Z4670⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4894 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1211 86),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u86 Z1211 86),(R u86 Z1211 86)⟩,Z2242,Z3540⟩,⟨⟨(R u1 Z392 1),(R Z5381 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1474,Z7077,Z1474,Z1474⟩,(R u114 Z2600 114),Z3854⟩,⟨⟨Z663,(R (R Z5709 u106 106) u109 109),Z663,Z663⟩,⟨(R Z1736 u50 50),(R (R Z7387 u64 64) u128 128),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u117 Z2836 117),Z4308⟩,⟨⟨(R u4 Z987 4),Z5851,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,(R (R (R Z7793 u46 46) u64 64) u128 128),Z1977,Z1977⟩,Z3098,(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5231,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z6922,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2287,Z3615⟩,⟨⟨Z464,Z5417,Z464,Z464⟩,⟨(R u32 Z1513 32),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2666,Z3881⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5737,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u4 Z1822 4),(R Z7457 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z2909 u118 118) u128 128),(R Z4524 u109 109)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z6336 u46 46),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,Z2032,(R (R Z3182 u46 46) u64 64),(R Z4795 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4850 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z6738,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,Z2077,Z3359⟩,⟨⟨(R Z328 u79 79),(R Z5289 u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1372 91),(R (R Z6991 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u47 (R u15 Z2408 15) 47),Z3725⟩,⟨⟨(R u4 Z566 4),(R Z5563 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1592 91),(R Z7261 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2729 53),(R Z4046 u78 78)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5789 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 Z1874 53),(R (R Z7632 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2947 57),Z4620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4869 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,(R Z6789 u46 46),Z1176,Z1176⟩,(R Z2161 u46 46),Z3428⟩,⟨⟨(R u68 Z361 68),Z5352,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1423 91),Z7053,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u47 Z2463 47),Z3823⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5664 u106 106) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z7331 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2808 53),Z4251⟩,⟨⟨Z917,(R Z5828 u109 109),Z917,Z917⟩,⟨Z1951,(R (R Z7732 u64 64) u128 128),Z1951,Z1951⟩,(R u57 Z3011 57),Z4704⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4899 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1221 86),Z6891,(R u86 Z1221 86),(R u86 Z1221 86)⟩,Z2254,Z3566⟩,⟨⟨(R u65 Z422 65),(R Z5390 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,Z7087,Z1485,Z1485⟩,(R (R u114 (R Z2607 u113 113) 114) u118 118),Z3861⟩,⟨⟨(R Z675 u46 46),(R Z5716 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1771,(R (R Z7410 u64 64) u128 128),Z1771,Z1771⟩,(R u117 Z2846 117),(R Z4382 u106 106)⟩,⟨⟨(R u68 Z1002 68),Z5871,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1995 47),(R (R Z7807 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R (R Z3103 u123 123) u128 128),(R Z4780 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5256,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,Z6927,Z1311,Z1311⟩,(R Z2292 u106 106),Z3620⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5531,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1533,Z7179,Z1533,Z1533⟩,(R u114 Z2693 114),Z3886⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5750,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u4 Z1831 4),(R (R Z7467 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2917 57),Z4550⟩,⟨⟨(R u117 Z1062 117),(R (R Z6492 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2044,(R (R Z3208 u118 118) u128 128),(R Z4815 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4855 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R (R Z6747 u64 64) u128 128),Z1137,Z1137⟩,Z2082,Z3382⟩,⟨⟨(R Z333 u79 79),Z5297,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u91 Z1381 91),(R (R Z7008 u64 64) u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u47 Z2413 47),Z3733⟩,⟨⟨(R u68 Z581 68),Z5568,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1608 32),(R (R Z7292 u64 64) u128 128),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u117 Z2743 117),Z4206⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5794 u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z7666 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2953 57),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4878 u78 78) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,(R Z6844 u46 46),Z1180,Z1180⟩,Z2217,Z3456⟩,⟨⟨(R u68 Z371 68),(R Z5365 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1435,Z7062,Z1435,Z1435⟩,Z2498,Z3829⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5680 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1694 65),(R (R Z7352 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2818 53),(R Z4273 u106 106)⟩,⟨⟨(R u91 Z958 91),(R Z5833 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1961,(R (R Z7758 u64 64) u128 128),Z1961,Z1961⟩,(R Z3073 u64 64),Z4726⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4903 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),Z6902,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2267,Z3589⟩,⟨⟨(R u65 Z430 65),(R Z5396 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1500,Z7131,Z1500,Z1500⟩,Z2623,Z3873⟩,⟨⟨(R u15 Z706 15),(R Z5725 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1802,(R (R Z7433 u64 64) u128 128),Z1802,Z1802⟩,Z2859,Z4409⟩,⟨⟨(R u68 Z1010 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2016,(R (R Z7832 u64 64) u128 128),Z2016,Z2016⟩,(R u57 (R u53 Z3123 53) 57),(R Z4785 u78 78)⟩⟩,⟨⟨⟨Z250,Z5261,Z250,Z250⟩,⟨Z1326,Z6935,Z1326,Z1326⟩,Z2388,Z3644⟩,⟨⟨Z523,Z5538,Z523,Z523⟩,⟨Z1553,Z7186,Z1553,Z1553⟩,Z2700,(R Z3987 u78 78)⟩,⟨⟨(R u15 Z722 15),(R Z5760 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1837 4),(R (R Z7478 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2922 57),(R (R Z4558 u106 106) u109 109)⟩,⟨⟨(R u117 Z1069 117),(R (R Z6568 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2055,(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z4822 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,Z6769,Z1160,Z1160⟩,(R u57 Z2095 57),Z3413⟩,⟨⟨(R u4 Z340 4),Z5311,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z7021 u64 64) u128 128),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u47 (R u15 Z2417 15) 47),Z3741⟩,⟨⟨(R u68 Z589 68),Z5582,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1617 32),Z7298,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2750 117),Z4212⟩,⟨⟨(R Z859 u113 113),Z5813,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1919 u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2976 121),(R Z4641 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4882 u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1191 32),(R (R Z6862 u64 64) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R Z2236 u111 111) u123 123),Z3495⟩,⟨⟨(R u68 Z378 68),Z5372,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1469,Z7071,Z1469,Z1469⟩,(R (R Z2504 u111 111) u128 128),Z3833⟩,⟨⟨Z655,Z5692,Z655,Z655⟩,⟨(R Z1706 u113 113),(R (R Z7361 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2822 53),(R Z4282 u109 109)⟩,⟨⟨(R u4 Z976 4),(R Z5837 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1973 u118 118),(R (R Z7775 u64 64) u128 128),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3078 u64 64),(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5223,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),Z6909,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2275,Z3595⟩,⟨⟨Z453,Z5411,Z453,Z453⟩,⟨Z1506,(R Z7141 u46 46),Z1506,Z1506⟩,Z2649,Z3877⟩,⟨⟨(R u15 Z710 15),(R Z5730 u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1814,Z7447,Z1814,Z1814⟩,(R Z2883 u64 64),Z4418⟩,⟨⟨(R u68 Z1016 68),Z6236,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2027 u111 111),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3158,(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u86 Z270 86),Z5267,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1335,(R Z6942 u46 46),Z1335,Z1335⟩,(R (R Z2398 u78 78) u109 109),Z3677⟩,⟨⟨Z546,(R Z5548 u106 106),Z546,Z546⟩,⟨(R u32 (R u15 Z1561 15) 32),Z7196,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u114 Z2707 114),(R (R Z4017 u78 78) u109 109)⟩,⟨⟨Z758,(R (R Z5765 u106 106) u109 109),Z758,Z758⟩,⟨(R u68 Z1853 68),(R (R Z7521 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2931 121),(R Z4574 u106 106)⟩,⟨⟨(R u86 Z1113 86),(R (R Z6709 u64 64) u128 128),(R u86 Z1113 86),(R u86 Z1113 86)⟩,Z2060,Z3331,(R Z4838 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20263 ok20263)
