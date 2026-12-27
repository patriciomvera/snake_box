import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112160789856263) (lf 90117) (lf 90117)) (node (lf 10805829777) (lf 125351037141036) (lf 10805829777) (lf 10805829777)) (node (lf 8707800064226900869260) (lf 1022413882503069718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 1153025968949411872) (lf 958547) (lf 958547))) (node (node (lf 1138699) (lf 918836587625283642) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1144052852273938478) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311441748119) (lf 1022421580829409328) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513899808129212) (lf 120958627938360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013723795) (lf 1144037459110920197) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 8486511182484352008250) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 140752723837016) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 14698373275) (lf 1026932875830526028) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 8412724223781565628506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008066820260036) (lf 1153009475469443092) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211609))) (node (node (node (lf 1335431) (lf 102263641554988) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1035951066443415596) (lf 1351717) (lf 1351717)) (node (lf 122059750949006) (lf 1022431474957811738) (lf 122059750949006) (lf 122059750949006)) (node (lf 1859795) (lf 882808892064038948) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 112159112200268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 981883680853753908) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 1022431476971077688) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067261) (lf 120960239239248) (lf 17249067261) (lf 17249067261))) (node (node (lf 1252013892092182534) (lf 1144052852273938439) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 8412679180088710447180) (lf 103916399648923) (lf 103916399648923)) (node (lf 9371954918371161194654) (lf 990879888347234316) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309863)) (node (node (lf 14832328845) (lf 1144031963700510806) (lf 14832328845) (lf 14832328845)) (node (lf 4899528773) (lf 9372081021903331885156) (lf 4899528773) (lf 4899528773)) (node (lf 1621353596925313064) (lf 8191093041535610290198) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3424613))) (node (node (node (lf 1351813) (lf 139647037456428) (lf 1351813) (lf 1351813)) (node (lf 10847144907794660253702) (lf 1026922976333217838) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15101206729) (lf 1130517866417356832) (lf 15101206729) (lf 15101206729)) (node (lf 8523800679) (lf 999920074696146982) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 119855827861588) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 8412724202890844700724) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002650) (lf 15235252328) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 1153035866567475262) (lf 3547567) (lf 3547567))) (node (node (lf 5972893719) (lf 112160789856302) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 981902372551442516) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490641) (lf 140752253452300) (lf 141302345490641) (lf 141302345490641)) (lf 3391803)) (node (node (lf 990895282853150860) (lf 5637521452) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 972891882211819716) (lf 1130517865075179532) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859787) (lf 990910675344359446) (lf 1859787) (lf 1859787)) (lf 3473779))) (node (node (node (lf 1106053) (lf 1008905279020367877) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 1008923970718318638) (lf 11342766245) (lf 11342766245)) (node (lf 12544308436063486623764) (lf 1022425978070679588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 990910677089189936) (lf 2072827) (lf 2072827))) (node (node (lf 11879456909) (lf 1135024762902249558) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1026922976333430842) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890977997) (lf 124807858159686) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260687) (lf 972891875701358672) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161576596) (lf 1035926880945750068) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 1135033558256894036) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397715736690848) (lf 1153029266276384782) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342663)) (node (node (lf 122608365592731) (lf 1008908577555300396) (lf 122608365592731) (lf 122608365592731)) (node (lf 1679437) (lf 1022405086275698708) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 6125057710773940551712) (lf 16980484325) (lf 16980484325)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 119857371734106) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 981902372551442476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027415751) (lf 1022431474689376278) (lf 14027415751) (lf 14027415751)) (node (lf 974899) (lf 1153035864554209312) (lf 974899) (lf 974899))) (node (node (lf 5033271307) (lf 981886982408585274) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994343) (lf 8486340042399976734772) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976631495) (lf 1022435874480783408) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438225983) (lf 972881985733853246) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 1035953267681312868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 9298185936127558189114) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 17181728988) (lf 17114603743) (lf 17114603743)) (lf 3211553)) (node (node (lf 120407194820747) (lf 117658348077140) (lf 120407194820747) (lf 120407194820747)) (node (lf 56630687883331) (lf 8486529214475047567450) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 990893083023835156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067))) (node (node (node (lf 1597579) (lf 117656804573228) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 1135032458745249836) (lf 55528894341157) (lf 55528894341157)) (node (lf 1513254010118275088) (lf 124804905369626) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389566565) (lf 990896382632509476) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887797105876965343236) (lf 1008918475777507404) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 1144013269855010868) (lf 3959840787) (lf 3959840787)) (node (lf 12691760790363645214744) (lf 1022439173552586808) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105597) (lf 120960776110168) (lf 2105597) (lf 2105597))) (node (node (lf 118207768879251) (lf 102265185058860) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029082) (lf 8265123241897275113548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332689952801) (lf 990888684440387596) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 14832378005) (lf 1135026963469008986) (lf 14832378005) (lf 14832378005)) (node (lf 5436416069) (lf 1022401787203895308) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 990893083158052886) (lf 909411) (lf 909411)) (lf 3457383))) (node (node (node (lf 188423) (lf 112159112134702) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 112155823800366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107603027) (lf 138003474546720) (lf 6107603027) (lf 6107603027)) (node (lf 17248985273) (lf 972880885416919088) (lf 17248985273) (lf 17248985273))) (node (node (lf 5435957263) (lf 138546787287045) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741415444) (lf 9372080995515052818484) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122610379350227) (lf 1022431477373730878) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 140752253861950) (lf 3227913) (lf 3227913))) (node (node (lf 3825475609) (lf 123155906297902) (lf 3825475609) (lf 3825475609)) (node (lf 17114325151) (lf 1144031961552699476) (lf 17114325151) (lf 17114325151)) (node (lf 123709890961569) (lf 1153003977508569102) (lf 123709890961569) (lf 123709890961569)) (lf 3522875)) (node (node (lf 122606352326811) (lf 125351036829740) (lf 122606352326811) (lf 122606352326811)) (node (lf 5167996939) (lf 1130525561656688652) (lf 5167996939) (lf 5167996939)) (node (lf 1663147) (lf 999881587628425238) (lf 1663147) (lf 1663147)) (lf 3449251))) (node (node (node (lf 1646727) (lf 1026919677798285319) (lf 1646727) (lf 1646727)) (node (lf 12416524453) (lf 1144031961552699438) (lf 12416524453) (lf 12416524453)) (node (lf 52232775721043) (lf 124805576458276) (lf 52232775721043) (lf 52232775721043)) (node (lf 2072701) (lf 1153043562209460272) (lf 2072701) (lf 2072701))) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 8043744288718243676218) (lf 12416606359) (lf 12416606359)) (node (lf 16980353243) (lf 124809335406672) (lf 16980353243) (lf 16980353243)) (node (lf 3195157) (lf 1153043564356943952) (lf 3195157) (lf 3195157))) (node (node (lf 1270046982567772170) (lf 102265185271866) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8338874188302428700867) (lf 8412697199984778100822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1153040261392826382) (lf 811043) (lf 811043)) (lf 3211601)) (node (node (lf 122608365592719) (lf 1144016568389681196) (lf 122608365592719) (lf 122608365592719)) (node (lf 12249124497688531386436) (lf 1022413882368851988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 990888685782564896) (lf 7449927727) (lf 7449927727)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 126454441484390) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 1135024762163740716) (lf 3422871587) (lf 3422871587)) (node (lf 14027382927) (lf 138003474464790) (lf 14027382927) (lf 14027382927)) (node (lf 111830139851395718072385586) (lf 120957017325600) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403029131) (lf 1035930177802911802) (lf 10403029131) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 7896125296833490157620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 999917878962176198) (lf 140749300326448) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14093884496544365527102) (lf 140750240579646) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182836929063844724740) (lf 1144039658134208519) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 9372080998813587701818) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245099679) (lf 1152999579327774732) (lf 122610245099679) (lf 122610245099679)) (lf 3359011)) (node (node (lf 8043618172539877081226) (lf 126454441230420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14430052551) (lf 9372081016405773746266) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563847118798886) (lf 140750106034196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 125351036813319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810740302977712260) (lf 1008905279020367918) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1712333) (lf 1022418281220735008) (lf 1712333) (lf 1712333)) (node (lf 7852564533) (lf 999920074561929252) (lf 7852564533) (lf 7852564533))) (node (node (lf 918813498284261508) (lf 1135019264605519879) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 8486466143189543338036) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 124807321976894) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 14765490280) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 119857371365420) (lf 10671546515) (lf 10671546515)) (node (lf 12685107381) (lf 9371927886321861476428) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 936852085981970444) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457327)) (node (node (lf 12684796045) (lf 1135030262003892320) (lf 12684796045) (lf 12684796045)) (node (lf 7047094345) (lf 1022408384273760268) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 120958896750614) (lf 811083) (lf 811083)) (lf 3359083))) (node (node (node (lf 1237127) (lf 138547391594542) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 1135019264605519918) (lf 3825541159) (lf 3825541159)) (node (lf 14430134419) (lf 137999447556128) (lf 14430134419) (lf 14430134419)) (node (lf 17181868216) (lf 990896383437815856) (lf 17181868216) (lf 17181868216))) (node (node (lf 3288604689) (lf 139647037456468) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 8265060181606887161914) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439131) (lf 1022435875822960708) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 936856481612562500) (lf 3178765) (lf 3178765))) (node (node (lf 10805780631) (lf 139648580960302) (lf 10805780631) (lf 10805780631)) (node (lf 4228259873) (lf 1135026961187029076) (lf 4228259873) (lf 4228259873)) (node (lf 141302345441489) (lf 1153012773601722382) (lf 141302345441489) (lf 141302345441489)) (lf 3522881)) (node (node (lf 105014166282383) (lf 963869282075574316) (lf 105014166282383) (lf 105014166282383)) (node (lf 13758980291) (lf 1022413881966198798) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 972880883940524058) (lf 7315693645) (lf 7315693645)) (lf 3391869))) (node (node (node (lf 1646725) (lf 1135006071204577332) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 1144034160575987758) (lf 3959791659) (lf 3959791659)) (node (lf 65426915254343) (lf 1022425978204897318) (lf 65426915254343) (lf 65426915254343)) (node (lf 208915598884972) (lf 999902483718062136) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3422724115) (lf 1144034161180262490) (lf 3422724115) (lf 3422724115)) (node (lf 12819161239) (lf 9298122885732774887482) (lf 12819161239) (lf 12819161239)) (node (lf 16980353229) (lf 124808529248336) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 122060555485278) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 1026922980225876026) (lf 10671579283) (lf 10671579283)) (node (lf 55531042086981) (lf 8412724221582542372950) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 140747018665998) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 8191210140627843104910) (lf 1008918473160097836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 121509793849485) (lf 1130517865612050452) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906513073) (lf 855787294031331360) (lf 15906513073) (lf 15906513073)) (lf 10604306476)))) (node (node (node (node (lf 1335429) (lf 139648581034110) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1035947767908483116) (lf 12013838499) (lf 12013838499)) (node (lf 14966907023) (lf 1130491477735243802) (lf 14966907023) (lf 14966907023)) (node (lf 2007219) (lf 1153018272636338212) (lf 2007219) (lf 2007219))) (node (node (lf 11476787339) (lf 1135009369000722439) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8486421107193269551156) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 124807187726392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754603163838) (lf 140750643232836) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 12147925139) (lf 1144040758115811430) (lf 12147925139) (lf 12147925139)) (node (lf 11585104749883086422042) (lf 1026932871938080844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587351) (lf 8191029985643268849676) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 14832378011) (lf 1008923974879150166) (lf 14832378011) (lf 14832378011)) (node (lf 127008023044291) (lf 9298194964217533874272) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008761233574) (lf 990906277163565076) (lf 127008761233574) (lf 127008761233574)) (lf 3408225))) (node (node (node (lf 303109) (lf 138546786959367) (lf 303109) (lf 303109)) (node (lf 1026919682362613892) (lf 102260219002926) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1712273) (lf 1022421579755667488) (lf 1712273) (lf 1712273)) (node (lf 2007221) (lf 1153022670817132582) (lf 2007221) (lf 2007221))) (node (node (lf 1215997189231337478) (lf 1144026463994478599) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12550824099) (lf 8412697181293080428596) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 124809066807384) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260675) (lf 17181409384) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 138549069316140) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9371972922318135263308) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 103363489103884) (lf 123710025212065) (lf 123710025212065)) (lf 3178809)) (node (node (lf 846764701211852940) (lf 1144039660281905252) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14564270279) (lf 1022421578413490188) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 990900779739562006) (lf 1941731) (lf 1941731)) (lf 3285391))) (node (node (node (lf 204817) (lf 837768495663366196) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 123151745450030) (lf 7046766629) (lf 7046766629)) (node (lf 48933972369429) (lf 1022413883442593828) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024123) (lf 1153029268558086192) (lf 1024123) (lf 1024123))) (node (node (lf 10805715087) (lf 1026938371710943318) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 9371864826031473524794) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675162) (lf 124807723941956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 990910678565584966) (lf 3326221) (lf 3326221))) (node (node (lf 14563877013) (lf 963869286907691060) (lf 14563877013) (lf 14563877013)) (node (lf 175925618933792) (lf 1135030259721961556) (lf 175925618933792) (lf 175925618933792)) (node (lf 9445746397716005191888) (lf 936852086116188174) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342661)) (node (node (lf 105014032031895) (lf 918836583665713196) (lf 105014032031895) (lf 105014032031895)) (node (lf 1794251) (lf 1022435872199081998) (lf 1794251) (lf 1794251)) (node (lf 7315497005) (lf 1153029267081691162) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 1384601) (lf 1144013270459334708) (lf 1384601) (lf 1384601)) (node (lf 102266058326154) (lf 1035953265466703918) (lf 102266058326154) (lf 102266058326154)) (node (lf 103367511432038939215151126) (lf 124805710676006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104127525053) (lf 990899682509619256) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 8486484160886587736122) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701915) (lf 138003475005528) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 12550627475) (lf 112160789921868) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 9298185951520720978006) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 846764700808249364) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215)) (node (node (lf 6509830169) (lf 1144026463994478636) (lf 6509830169) (lf 6509830169)) (node (lf 121509793800333) (lf 124804502716436) (lf 121509793800333) (lf 121509793800333)) (node (lf 15839396016) (lf 120958896832544) (lf 15839396016) (lf 15839396016)) (lf 98966650806324))))) (node (node (node (node (node (lf 90119) (lf 112160790339660) (lf 90119) (lf 90119)) (node (lf 15100813471) (lf 126450682986540) (lf 15100813471) (lf 15100813471)) (node (lf 8707854109071898132620) (lf 124807187447830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 990899680899006496) (lf 958515) (lf 958515))) (node (node (lf 1006739467) (lf 102263507550266) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 7527109350565335220276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122610110881991) (lf 1022424879364341808) (lf 122610110881991) (lf 122610110881991)) (node (lf 9335178535360133824700) (lf 140752253812792) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161207443) (lf 1144037459110920199) (lf 14161207443) (lf 14161207443)) (node (lf 1515701) (lf 9298167921729048674362) (lf 1515701) (lf 1515701)) (node (lf 15101321431) (lf 124809469722718) (lf 15101321431) (lf 15101321431)) (lf 3277083)) (node (node (lf 102815008776339) (lf 1035940075085283404) (lf 102815008776339) (lf 102815008776339)) (node (lf 1026932878448541828) (lf 8486511200076538052698) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099008066820260004) (lf 7231862348601457147924) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227993))) (node (node (node (lf 1597575) (lf 112159112134700) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1135030259721961516) (lf 29140078338083) (lf 29140078338083)) (node (lf 122059348295822) (lf 1130517866014703642) (lf 122059348295822) (lf 122059348295822)) (node (lf 1859763) (lf 972880884611612708) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 963882479369502796) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1008905279020630068) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332425) (lf 1130517868027969592) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105599) (lf 999913479102775376) (lf 2105599) (lf 2105599))) (node (node (lf 10256777027746147745798) (lf 1144052852877934716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 8486466156383682871372) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 846766899294666764) (lf 1843297) (lf 1843297)) (lf 3375405)) (node (node (lf 14832607387) (lf 1008926173902405722) (lf 14832607387) (lf 14832607387)) (node (lf 5436416071) (lf 1022395190134030348) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 8191102048734865047574) (lf 909421) (lf 909421)) (lf 3457381))) (node (node (node (lf 1613957) (lf 98964972404782) (lf 1613957) (lf 1613957)) (node (lf 11342766243) (lf 1035930175722176558) (lf 11342766243) (lf 11342766243)) (node (lf 15101206673) (lf 1022435873407041568) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 140752253665318) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140973581) (lf 123154362794068) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 9298167918430513791028) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844702937114) (lf 17181728956) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 990910678028714046) (lf 3383707) (lf 3383707))) (node (node (lf 2214797333) (lf 10603888686) (lf 2214797333) (lf 2214797333)) (node (lf 12819325087) (lf 1008923970718318676) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 1153002877996924942) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 88521357615255) (lf 117653515911212) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663051) (lf 1022435872064864268) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1153040261929697302) (lf 1859755) (lf 1859755)) (lf 3506547))) (node (node (node (lf 1187975) (lf 1008905279020367879) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 1026938369496236078) (lf 11879653543) (lf 11879653543)) (node (lf 12544308434414017740820) (lf 1022431475628900388) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 1153040263674527792) (lf 2089211) (lf 2089211))) (node (node (lf 14026940557) (lf 1144031962157006934) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1035930175722389562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305051) (lf 140752723689542) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 1153040265822011472) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1135006072748081204) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1144040757645852756) (lf 14161584323) (lf 14161584323)) (node (lf 9445746396616225063072) (lf 1153030365788028942) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375437)) (node (node (lf 105014031999119) (lf 1026922976333217836) (lf 105014031999119) (lf 105014031999119)) (node (lf 42336231399437) (lf 1130491477332590612) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7969732118148251156512) (lf 15906676941) (lf 15906676941)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 123155906617440) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 1008923970718318636) (lf 1335331) (lf 1335331)) (node (lf 14966989003) (lf 1130517865746268182) (lf 14966989003) (lf 14966989003)) (node (lf 811091) (lf 990910676015448096) (lf 811091) (lf 811091))) (node (node (lf 1812062219) (lf 1008908577555300357) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 9297996781644673400884) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 124809335144496) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884496544902529118) (lf 120959031279678) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 1135032459349426276) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9371972912422530613306) (lf 12416622745) (lf 12416622745)) (node (lf 15101321375) (lf 138003608305758) (lf 15101321375) (lf 15101321375)) (lf 3244321)) (node (node (lf 120409073901723) (lf 119857371365460) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027664485213765386246) (lf 9298185953719744233562) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 855787293226024980) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 1335443) (lf 119855693643820) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1144039658134208556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1513262256791027728) (lf 1022407286104293408) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8389566549) (lf 990899681167441956) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887797121270329483268) (lf 1026932874152804428) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482931) (lf 8043744285419708792884) (lf 1482931) (lf 1482931)) (node (lf 12691792317210438467608) (lf 1130525564609478712) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249050849) (lf 999917877149286488) (lf 17249050849) (lf 17249050849))) (node (node (lf 10671562903) (lf 112160789856300) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150619963546) (lf 8412697194487219961932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 1153018271025725452) (lf 53332287299617) (lf 53332287299617)) (lf 3522861)) (node (node (lf 12684894349) (lf 1144034162723766362) (lf 12684894349) (lf 12684894349)) (node (lf 5973286981) (lf 1022405085738827788) (lf 5973286981) (lf 5973286981)) (node (lf 1007727) (lf 855787293360242710) (lf 1007727) (lf 1007727)) (lf 3228009))) (node (node (node (lf 319495) (lf 8926167086) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 963882476215304238) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 1022439171941974048) (lf 6107619411) (lf 6107619411)) (node (lf 16443449529) (lf 120958896963632) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214731789) (lf 138546787287047) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 918836584202731578) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610379350219) (lf 138003474792510) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 1153043563148984382) (lf 3260681) (lf 3260681))) (node (node (lf 5972959257) (lf 125354929586222) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044446) (lf 1008926169741606996) (lf 139650796044446) (lf 139650796044446)) (node (lf 141302345474257) (lf 1153006176531857422) (lf 141302345474257) (lf 141302345474257)) (lf 3350935)) (node (node (lf 88521357582479) (lf 138546786975788) (lf 88521357582479) (lf 88521357582479)) (node (lf 6107521091) (lf 124803965845516) (lf 6107521091) (lf 6107521091)) (node (lf 1126029664382959786) (lf 1153018271965249562) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3187075))) (node (node (node (lf 1187973) (lf 1035926879268028468) (lf 1187973) (lf 1187973)) (node (lf 12416589993) (lf 1008926169741606958) (lf 12416589993) (lf 12416589993)) (node (lf 52232775721031) (lf 1022413883576811558) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756268) (lf 140749300367408) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1204243) (lf 1135026961925505114) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 8265105217603160948794) (lf 12819308711) (lf 12819308711)) (node (lf 139103322218701) (lf 138003474939984) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227925) (lf 999920078051590232) (lf 3227925) (lf 3227925))) (node (node (lf 1270064574753816586) (lf 963872585442574394) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1613893) (lf 8486484176279750525014) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 999920073085534222) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 7010483411371519295630) (lf 112155823800364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12249124497688531386380) (lf 124807187431444) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 1153018272367902752) (lf 8523735087) (lf 8523735087)) (lf 98965106622469)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126454441500774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87650737709102135901454371) (lf 1144031961552699436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14966988943) (lf 1022439171270885398) (lf 14966988943) (lf 14966988943)) (node (lf 2056437) (lf 140752253616160) (lf 2056437) (lf 2056437))) (node (node (lf 11476770955) (lf 1035930177937129530) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 8043699249423435006004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999917878962176150) (lf 140752723509296) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 115457101795695841518534718) (lf 120959433932868) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10182981044251920580612) (lf 1144039658738401380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909034) (lf 963882476215369804) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587355) (lf 5903624713299868942348) (lf 17114587355) (lf 17114587355)) (lf 3424547)) (node (node (lf 10805797013) (lf 138549069316180) (lf 10805797013) (lf 10805797013)) (node (lf 15503794375) (lf 8486529217773582450784) (lf 15503794375) (lf 15503794375)) (node (lf 15503999174) (lf 990896381558767636) (lf 15503999174) (lf 15503999174)) (lf 3539291))) (node (node (node (lf 1089541) (lf 125353386082348) (lf 1089541) (lf 1089541)) (node (lf 1026913085091496068) (lf 1135006070465789998) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027432081) (lf 1130504672277626912) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 120957285761060) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 1135019265344110668) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 9298122882434240004148) (lf 1532083) (lf 1532083)) (node (lf 14564384921) (lf 124807724630084) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 17181671612) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532435) (lf 123155906297900) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091067) (lf 8486511192379956658252) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212121) (lf 972880883000999948) (lf 123710025212121) (lf 123710025212121)) (lf 3375413)) (node (node (lf 14832279693) (lf 1144037461258649696) (lf 14832279693) (lf 14832279693)) (node (lf 7047159881) (lf 1022413881831981068) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 140750106050582) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 1368199) (lf 138547525812270) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 1144026463994478638) (lf 7046766631) (lf 7046766631)) (node (lf 14698569923) (lf 140752723378208) (lf 14698569923) (lf 14698569923)) (node (lf 140753864687800) (lf 1153025970023153712) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 5436088337) (lf 981902375571374166) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 8412634134196832010298) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733373595) (lf 124809335308356) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 972885278631592004) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 837768497341087796) (lf 12416393367) (lf 12416393367)) (node (lf 3825606689) (lf 1144034160575987796) (lf 3825606689) (lf 3825606689)) (node (lf 123709622460577) (lf 1153018271159943182) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 122606352326799) (lf 1008905279020367916) (lf 122606352326799) (lf 122606352326799)) (node (lf 14698520779) (lf 124807187382286) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 120958896783386) (lf 7315693613) (lf 7315693613)) (lf 3416479))) (node (node (node (lf 1253521) (lf 1144013269854748677) (lf 1253521) (lf 1253521)) (node (lf 3959808043) (lf 1035951066443415598) (lf 3959808043) (lf 3959808043)) (node (lf 48934106488855) (lf 1022431475763118118) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 140750106329144) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1812127763) (lf 1026943867054456839) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128038) (lf 9371909862027747311674) (lf 104465954128038) (lf 104465954128038)) (node (lf 1135030266232520908) (lf 140752723771472) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211543) (lf 140752388325470) (lf 3211543) (lf 3211543))) (node (node (lf 10671579275) (lf 1035930179480633402) (lf 10671579275) (lf 10671579275)) (node (lf 97926090784102505085681668) (lf 9298167937122211463254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 8191210140627843072142) (lf 1026932871938015276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 121510062301381) (lf 1022435872601735188) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248690353) (lf 882808891795603488) (lf 17248690353) (lf 17248690353)) (lf 10604290094)))) (node (node (node (node (lf 1597573) (lf 8925855788) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1135026961187029036) (lf 11476983971) (lf 11476983971)) (node (lf 122059750981830) (lf 1022407285701640218) (lf 122059750981830) (lf 122059750981830)) (node (lf 2056419) (lf 846777896021721124) (lf 2056419) (lf 2056419))) (node (node (lf 13624270987) (lf 1135009369739460666) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 9298077846437966217268) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 1022421581366280248) (lf 1777753) (lf 1777753)) (node (lf 1153061709118423230) (lf 120959568150598) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12147957909) (lf 1144040757645852679) (lf 12147957909) (lf 12147957909)) (node (lf 105016045559979) (lf 1035940071327039564) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038111) (lf 6493974566855176880140) (lf 14967038111) (lf 14967038111)) (lf 3211559)) (node (node (lf 10403094669) (lf 1026938373388664918) (lf 10403094669) (lf 10403094669)) (node (lf 15503909063) (lf 9371981940512506298464) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498665) (lf 990910675210141716) (lf 57731273498665) (lf 57731273498665)) (lf 3490145))) (node (node (node (lf 565253) (lf 139646432804869) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 963872580610506798) (lf 1368103) (lf 1368103)) (node (lf 14027432137) (lf 1022424878290599968) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 140750106181670) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671497359) (lf 1144026464598868044) (lf 10671497359) (lf 10671497359)) (node (lf 12550824083) (lf 8486484157588052852788) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 138003206340696) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 990899682912272446) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 139648580960300) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 9298194953222417596492) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179345) (lf 140750105968652) (lf 123710025179345) (lf 123710025179345)) (lf 3277113)) (node (node (lf 990879889287708812) (lf 1135033560538775654) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14027399365) (lf 1022424876948422668) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 8191246163922941165590) (lf 2056429) (lf 2056429)) (lf 3482023))) (node (node (node (lf 598033) (lf 98964972666932) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 138546787287086) (lf 3825606697) (lf 3825606697)) (node (lf 48933972254741) (lf 1022418281489170468) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 1153030368069730352) (lf 1040507) (lf 1040507))) (node (node (lf 11879456911) (lf 1026938371845161046) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 963872580610719802) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029609626) (lf 140752723673156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 999920076843630662) (lf 3162383) (lf 3162383))) (node (node (lf 12416458905) (lf 981883685417205812) (lf 12416458905) (lf 12416458905)) (node (lf 1597507) (lf 1144037459110920276) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 120958896685070) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162439)) (node (node (lf 122606218076311) (lf 102260219002924) (lf 122606218076311) (lf 122606218076311)) (node (lf 1663115) (lf 124809334865934) (lf 1663115) (lf 1663115)) (node (lf 1941733) (lf 990910675612794906) (lf 1941733) (lf 1941733)) (lf 3539325))) (node (node (node (lf 1646745) (lf 918836583665713157) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 1135032458745249838) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038389123694614) (lf 140752723427366) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131228) (lf 990906279579484216) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 1135030259721961477) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 9298140900131284402234) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825498701911) (lf 1022439175700070488) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 14698111123) (lf 963882481047224396) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 9371972927815693402198) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 7674566191972782178324) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 6509830161) (lf 117653516222508) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629901) (lf 1022405086409916438) (lf 130306960629901) (lf 130306960629901)) (node (lf 140753327751344) (lf 999902482107449376) (lf 140753327751344) (lf 140753327751344)) (lf 102265185673274))))) (node (node (node (node (node (lf 155655) (lf 10604306516) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 138546787287084) (lf 123705863954585) (lf 123705863954585)) (node (lf 8707854107422429315212) (lf 1022424877619511318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1153029267484344352) (lf 974947) (lf 974947))) (node (node (lf 1812045835) (lf 102263641767994) (lf 1812045835) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 8043618184630142189620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122610110881943) (lf 1022425978875985968) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089087) (lf 882809993186279486) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 1144037459715145824) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 9371954898024021098554) (lf 1515689) (lf 1515689)) (node (lf 140202833862871) (lf 138003609256030) (lf 140202833862871) (lf 140202833862871)) (lf 3293467)) (node (node (lf 120407194820755) (lf 1135019266887614540) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026932878649892996) (lf 9298167939321234718810) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1062975421309026468) (lf 990882087907393556) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277145))) (node (node (node (lf 1204363) (lf 8926167084) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 1144037459110920236) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 999902482375884836) (lf 1728691) (lf 1728691))) (node (node (lf 42334217707533) (lf 963882479503720524) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187603) (lf 1026919677798547508) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332377) (lf 124809335210040) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067233) (lf 114361826607184) (lf 17249067233) (lf 17249067233))) (node (node (lf 1252047977019793414) (lf 10603577388) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 105015911211163) (lf 9298122895628379537484) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 7231862344203410636812) (lf 53332690018385) (lf 53332690018385)) (lf 3391789)) (node (node (lf 10805747853) (lf 1026940572411920474) (lf 10805747853) (lf 10805747853)) (node (lf 5973286983) (lf 1022398488668962828) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 8191147084731138834454) (lf 893003) (lf 893003)) (lf 3506533))) (node (node (node (lf 1105927) (lf 102263507337262) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1135009369000722478) (lf 15503532199) (lf 15503532199)) (node (lf 1728595) (lf 1130522264463933472) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1153022671488221232) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731791) (lf 125353251864660) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 9371954894725486215220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388194831515674) (lf 17181925564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 1153040264614051902) (lf 3178761) (lf 3178761))) (node (node (lf 3825410069) (lf 117658348077102) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 1026938369496236116) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961617) (lf 846759202847375374) (lf 123709890961617) (lf 123709890961617)) (lf 3473723)) (node (node (lf 88521357615247) (lf 119852807602220) (lf 88521357615247) (lf 88521357615247)) (node (lf 5167996995) (lf 124809334849548) (lf 5167996995) (lf 5167996995)) (node (lf 2056395) (lf 999920073622405142) (lf 2056395) (lf 2056395)) (lf 3539315))) (node (node (node (lf 1253511) (lf 1008905281637974068) (lf 1253511) (lf 1253511)) (node (lf 12416524455) (lf 1035945568885194798) (lf 12416524455) (lf 12416524455)) (node (lf 12544308436063486509076) (lf 1022435873675477028) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056411) (lf 999920075367235632) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 1008926172358901850) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 1135009369000935482) (lf 12819308723) (lf 12819308723)) (node (lf 139103053766861) (lf 1022435876628267088) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326223) (lf 999920077514719312) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 1144013272002838580) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1144052852273938516) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1153035863346249742) (lf 827491) (lf 827491)) (lf 3457357)) (node (node (lf 122606218043535) (lf 1035930175722176556) (lf 122606218043535) (lf 122606218043535)) (node (lf 59928820162629) (lf 1022407285298987028) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484301) (lf 990882088712699936) (lf 16980484301) (lf 16980484301)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 125354929856612) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 1026938369496236076) (lf 2617548835) (lf 2617548835)) (node (lf 14027415695) (lf 1022435872735952918) (lf 14027415695) (lf 14027415695)) (node (lf 811059) (lf 1153040262600785952) (lf 811059) (lf 811059))) (node (node (lf 5033385995) (lf 1008908580172857402) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994319) (lf 9371783757939645825076) (lf 34637904994319) (lf 34637904994319)) (node (lf 118211661586583) (lf 1022439173015715888) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529086) (lf 999903583498125374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801122323) (lf 1144039658134208517) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 9298194943326812946490) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 140754334498910) (lf 140202833862815) (lf 140202833862815)) (lf 3277089)) (node (node (lf 120409073868947) (lf 123155906297940) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736542807803314182) (lf 9371972930014716657754) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65427989127207) (lf 972880883537870868) (lf 65427989127207) (lf 65427989127207)) (lf 3440987))) (node (node (node (lf 1597587) (lf 119855827861548) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1144052852273938476) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027432137) (lf 1022408385615937568) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 1153029267752779812) (lf 8389566517) (lf 8389566517))) (node (node (lf 13758472331) (lf 1026932871938015239) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 8265105214304626065460) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210304249880) (lf 124806918635576) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249050849) (lf 140751985410136) (lf 17249050849) (lf 17249050849))) (node (node (lf 118208171548823) (lf 10603888684) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224218816401005428890) (lf 8486484170782192386124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315920) (lf 990893082486964236) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359023)) (node (node (lf 14832377997) (lf 1026943870946803808) (lf 14832377997) (lf 14832377997)) (node (lf 7047028805) (lf 1130491476795719692) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 936852086653059094) (lf 909387) (lf 909387)) (lf 3309929))) (node (node (node (lf 581639) (lf 119855827861550) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 981896874993221678) (lf 2751782949) (lf 2751782949)) (node (lf 14698602707) (lf 1130525562998865952) (lf 14698602707) (lf 14698602707)) (node (lf 17248755897) (lf 999902483181191216) (lf 17248755897) (lf 17248755897))) (node (node (lf 3288473613) (lf 138547525812308) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 7896125300132025040954) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610379350171) (lf 1022425980218163268) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 1153030369411907652) (lf 3293449) (lf 3293449))) (node (node (lf 5973155865) (lf 126454441230382) (lf 5973155865) (lf 5973155865)) (node (lf 4228325425) (lf 1026940568519524436) (lf 4228325425) (lf 4228325425)) (node (lf 123709890896033) (lf 1153009475066789902) (lf 123709890896033) (lf 123709890896033)) (lf 3375425)) (node (node (lf 105014166282391) (lf 139646432821292) (lf 105014166282391) (lf 105014166282391)) (node (lf 6107521035) (lf 1022405085873045518) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 855787293628678170) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1253509) (lf 1035926879402246196) (lf 1253509) (lf 1253509)) (node (lf 1400875) (lf 1035947767908483118) (lf 1400875) (lf 1400875)) (node (lf 65427317923927) (lf 1022418281623388198) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436586065756268) (lf 855787295641944120) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 1144034160575987717) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 8412679170193105797178) (lf 12819308695) (lf 12819308695)) (node (lf 15101305037) (lf 1022439175163199568) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 140752254074968) (lf 3277077) (lf 3277077))) (node (node (lf 1270064576834265106) (lf 981886983952089146) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 55531042021443) (lf 9298140915524447191126) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 140752253468686) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 8191075032088930599054) (lf 963882476215304236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12249124496039062568972) (lf 1022424877485293588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248919761) (lf 990893083829141536) (lf 17248919761) (lf 17248919761)) (lf 139646903238663)))) (node (node (node (node (lf 1138821) (lf 138549069406332) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1008926169741606956) (lf 11208532131) (lf 11208532131)) (node (lf 14966939847) (lf 1130525562327777302) (lf 14966939847) (lf 14966939847)) (node (lf 2007267) (lf 1153043561135718432) (lf 2007267) (lf 2007267))) (node (node (lf 13624254603) (lf 1135009369000722437) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 8265060178308352278580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972895731106496662) (lf 140749300523056) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304358756543) (lf 999906882033008708) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 83418980840614172431630340) (lf 1135033558861054054) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 981896874993287244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070879) (lf 6051198665889813790732) (lf 14967070879) (lf 14967070879)) (lf 3178789)) (node (node (lf 10805797005) (lf 139648580960340) (lf 10805797005) (lf 10805797005)) (node (lf 14430036163) (lf 9298185957018279116896) (lf 14430036163) (lf 14430036163)) (node (lf 15503999142) (lf 990899680093700116) (lf 15503999142) (lf 15503999142)) (lf 3318163))) (node (node (node (lf 106501) (lf 126452763508780) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 1144013269854748718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712329) (lf 124807187529760) (lf 1712329) (lf 1712329)) (node (lf 2072821) (lf 140752253648932) (lf 2072821) (lf 2072821))) (node (node (lf 1215980696489771014) (lf 1144026463994478597) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1466531) (lf 9371909858729212428340) (lf 1466531) (lf 1466531)) (node (lf 15101272265) (lf 124808529936464) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 122058408001630) (lf 3195139) (lf 3195139))) (node (node (lf 14429708439) (lf 125354929586220) (lf 14429708439) (lf 14429708439)) (node (lf 16980091061) (lf 9298167931624653324364) (lf 16980091061) (lf 16980091061)) (node (lf 123710025212113) (lf 120958896668684) (lf 123710025212113) (lf 123710025212113)) (lf 3424565)) (node (node (lf 14832607381) (lf 1035953269224816740) (lf 14832607381) (lf 14832607381)) (node (lf 13490512069) (lf 1022418279878557708) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 990896381692985366) (lf 614443) (lf 614443)) (lf 3457387))) (node (node (node (lf 1630343) (lf 139646903238702) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 117653516222510) (lf 3288670245) (lf 3288670245)) (node (lf 14698569875) (lf 140754333990944) (lf 14698569875) (lf 14698569875)) (node (lf 16376332472) (lf 7969876242132420296752) (lf 16376332472) (lf 16376332472))) (node (node (lf 5436219409) (lf 1008923970718318597) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 8486421110491804434490) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066907) (lf 1022439174357893188) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 140752253911108) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 918833290633904180) (lf 14563877015) (lf 14563877015)) (node (lf 175926021652528) (lf 1026943867054456916) (lf 175926021652528) (lf 175926021652528)) (node (lf 141302345441441) (lf 1153022669206519822) (lf 141302345441441) (lf 141302345441441)) (lf 3227973)) (node (node (lf 122608365609119) (lf 1026919677798285356) (lf 122608365609119) (lf 122608365609119)) (node (lf 13758980235) (lf 1022424877082640398) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 140750106083354) (lf 8389501005) (lf 8389501005)) (lf 3441021))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 1135030259721961518) (lf 12550758563) (lf 12550758563)) (node (lf 52232641372183) (lf 1022435873809694758) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915598835820) (lf 990896383974686776) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3422773267) (lf 1026943869403299936) (lf 3422773267) (lf 3422773267)) (node (lf 104465954128022) (lf 8265123232001670463546) (lf 104465954128022) (lf 104465954128022)) (node (lf 1826911) (lf 140754334384208) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 17181671528) (lf 3227927) (lf 3227927))) (node (node (lf 12550660251) (lf 1135009371282964538) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 9371954913417183887446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 846759203250028564) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 8191210140077751713934) (lf 1035940071326973996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912724033677) (lf 124809334915092) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181802704) (lf 936852087324147744) (lf 17181802704) (lf 17181802704)) (lf 10604306478)))) (node (node (node (node (lf 1138823) (lf 98964972404780) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 1144034160575987756) (lf 12013887651) (lf 12013887651)) (node (lf 114362766901390) (lf 124807187480602) (lf 114362766901390) (lf 114362766901390)) (node (lf 2056403) (lf 990893084097576996) (lf 2056403) (lf 2056403))) (node (node (lf 11476885643) (lf 1144016568860000314) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 9371864822732938641460) (lf 11879645328) (lf 11879645328)) (node (lf 53332287348821) (lf 1022424879901212728) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204511576254) (lf 140750777450566) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 810731505810817156) (lf 1144040758250029158) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 1135019264605585484) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 846764700271378444) (lf 140202699579551) (lf 140202699579551)) (lf 3227943)) (node (node (lf 12684845205) (lf 1035945572643422294) (lf 12684845205) (lf 12684845205)) (node (lf 8486466154191170060422) (lf 9372081019704308629600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 140752253517844) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795))) (node (node (node (lf 1155205) (lf 139646903238700) (lf 1155205) (lf 1155205)) (node (lf 10846892702916925472774) (lf 981886979388424238) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15101206733) (lf 1022425977802244128) (lf 15101206733) (lf 15101206733)) (node (lf 16980549813) (lf 1153029267886997542) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671480971) (lf 117656670355540) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 9298140896832749518900) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 15235514556) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 990900782423916606) (lf 3482023) (lf 3482023))) (node (node (lf 2214797335) (lf 98966650126382) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 9371981929517390020684) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490649) (lf 990896381021896716) (lf 141302345490649) (lf 141302345490649)) (lf 3309881)) (node (node (lf 990895282853200020) (lf 1144052854421438588) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 990906277297782806) (lf 1941707) (lf 1941707)) (lf 3359091))) (node (node (node (lf 598057) (lf 963869285229969460) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 139646433132590) (lf 7046832169) (lf 7046832169)) (node (lf 64327403610133) (lf 124807187562532) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007707) (lf 990906279042613296) (lf 1007707) (lf 1007707))) (node (node (lf 14026940559) (lf 1035945571099918422) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 981886979388637242) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 1022435875957178438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 140752253927494) (lf 3211535) (lf 3211535))) (node (node (lf 14563942553) (lf 1008905283181477940) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 1135032458745249876) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005191840) (lf 140750105985038) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211591)) (node (node (lf 105014032031887) (lf 963872580610506796) (lf 105014032031887) (lf 105014032031887)) (node (lf 14698504387) (lf 124804100063246) (lf 14698504387) (lf 14698504387)) (node (lf 2072813) (lf 1153040262198132762) (lf 2072813) (lf 2072813)) (lf 3359103))) (node (node (node (lf 1646761) (lf 918836587491065914) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 1144039658134208558) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110882003) (lf 1022418282294476848) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445872513900345131196) (lf 990910677626060856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161191059) (lf 1135030259721961479) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 9371927876426256826426) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 1130525566756962392) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 12550627467) (lf 981896879556739148) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 9298194958719975735382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307497435301) (lf 7969714097152671875092) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 1297089471455625232) (lf 119852807913516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8707854109071898132676) (lf 1130491477466808342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17181573296) (lf 140750106132512) (lf 17181573296) (lf 17181573296)) (lf 102265185689658))))) (node (node (node (node (node (lf 548871) (lf 117658348478550) (lf 548871) (lf 548871)) (node (lf 15100813457) (lf 139646433132588) (lf 15100813457) (lf 15100813457)) (node (lf 8707854109071898083468) (lf 1022425977131155478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 990906277968871456) (lf 974931) (lf 974931))) (node (node (lf 2885787659) (lf 963872583899070522) (lf 2885787659) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 8264979113515059462196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311441649815) (lf 1022431476434206768) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975227999) (lf 936853188714823742) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161240211) (lf 1035953267547095140) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 8486529196882861523002) (lf 1515673) (lf 1515673)) (node (lf 123710025162911) (lf 15235514472) (lf 123710025162911) (lf 123710025162911)) (lf 3178785)) (node (node (lf 102815008776331) (lf 1144026466142371916) (lf 102815008776331) (lf 102815008776331)) (node (lf 1630279) (lf 9371954915616207143002) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 1153018271562596372) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342681))) (node (node (node (lf 1335435) (lf 117656670355500) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1035953265466703916) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396644407632368042000) (lf 1130525562596212762) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1126034062429536434) (lf 140750106165284) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 9887652990688889487364) (lf 981896878013235276) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 1135006070466052148) (lf 3959840803) (lf 3959840803)) (node (lf 103971162662587912732344344) (lf 138003474743352) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249067233) (lf 140751448539216) (lf 17249067233) (lf 17249067233))) (node (node (lf 1252047976952643590) (lf 98966650126380) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224227824150620029098) (lf 9371909871923351961676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018337) (lf 7674638245168773726220) (lf 53332690018337) (lf 53332690018337)) (lf 3440941)) (node (node (lf 12684894357) (lf 1035947771666677850) (lf 12684894357) (lf 12684894357)) (node (lf 7047028807) (lf 1022399588180606988) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1153018271696814102) (lf 892971) (lf 892971)) (lf 3539301))) (node (node (node (lf 122887) (lf 102263641554990) (lf 122887) (lf 122887)) (node (lf 15503515811) (lf 1144016568389681198) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 124809335013408) (lf 5839167571) (lf 5839167571)) (node (lf 17248985305) (lf 855787295105073200) (lf 17248985305) (lf 17248985305))) (node (node (lf 3288473615) (lf 125351037140999) (lf 3288473615) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 9371972909123995729972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825607806998102042) (lf 1022424880303865918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 999920076306759742) (lf 3211529) (lf 3211529))) (node (node (lf 5972893717) (lf 119857371365422) (lf 5972893717) (lf 5972893717)) (node (lf 140200551866527) (lf 1135024762163740756) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345474265) (lf 8191029986742780477454) (lf 141302345474265) (lf 141302345474265)) (lf 3506491)) (node (node (lf 105014166282395) (lf 123151745138732) (lf 105014166282395) (lf 105014166282395)) (node (lf 6107537483) (lf 1022439170599796748) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 140752253534230) (lf 2056363) (lf 2056363)) (lf 3252619))) (node (node (node (lf 1384583) (lf 1026919680013271092) (lf 1384583) (lf 1384583)) (node (lf 11879653541) (lf 1135024762163740718) (lf 11879653541) (lf 11879653541)) (node (lf 1761367) (lf 124809335046180) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 140752253747248) (lf 2056379) (lf 2056379))) (node (node (lf 14027071633) (lf 1026940570734198874) (lf 14027071633) (lf 14027071633)) (node (lf 12416606375) (lf 1144016568389894202) (lf 12416606375) (lf 12416606375)) (node (lf 14832853197) (lf 1130522267685158992) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 140752254009424) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707979) (lf 918836589168787514) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161633475) (lf 8265123247394833252438) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 990910674807488526) (lf 843875) (lf 843875)) (lf 3490125)) (node (node (lf 122608365592727) (lf 1135009369000722476) (lf 122608365592727) (lf 122608365592727)) (node (lf 44535388872717) (lf 1022408384810631188) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7674638256163890004000) (lf 8523735143) (lf 8523735143)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 125354929872996) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1035945568885194796) (lf 2886000675) (lf 2886000675)) (node (lf 14966988999) (lf 124809334931478) (lf 14966988999) (lf 14966988999)) (node (lf 679987) (lf 999920074293493792) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 1026922978548154426) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 918833285667848244) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976533143) (lf 124806381764656) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902398014) (lf 104466221957182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801155093) (lf 1144039658604183652) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 9371981919621785370682) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070935) (lf 17181728872) (lf 14967070935) (lf 14967070935)) (lf 3326241)) (node (node (lf 120409073868939) (lf 125354929586260) (lf 120409073868939) (lf 120409073868939)) (node (lf 98531217821732469624815622) (lf 9298194960918998990938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 120958896734228) (lf 57731273252903) (lf 57731273252903)) (lf 3473755))) (node (node (node (lf 1597603) (lf 123151745122309) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 98961684070446) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101206733) (lf 1022413883174158368) (lf 15101206733) (lf 15101206733)) (node (lf 7852564565) (lf 990906278237306916) (lf 7852564565) (lf 7852564565))) (node (node (lf 13758505101) (lf 1135019264605519877) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 8412679166894570913844) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 140752723574840) (lf 15101272279) (lf 15101272279)) (node (lf 2105569) (lf 122060556173406) (lf 2105569) (lf 2105569))) (node (node (lf 14429659287) (lf 117658348077100) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 9298140910026889052236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315872) (lf 855787292689154060) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408175)) (node (node (lf 14832607393) (lf 1035951070201561184) (lf 14832607393) (lf 14832607393)) (node (lf 5973352521) (lf 1022407284762116108) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 972880883672088598) (lf 909355) (lf 909355)) (lf 3342697))) (node (node (node (lf 1171591) (lf 125353251864622) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 1008918473160097838) (lf 3288670247) (lf 3288670247)) (node (lf 14430134467) (lf 124805308022816) (lf 14430134467) (lf 14430134467)) (node (lf 17181868248) (lf 140750106263600) (lf 17181868248) (lf 17181868248))) (node (node (lf 5435957261) (lf 139646903238740) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 8043699252721969889338) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733439179) (lf 1022431477776384068) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 7969930296323065118788) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 138549069316142) (lf 10268893333) (lf 10268893333)) (node (lf 4228325409) (lf 1035947767908483156) (lf 4228325409) (lf 4228325409)) (node (lf 141302345474209) (lf 1153011674090078222) (lf 141302345474209) (lf 141302345474209)) (lf 3408193)) (node (node (lf 122606352326807) (lf 918833285130780716) (lf 122606352326807) (lf 122606352326807)) (node (lf 1679563) (lf 1022408384407977998) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 936852086921494554) (lf 8389501029) (lf 8389501029)) (lf 3375485))) (node (node (node (lf 1384581) (lf 1135006071070359604) (lf 1384581) (lf 1384581)) (node (lf 3154485291) (lf 1135026961187029038) (lf 3154485291) (lf 3154485291)) (node (lf 52232775720983) (lf 1022424878693253158) (lf 52232775720983) (lf 52232775720983)) (node (lf 208915598884980) (lf 120958897029176) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1812111379) (lf 1144034160575987719) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 8486466146488078221370) (lf 12416508055) (lf 12416508055)) (node (lf 16980386013) (lf 1130525566220091472) (lf 16980386013) (lf 16980386013)) (node (lf 3326229) (lf 1153043564893814872) (lf 3326229) (lf 3326229))) (node (node (lf 1270064576834265098) (lf 1008908581716361274) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 55531042054213) (lf 9371927891819419615318) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 1153043559927758862) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 8191210140627843104918) (lf 981896874993221676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724082885) (lf 1022431474555158548) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919729) (lf 1153022670414479392) (lf 17248919729) (lf 17248919729)) (lf 10604290092)))) (node (node (node (node (lf 1204357) (lf 139648581017726) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1026940568519524396) (lf 11476967587) (lf 11476967587)) (node (lf 13624729743) (lf 124804636934166) (lf 13624729743) (lf 13624729743)) (node (lf 2007251) (lf 846773497975144484) (lf 2007251) (lf 2007251))) (node (node (lf 10403045515) (lf 1135009369605242938) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 8412634130898297126964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999917878962077846) (lf 140754334122032) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140754603163870) (lf 107764756840516) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 10182981059645284720644) (lf 1135033558995271782) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11585104751532957843482) (lf 1008918473160163404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612319) (lf 7674512144379207122956) (lf 140202699612319) (lf 140202699612319)) (lf 3227941)) (node (node (lf 12684894363) (lf 981902377114878038) (lf 12684894363) (lf 12684894363)) (node (lf 15503777987) (lf 9371972933313251541088) (lf 15503777987) (lf 15503777987)) (node (lf 127008761233574) (lf 1153029266679037972) (lf 127008761233574) (lf 127008761233574)) (lf 3375457))) (node (node (node (lf 172037) (lf 138547391594540) (lf 172037) (lf 172037)) (node (lf 1026919682161262724) (lf 918836583665713198) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843409) (lf 138001327063072) (lf 1843409) (lf 1843409)) (node (lf 2007269) (lf 1153018272770555942) (lf 2007269) (lf 2007269))) (node (node (lf 9961448974183116652550) (lf 1144026464464650316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466515) (lf 8265123228703135580212) (lf 1466515) (lf 1466515)) (node (lf 15101272217) (lf 138002669469776) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 140752388063326) (lf 3227907) (lf 3227907))) (node (node (lf 7895918115861830975622) (lf 126454441230380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138551150198964) (lf 9371954907919625748556) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345490653) (lf 999902480765272076) (lf 141302345490653) (lf 141302345490653)) (lf 3473717)) (node (node (lf 14832607373) (lf 1135032461027147876) (lf 14832607373) (lf 14832607373)) (node (lf 14027399367) (lf 124807187365900) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 8191237156723686408214) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539307))) (node (node (node (lf 139269) (lf 139647037456430) (lf 139269) (lf 139269)) (node (lf 3825541157) (lf 119852807913518) (lf 3825541157) (lf 3825541157)) (node (lf 981902380672499858) (lf 1022408385884373028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17181638840) (lf 990899681972748336) (lf 17181638840) (lf 17181638840))) (node (node (lf 9731956877) (lf 1008923973335646294) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 9298077849736501100602) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 1130525565414785092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 1153043563551637572) (lf 3260685) (lf 3260685))) (node (node (lf 12416393365) (lf 98966650388532) (lf 12416393365) (lf 12416393365)) (node (lf 175926021586976) (lf 1035951066443415636) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345375905) (lf 855787292823371790) (lf 141302345375905) (lf 141302345375905)) (lf 3260741)) (node (node (lf 87421577519247) (lf 1144013269854748716) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663171) (lf 1022431474152505358) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 990896381961420826) (lf 8389500973) (lf 8389500973)) (lf 3473789))) (node (node (node (lf 1646737) (lf 1144013269854748679) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 1144037459110920238) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151174) (lf 124809335062566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224522429) (lf 1153025970560024632) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10134659219) (lf 1035951066443415559) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 8412697184591615311930) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332690034775) (lf 124809335472216) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 14698143899) (lf 1144016570537721914) (lf 14698143899) (lf 14698143899)) (node (lf 97926681115943860034904068) (lf 8486529212276024311894) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 7969669061156398088212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 1318945) (lf 1135019264605519916) (lf 1318945) (lf 1318945)) (node (lf 121510062301325) (lf 1130525562193559572) (lf 121510062301325) (lf 121510062301325)) (node (lf 17181802672) (lf 972880884343177248) (lf 17181802672) (lf 17181802672)) (lf 98966650789940)))) (node (node (node (node (lf 1204359) (lf 102263507337260) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1026943867054456876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122059750981774) (lf 1022424877887946778) (lf 122059750981774) (lf 122059750981774)) (node (lf 2056371) (lf 855787294299766820) (lf 2056371) (lf 2056371))) (node (node (lf 13624369291) (lf 1144016568994218042) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 963869282075836468) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1022425979412856888) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067261) (lf 972891881338503248) (lf 17249067261) (lf 17249067261))) (node (node (lf 1237015) (lf 1144052852743716988) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 1144026463994544204) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114587295) (lf 7674566187574735667212) (lf 17114587295) (lf 17114587295)) (lf 3260711)) (node (node (lf 14832328853) (lf 1135024764445753430) (lf 14832328853) (lf 14832328853)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 1621353597059530792) (lf 7969714098252183502870) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3375461))) (node (node (node (lf 1220741) (lf 139646432804871) (lf 1220741) (lf 1220741)) (node (lf 10847144904496058220550) (lf 1008908577555300398) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027432081) (lf 1022431475360464928) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 990910676418101286) (lf 16443547829) (lf 16443547829))) (node (node (lf 711647915559436422) (lf 117656804573268) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 29140480991253) (lf 9371927873127721943092) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002698) (lf 138003608993886) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 990906279982137406) (lf 3514795) (lf 3514795))) (node (node (lf 3825410071) (lf 102265185058862) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179297) (lf 990899679556829196) (lf 123710025179297) (lf 123710025179297)) (lf 3359035)) (node (node (lf 990895282853200012) (lf 102258474074156) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14564335817) (lf 1022431474018287628) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 8191291199919214952470) (lf 1941675) (lf 1941675)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 981883683873701940) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 981902372551442478) (lf 7046897705) (lf 7046897705)) (node (lf 12544308436063486623812) (lf 1022424878559035428) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 1153035865627951152) (lf 1007675) (lf 1007675))) (node (node (lf 10805715085) (lf 1135024762163740677) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1008908577555513402) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956382669815962) (lf 124809335324742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 990910679236673616) (lf 3244303) (lf 3244303))) (node (node (lf 14564139161) (lf 1026919681690992692) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1144039658134208596) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005126304) (lf 990896381156114446) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260743)) (node (node (lf 122606218076303) (lf 981886979388424236) (lf 122606218076303) (lf 122606218076303)) (node (lf 14698504331) (lf 140752723230734) (lf 14698504331) (lf 14698504331)) (node (lf 1941709) (lf 140752253567002) (lf 1941709) (lf 1941709)) (lf 3383707))) (node (node (node (lf 7379454317793767374980) (lf 918836583665713159) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 1135033558256893998) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748167) (lf 124807187660848) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345000124) (lf 999920075904106552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10403111059) (lf 1135030260460388448) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423310975000) (lf 8412724206189379584058) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101321435) (lf 124809066119256) (lf 15101321435) (lf 15101321435)) (lf 3195163)) (node (node (lf 14698111115) (lf 1008918477321011276) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 9372081014206750490710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 990879888884105236) (lf 134705543946405) (lf 134705543946405)) (lf 3178841)) (node (node (lf 10805829785) (lf 123151745450028) (lf 10805829785) (lf 10805829785)) (node (lf 8117504253868195217548) (lf 1022408384944848918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 990896382364074016) (lf 974965) (lf 974965)) (lf 112160789856261))))))
set_option maxRecDepth 524288 in
private def p29805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d243a990388ce7196433950598c5209cc7b3c3411ecd3ede17e82c48fa33edc3e84f678bd61cfe32c8f668d871b0c39f50578c2e120432947dd8fbe1f747c750558e660b1417e8650a0a718a42e7866d8cb219b22cac56d0b29414639b87298f761ca2827ce271b220b04739504d97d631741608c989e6b0cc401f80410c723cd2823c629208d412e21b8420a0931bf40b450478b9e3e4a337c6590cdd3c4e1398f12a08b175c7c94fbf889613f42604f678cda3d9c7df5041a0823a3a821c33f067a2112820c5751d0940fe27e868a8ce719cc39f503d8fb61b041aa500d88b6403281dc47f0c4d21be43790318c7240c281cc7e91f1d40de16287a38f461eec39b50358f421f24393502585364092819c5030ac140c601f8041055640c2396c7df0e5940c618182e0a05f093463c5009a012017a816c4370be940ae035806f053a17da814c51d0d2d409e79e874ca04b09bc14950218ad64082811c2b305e5408631b8580a03f01ac037829ca03b1eec3d146b3808e1aca364c7c70d92017a387c76f03fa1d2c387501b88563f967f2805ea0331e843e487d4a02f054c03f4ffd9ffa12aa80ac30700fd404e3bf86f18f961bc2808c4b700fd3fc60ad8ff08d971b2c02f4ffb83fa3fec37a500da01a044c807c7810dd31f34374500d875612b2805c05f014e40267fb86c69eb303b409146d39eb21b4a803c4b7200b110c03f4ff9867a3fe2801c4390bf5400631887bf8f921efc30847838f8e1e0a7ffc7070db71f2c36d4ffd8f063fee3e3870a9ff30cec5404ff78f9a1b4a7fac13505ed3fce0ae8ff181ca01fa7f7c3bf0c9d3fb621884f29fd7184c7f0865096d313e45b44fe986d6117a365c6cb02261ee43764fe59fca1b227f3c7831fcb1f1c3b54fe39fae3e3a7f0c5f70bea03a47efc26b05391c5e3e387169fbb243c489807e9fb7198c333834a9fb3037403f4fd79e020d527eac50b0ac13f4e0af807e9fa309c418b466b9e0e18ac2d2866a9f9f0bec17980ff02a604da7e6c2bb05720f4234cc6630d313f2e07282088ef71f243bd4fc982be09ac7e3c0e900fd3f163a987488f531eec3d44fc385360a527e0c39b0b253efe3ee873f0d1b196c346860906253ef63cc852e9f773cf43e74fb9889613dc25f4fb78fa61e627dac6410bce1a2a7d9c5c10c4213727d8c43108393ebe14d83569f5b0f3c1fe4efb8cce3be41968efb05720aec7c146fd8f961bf27d5c70d1ebf3d7c02f4ef98cce172413a82771df11cf63ca873c9f53112c23c46c38d861c8a7d3c5df0be91ed63da85b69f4b1964321868e9f03199c31282b905763e0426f4fa38cce1364312832e8d771aec3e84fa185663dca7bcc65d078e17547bc4f9b82ea3e6a3c4c7df0f111a4632d8690831f199c13b818f06593cb63338f2c9f3f19642eb829b0ce20d5c3cdc7d10fa61d3a3c5c6590fba1f8436186bb0f9e1e2c7cf46bf8d7e1e6a7cfc4c309821694300866a9edf199c1598f6e9f3b127423c4f9b8cce0acc1a183289f17175c7c5868a9f3304d417d4f978e460a127cac3db07ae00c27c9c65b0cd63e467b88f8f8cb619042f3868c8b3315b41cd85989f1b175433ac62b0ce93e2e7b886708f631b0c3d885b69f1316dc3e787df0f613e1e2b6857104911e4635f87909ef7199c7bd4f858fa61e2a7c1c3df1f030f7401843d187aa0f440184f398d163ce43c54f7f8ade15c40184f7d889a144426f47658f761d92359c6b30db602d27bdc3330d053de63f086bb0f161f7436187cf0cd6180425f4f778cb61a327bac56b0c7617842c14f73826a0bd27b8cf670fb91cc631284988d7b196c137833f0d261f9435e873105360a4a7b7c343064d3db622384769ed71134288813509311a2e32d868a9ed31e247b3c7df0f9d3d963dd87309ec71cc43dd87e49ec303dc08e4f5f8f721b2a7aec04104c2085411a4f5b8dd23d663e6870882df113426c416d82de00240b640fb81fa03ec3134f57855a0c9a7aac2ab05e93d4e23e86269ea308541194f4f8c720b7a20ac4151e9e0e74207835f07f93d3e1da83b707f93d361e785ca9bc3094c12c8de09e97014c132807e9e93122431342e38c720b8a7a3c15b0411000600580030002017c1c586c50eb71f2c3ad46738d861f3c3394f458cc2178431d867c9e8701cc25c4f41888e127423b4f3f830a06240184f3d8fbe1cfa79dcf250a593ce635d87e09def3bdc26f4f37872a00c2788c5650c62174c7884f35855a0b8a799c78908920dc4361877108bd3cc624e852c9e5f15ac2c04f2d86520cac30c85bf0d053cae37a87c70dbd3ca6110829905013c2e14c82848ea3199478546c18d821d42793c3bd0c9d3c9677f87969e4719c42d383129e430de40184f1f8cca113428783d909ad3c76332844d0a1e0f6426f4f1b8c5a175c3364f158cb63c6a3a0c65b1e2a1b0c3e78f0f0e821aec3f08f1b8d1e1a442ff85a30cd93c3e18a86031e1d3c663f08f178fa61d0278ac65b0e7e1f7418a86090d1d3c4e15083129e2308a42bd4f0f862e169c3364f0d8cb61e243c586c30d761f3c3f0866b0b461a2a785c3d9089a137a784c65b0bd609bc34687b38b6e1f843e987b29e0f197422484be9e0b0d7c1da863707013c0e14d85eb067e0d543468f018e9a3bfe3ef87dc9dfb175c3384efb89ba18941964ef989ba3bde22984550061) (ReplayFast.packedGroup 6 0x1a42892c2ab1e9d448e315866ea24318d4329511f8606194a88ec2ab06060b7288dc2290589446622484c0a22f0dc42bd510b8662442a88ac2ad21163d5a889cf950b9544463368f710d1d443e845832c8b6316c425f510d865e068c193510b855a0ca2884c2770655441e316866e9f3b111c7ce51058b521a2a881c6e90d8944061ff8403072a0e442f18380a1ff18ac84b8f690fbd43f62d2866ca1f7060477d50f9888e117a87bc643093a1a3c792cf250a5d43d61e984e709b943ce1568626a1e318ac24e866f0fa214ba7f2cfe5085143be3c887e70d1d43b62788682a1b7112486d50e18c56190c24e90e10a5d43ae3168f0ca1d3189c873c36306f93c3678684bf0b4a16b4872c66d1ee21a2a871c6330f7d436e315866b1e1a12fc3f090daa1c31e643cb86bb1dfe437e33685a30d15437677f84bf21b716b434550d98f22130286bcf710cd9435610c8230a1a71ddc3ec50d18cda433e7dd8314a19b174424e862f088e432e1b890a788be0fa43b2877489d713ac85350c989de19ea863cf85097d43162778558a187178431d867aa183026c20e437b8bc60dec79750bf8f221c4a855c5e1215542f61b88f22a177025c05f50b98c6a3f427dec49d0cd63ef285bc331065942d612986c89e1f17447874f239e461f7a859c7e11f0a1f7a858c5d70cd9164612f82510b2119ae7c286bb0cd542be1b8849d088e18bc22f50ad82461bc435c50ab8c763cba854c4ef0cfd429e2f2867aa14b16f433d50a3885e0f3c20d50a1878e1eaa84fc577213b117c84dc7770f494266274867aa12f175433650558bca139433d4fcf8baa3f3c814cf690cd9401e2f2867c9fe313c42f286809fa31794278867a9f9f112c7dfc3c7097d3ee628486969f17099c11c4f598c6a1942791c45f0ee61e32789c5d51f253c3e1b885769e071dec23b4efd86be0e7277bc791097d1f7e1e38f068fa718c482a47cd8cb23e2a3e5c6591e45026e027809a8f93110480347c7a0ba3f3a335c6590cd51f163328ef68f87196478747c18cb63c0a2c0c56b0b011af62f586bc882b015420a45918ace16423dec65f1e251eee0248f588f73198c81447b784d63fc23dac65b1f7d1ebe32f8fd08f5719747dc479d8cb23bf218bc65f062d15de2b28576822300dc088422b807208aa1bac03b06e90dce01d8372814f00d405340a9806a02a2055c0350155048e0248122824f0124093412580920492090c0490241045601b8114816f011c05b40b5808e02d205cc047017108fe025823e847b012c11e4117806e045a1bbc03b06ed09060258240822700dc089438d809a0e321c7c04d071d0e2e026838a8d1f196c34747258fa61c92367c7df0d9d1b363ef86cc80271ee400947578f721d5a38fc7b90e3d1b5e3dc86d68dc31ee4370476d8f721db23afc7b90ebd1ade3e386b68eab1f1c3d547538f8e1d5238ec7c70e391bd63e386f48dd71f1c375472b8ea61caa3bec79d0ef91dde3ce87768ecf1e743b347a18f761ed2109c7c904251cd63e487348ee71f243b947598f921e823a5c74b0eb11eb63a587ae8f0f1d2c3c3476f8e961dba3b0c74b0ec11e563ca87ac8e431e5439046b58f9a1ad237fc7cd0dfd1ac63e586b08e331f2c38c46118f8a1842389c7c30c211c463e086108d9f1ef430845b78f6e16da109c71304251b36388821280bf1b3c02f46c78d9a017a362c6c700bd1ae6362805e80271ae400946b78d6e004a35ac6b500250c4e32f8312862b197c18a43198cbe0c62338c6590ce11a4e32d86928987197426144c78cba131a25fc65d097d130632e84c0898b197426245798aca15e22bdc5650af542562189064a0b7177c82d4f61807e3d827bec6651ef905be332816e9eaf199c7ab4f5184c23d42124c05304910e7602a839c8d37198c34d46978cc61a5a34ec6630d3908ce020823289b7199426d44d98cca1362197c667065d137e33284de89af199426b44dd8cca137233fc6610cfd087e2b8821e86d315bc1b4413780a204da05fc04f017d02c601e80b0823b00fc08e45838ad6160a2c3c56b0b0d165e2b685968b2715b42c94231808208c211cc041047108d60208234846f010411b437f80860dfa1bec04306f90e0e02183828703010c1c0438580860e12193c667064d0ca633383288657199c195432d8cce0cb278dc6591e3516162b585848b1315ac2c446838cc21a0a340c6610d0119f6330867c8cf7198433d507d8cb241f2839c65920e5417e020905ea127176c8104fb38cca3eca7c3c0531f0d3c160218f048d631ac400950918a7e12e204dc0bf0132026c2e5508f873a15bc1b28626a11b189c0849086a117170c13b82750c4e11462278451006142266fe8ea70a563ab2843c5c3210d40360a3803b2019421e2e080a11efd421617981e705ed420e6fe8e7306a6393a840c1c1037a024405845918bce164283fc6150c9d41f632e865f15f541ee31b864ea0f3174c1148280a0ef0acc1a18f98a0eb26c427c89a8a0e7197432d8b909f8315b47e0507180aa125a837c6410c862df2831c30720c53c9e183812f05ed160631b8f270b0141b62f585e714fd41ae70185751bc941a61ed80bd0141404625a9010a0cf05540a98652a0cb0f3c20f5063860a01fa830c3050ca1417e033802104694176028805305f5416e21885faa0730c1c09582f48e93)) (q (ReplayFast.packedGroup 6 0x6147bf4caf84d208d2618cc3118560b045f04c9398a632bc1a98c92a437098c12452198d421a5a0bdc17f02f600c290bc51f0d39484e27e84f915d52ba657484fb15e921a60248d49242618e40258d5105de3554909804d1ac63d846a18f050c6e35847ae88691ae148561af838090d3353c160857510d1484e0258d5105de1942908c7090dd204427b0c14f1ec1483e10a8230a41b098c2cb520b857209d41934d379a6e389413e8e4ca41303840748400a40f19243134efb8302139c77d520580a2013c0fa520383163e048ff520187a6138426d51ff831647f41974f818c4a3e028fec5c904ea09dc3e2457786e215da8fdc3d309ad08e61348238a3f300ac11a51e58b2a17dc2fa826323c947de3708702a3eb190c2258f0ca3e7177c21e85f4a3e3054409b51ef8c4a132426a8ef9065d47b67b484c49f03137c1ef8f80a07f190c81f51eb84920bca8f4c6a10cf9479e133829ca3cb03a414e51e39eee16bc18951e185660c9a8efc3e9084a17d2388c7a10e214776873837d06be12428edd01d0f1d15de2bb83e923b31d9c3d251d7867a09c48be51d58f221f643385027a04e0d528e9c66323a30aac31351cf84e20c4a8e6c42f1f59472e0ae91c981ce08228e3ceff1eed4716158811905bd470e1818f54a383163c77a51bf82b212e28ccc181089a43d288ac6672229458e8cc837c825300ac012812922c546f6147823ca377040c0808626a3730e2c203c7610dc90ffe0aa8487026d0fee20385bd07fd0fc61fd83f10b9545a60699168a36f0ae413a832ca3530e841ae811323520dca7a6c38106fa178c7a651b58de204828d9c035019e1ae28d8c5bf0b92100a8d7c2d702393bbe3b086fa9b7701340248dba8e9714ac77746d986e61d2c36c51ad80fa01e425c51ab8242003411e51a98e961bba359c08b0d65469e1d386c8a34b18b433651a385560bca398c1350e623e62341c63d0d05468624184b8a297035c8a5519f820a189a8cec2190469466e2a284b8a33310bc25c51978c6e160a8cac2e90c4d464e1f9837ca32303bc089518f8de646363748112a31703b408986e70de21eea38ac7190e29460e0419182a3133fdc36e514f8222453c0915187810602da8c1c0b523061b728c2c0f302d6048c37a8700a3073fdc0545181810a029c0b586fd0da11a3677f8f3d0d191d3e3a7874d1e2e3bfc346517f8c460bda306c6050c1a45f67bb917b9e320c4a8bcc3d90a2a137a79bc45122c612440998f36a2ef099c11a517584d208ca8b9c0e51e8d45c609e848901e645be36f86f5024545661d7852b01a6406a8a5c08f0161015e21885df00ae17e27f1c44d09253f6e27c8a5e9e93112c2238b509d573aac74f85291bed395627d84fd170137868a5835498f340642bb4bdd8c120c4a02bc431079e015c8b5841e97b332fc2928cb680af015c2ef84310bf22f640f4858a97b310c42ef85f900ae0f3c20e8649179e2f647ed83cf083a146c77e916708012f6602a826b22aa0b947a4908e979f0bac2ca475581e60482244c08b016910561d783a91ca9015e21885df0bf209ac8af84310bbe12242fc805705d609ac2b58571046610c41e7841d0ada45641da839f083e0f846f040578ad615bc1e7916f22e20f3c2b682eb22de3f8c20f841517b209ac2b5857107c203841198bcf00963d1c02b8bdd189e33c463480c902960ebc01c917680af012c1d982530b3e1d543ca876b00ae30fc6318bd7029600e406286c680af10a402c805722e92f3e62b8c7318f22f3c12c83af22e545de1268fe4a2eb3f9406480d317992f661f08ce518ea33fc12983b117b245ce06484290ed61d542cf517188020ed41c04fe38c3615b41e7841901b63f8c05f8efd011e10028b7c26b079e457c20e44898862177c1e78489083a17e48b5c26b22bd162e06d8fdb013512262c584310bbe0f3c24484671dfa10042fc916781c23f7a6f0c1e703aa459c6f08c3f18e6333c6318cf117ae052c0258253007615d4062916c9bc345ac6168c3b189e37846158bfb179a012c01d8575028203248b6c6c70f2a16828b5c0d3029614ac8b4c70f0851459e5ec8ce519a231d467f8c0d1886011c064803b04a604f47f2516580e602fa8b1c4510925457613982949dfb0ed477e4fe384d601541e7915b072201fc0a984930c2e18943108fe2882b14dc28184149fc73d248af841e891301542c584310bbe0f3c8ad833905fa1aa435186490bf20a648ae848920c60e447f18b7e89130f3c2ef843100ee036c070841f08023bf41af8488a2bb0c1c21885df0bf209ac02a83cf22b645741ca839100fe036c070841f0802122628d8489069644b42b58380a2c318b455c515d8b1610c42ef85f905fa45848ae4b6996f62da45b8515d85320ce48ae51619e5e0dec77e515f81b60a728aed03d0ce2414c2eb8a0ca2b7010c01e8400a2b315bc310839d0a36107c0f18492a2af09ac8aac077053944b6333912ca2a7111c23051518222453e37486f2a29b17ac349514b8e4a1d3a8a4c2591ebd451e31590b0a22f174488b51458dae1bb28a1c2a1062945061e383eca27f3d7c3c284a8a27b18d4327513b8c861a3a89cc5d50ce144de07f8136a26b181c2d684bea2670c0c89251318fce1f6478a512f8bfe19b2896c2b30c4d44ae24d864ea23f18e488f5129845218c42bc51278bd6) (ReplayFast.packedGroup 6 0xd9c22b4fa39f46172426d535b80fa08c42c153598052115a9abc17526a14d560c5850126a747f47c0832e9e4308b4790535185660d0c19750c7a07e112c27e90c70fc14d3e0a98136a69b03dc09b50d1a0a61f3c79e8eff0c52173c86883170c1216bc7bb45798b9e18a42bc4f838c4a0ac47c184dea697138c9a4d34502f6136426d8455268f0f7c018534588a60f7426b5343853609bc83c53218f9e16bc990534189c643ea99fc18105660cb299ed07926771cac3ed53398cae4cde2a985fca1af435c7bb50058882401299ad1a51f761ef2999c2a1239d4cc6009870302d53cde28d8f36a21f199c88747b38cb61eca7a6c3b51e9912a60a384a8a36b04fc8da527984a649e2165c157059549ae0a1926aa2c70edc8b151598296456287bc4fb21ed422e333908aa11f015484750f98c5643e2959c0f325654b5607992d4a42704f40fe4ae9a4262ba2094c06d025118362d4860c9f7b13dc7de4f2388923c8a85ec62f21794c261dd9308a4ff051493f532f81921222940c0c901690e361d6838ca307050494045698186460a109c56904251b362b486cca5f30cd497c529d829e4a72948c53b25210b661de82d89fdf05547f751af82ae46ba8d1c30323454cb62ed85f4a30f030c8c3532b84ce08ca2c8c6410b211eee09d87ba89d71aac2754869808e21a290ac3b524294ca61a49216a64f0ef49164feb8b763faa7a8c0411ea11ece2b387b31f1d4c1615893049f9b0f447e681790659403e0a3900ea04f0cec8139288a64b3f143ed866ea64708040ff807ea6433cf4189531f87a6139c26d531da57e164a5aac9ff0bae2d6435489ff0ba62d542eb8b590bb22c5c27890c2a637168c2d3917c9fa709ac7e9531986fe00a4058531784ce08c296fc37d25be0e0298ac04902821b228aac07d22a94c4e2fc93118b7a107a987c14d0d914c367fb92e0a6170a2c93353098086038c1fa807f00460dfa04fc09f013a172a983c3e1257d4c161578030a6070d7c8c95301879e177c2e5418d831a00c297fc5d5078e0fa297ec6a30d2d43ce33390f2a5f70abc1588f94a5f313c434152f782fa05e47bf52f58bbe425482bc0db013513ae31a84ea8923125c82b8490a583122407992c0a5e71b6c37880b500120482978c34322154bbe3f48690a3ff18948f791fea5db05ac37e86e6a31f03b48c7529f87524a7a975c48f026d41962109065257d4ba61be92bf06c2106a7a6c35f1e994b9e7fb92b8a5cb176c2c151b585fe46d439c52e38b2a0e728cfc107233d4b8604180c301514b7e2f18582a5bb0d7495a52db841a08f296cc3b900fd4b5e29581fca5ab00d4069813d009246d435c52d38c9603ea968c3e125711b4e36980a8a59f3d7c3c284aaa59b1d8402f52cb9ebe1c340fe52c98c8e46ea848c3b902ba120c84852c78daa02a41f0837ca0130214067900925754b1637b875f07154b0e777838ea5833cac09044a9895246343c05211a42207f295fc35f076a0df295ec3bd09714aee06783e701514ae604280a8a56f146434e52b587460e2a959c13d1ff6048a958c15d24970364104518f8276463c92552af8b7a108a956c0c307ce460a955c1c3226d4aa60e48208a54f020c06180b4a54b176c2fb52a3a37604da950c6a30d314a7e1ae847507154a7607b81e3026d4a6e1728626902f206440b807ea34f01348d35299802e007c03f5297802a007403f529383b64a4a16cc3f906f90b2e08e82cb05b2189a94ac5951df902560a191908127024c04a85caa52712149455291877e055424284b8816f0a3c05b520f84c2483a365c0370d954a3e01b8147075e1b2a1c6c35d0b1e0e32946c1dd21754a2e0aa9136a5130cec3de52878a321a5a942c363070540b62ed902c882f105c2e5528383b644da940c473024549fe07782c1022149f60178397049149ee0aa8485026d49e602583a70b1e1b1c390823e846b00bc11a52778072050402483b3229149d609e80f31ff60482807c113201e129a939c48b020604da7a1c0771e8549c61248027017d08ae126820d045549be1348582a31704ec8c5526d8bbe1012935c1fd1eb6044a934c03b07563d7a8c9c3bb2325499e04580b699630d3c658526588e6305a931cc7f06a63262930c0971efd497e2399171818a45c292ec303195d496e028805322fd49660628bd6a4af2f840a38c42a4ab04ec925c0ed0241491e9238cd9075233c2817d24b205e31a25f9c14b02862fca929c0d7011e02fa928c0cb249f021405351778ad615c48bb524d996a14ac65c524b84b2094c62b5249807600e462f524787620eb46674bbf8196034c5df52458d92490e36f80b4a4830b5c6575229877248a267dccfb1886312c2928c3e99f733ec672852719d933ee295852919f548fe077900ca027048c80984a6a47b032c04280a70da71b4c0fe4caf8ad615c4657523b9e7a1cca91cc575187548de09e8122980f01340248c06a46b188424a840f092548ce05d841ea463311c674852b19ed427e2e88371213d48be22584c0a45b15ac2b78380a44f489c616522b8f2a1b1a914c56d0ade120c1ce52278b1e30f2680cd0119e614ac6294cad98d22fe41608caca44b0d043a487bca447072c17a5221995a0d4c647521f98b615d464e521d988e32941a98c8a9fdf188c2b6857100f2057c12482f6831318547f741858312))) (q (q (ReplayFast.packedGroup 6 0x1474587548d840201faa45c5eb148546ae37a871d23555226169920ea90f18d433d4e059cc6361c22d8e589b033814706845b1b0139de1a88e76822b051c0778114a90b3c3c1b891d8a8cf126c22d9466a9070f3c21883fca903034c7f250bf8cba428422590bea8ff04740dc547d80261c0c0b44fa788623e9a2bcc5792032414a785c0a31e1551ee07686caa8f30f1c3d045198a1214628fac4f923e904a60328128a8ef176c2fc51178c5e445a9fbc5df27ed4f8e2e193e29e1f18bc78751298ba644a281bc5d3225208a481b450182861b2a26cc4ef02ee140426c54758ad24572a39c431083551c627790c2a8df3e143d5536d8892111c5b745e18bc24db2a36c6c3062551ae3cc852ca8d3022c8c245058d4e1412a33c3e9084a15822adc5030ab5453e09d914ea8cb05dc0f645058a0a1a5a8a7c0ed229d518e1398312a19f433c337468189de1a02a30c4e902dd0dfe1af837ea8bf04b40b0545d884a14b2809c141202518f631e867ea8b710dc285855ea207452c9be83db083d131e7e287e90e8e1e4422584fd0d2616b42634115a2060452852c4f91f7d0e6e1cd84988e270f9c36944d989b2136c30b90a487ab15941b8871287a302b41ea840286f3178c1e8803106f20ff2a18c44d286118fe2ed85838c7e160aa2cd31b21ad515e1398672a8ab09cc2e7867296672e4c1b88b32a8a7007ca2946738ce60c4aa29c065023943b62f290ec86d30e541b4545180a2013c0f552cda59a4ad2a27c1772841513613891471f760c4a34ac3330d29512e13d827f0f4116c632e868b0fc616c43f054499ea20bdaa23d03520f1511611491290f460b1aa21c2a104e208a418c923b058d510627a81f0a2fb0d042f5827322f950fe226912c8d070cd4341543d8f7e50ee3c684bea873196c2b385e70e2150de79e879ea86b18f419a867ca867415c20e541fa83e451a781cf030fc550c627391faa85f18949cc83dd09bd4d1e3ea877308c14d169a2934709ad50b62d7831682ff05fc1ef84de9ecf09c42eb8f66a85713f44cc50fd9f0a1aec87e9360a853482c124535ba6b64db403f5427889a04d42888492a617031c9855399856a4e620b7c17702dd509619e8740a84710d420d542187b2145426d416f8a2205baa0fcfbb0f5d160e9b68582a6f70eec20d4f2d89ae068c26f4695830213a4796937b0d2a19fc30b8619030213a419685c909b950760c08f1ca8373cf4999534d829e4d32a0cc33f23c51ece2f387b2a82f42cc347531d8bd63ce679c87de9e5f4c7479751df8ba20dc41e385dd243213d43ef878f0eca477aa0ac7910fbd36766ce8eed08b63b52a09d28914ed16c63df8f850b61504621885f88c1b196c306540f86663e6aa06c4fd21b543be27e90ef0f69478e2f58f769bc317ac8e387ce8c234d0c14d8de08c1b183430887bf1f8a1f8c8f1460d8b661832a03d407160a0cfc51f5325a64a1ef2a05cead1d32116c6c854098bae435a978c17525e1501e19e833b14ed5016131829ca807031493a54018a261a5a1a4c3490d314ffe19d8948a7fb145c9fdc177263d4fe62ef84312705146628f851913314fde21893f5879e10029f9c3bb07094fc61b88afe8a3b0d2428e869ca7df3b0c1a88e60a2a303b409d9150a04f0a6c81353ed82ba0822180c2ab02360c0416f53eb877a0e129f4c42508414db602180410b11160e9b68582a17b0d1c9f04df3889242f268ecd1d1bea0f9c6f953e78ee6117a9c8c5d721620a6c13793910fad3ca62ed85f91e52160a9f2c61d0c424c029f1c2b306864d440c3905d03063dfa9f0c17522153eae0fe804b1f554f7e4fc829b14a54f760b193a4a7b71704313535586864d522adc42f0ab54f6631c82ad211642da7c1c2af1f054f5e27193a4a7ab042c0dd53d3a60a189a9e8c63905560c0c8e182e102364d329e7c62b0cb24f36223938ea7970cec4a846d18d621b429e4c50109c605dc9dd53c788da1efa9e2c639060619521bac57506e94f0e1d79168a783185c32a50b7855a42da9dfc3b10d914ef624d8fe8a7770f6426d5101832a44029dcc04b008e0a5a9dbc6190ca94ed602980550b2d4ece37986ff02d14ec61e383eaa75f085417b53ad842a09229a0c33126814eae05a8fff9ffe07f2369c08501961b4a8a8d15102414ea60778110a42303bc0a192109eb73d6c0fe53a7806e00ec231538f8ace4e3a9d2c3d909fe136a9d1c42507d1426e84d857aa23b18e488e53a1821611829cfc33b04e60c5a9cec56905090b6e0df82db037547668ec91408e27117c3bb8712a73711343135399856e00c29cbcf851e2e4e5626285b5062d4be62f292f8a7270ce41aa53918e520a12900c50102ee48029c7c6450f7d4e363a28f3d1eca1d341498355271708ec17e82f2a7130ef41be5387828e4b3a9acd35903214e1605780ad017d4e0e1e78402a70300b40c84d2d9cf60f9c696537f8b7a17e2039c07900e60a729bec0e101613e068fe8f8106594dee26c84db0c4a17241964f218c7e3c829bac62f06e24dd49bcc449078e13129bbc6cf0f3d4dd68ed857a86c30d841c15373877a0e029b8c1c101c242029b7c78f0fbd3c862f18f2f1e42160a9b6c22d00614dae797935b06f94da61b0837ca6cf056408e536584ca0922860c5c30b9243029b1c155026d4d8622484c4a6bf014402781f2a6bb) (ReplayFast.packedGroup 6 0x13ca6780550842154c2a2855100a23c9444484fd1ada371c7099171161e2212792c05500a23c7c4438f251b8d13961cd888d299e015402784210aa21a5a1cdd4cf29a6148c0328069097251ac44d94cf07364fa444484e523f54fa6a67946b11360e6c27c94c90c4a13c4a67805300a23bcc32682f6a3f711348fd439b9102533c028849b29b6222427c93e90f321e5c7c28eff1f7e3ed4222839b03e54fa602a804f27d214b2a6dd4cf29b3015402894daa8d7533c02a805128d62224a6c94db889a1262a6cc52329a1535e1ec8422a8d751ac44094cf00aa013c1e78422a8d7533c02a804f0842533c24d842528d613e4a69d2fd113d51aea69946aa9ab3ed40f954d39f0a1aec7df8601212d5346034806509713ec602a804f079e3ec2a67d4cf00ca01a425c851b0ff9533e28587fca99b0ee41df841aa99709bc2eb833f0bd6196c1e3879d0fae1f3c3d08eff0c0a478a7e1c26f1f85532602880550931531e15a8626a98b06049eb53ab81064eaaa61c3511d214b6602a92d887ab18bc1ea4e9382a64a0a6c7ce931b1e116c75454c18fc23c5c361c33d26650a5e94486c326850a4614b85af052152fe1388341297b17ac39f44c78c86131a9eac0a327a952ee1db839c8ce70a843168672a7b7180c33653d38c7219942e083df27a5137e33293db09bd183622386430c1952e632086928c7b0cd431e50e38892438a1edc3db017a108a7c4c5650b9e3e2482954b79f1a406488b54b58fae407489454b384e20cf439fc73f2966180c8bd54b39eee17fc39f54b18bba50d2a57c7910fce1e4c7e29422a38f0ae413a832e8e9b17ac7d7879b0e9a17fc8e354ad8f123bfc260c4c3098216b43038692a95709f45d54f0d889613f43218f0c8123024401854a98bd60cfc349539b8cca4e6aa53c60f0c0e1804a2cc33d26434c6ca2c93210cd9529631c8041007e0b82a51c433246552860ba90b6a93f25b427b896aa93b1764140549b8c1219caa39c3cf28e53ea608f8fa88f3742c43cd8faea933085c13c4c798b9e31e4829549787fa06dc200549586a614c2a49c5df0c2a184c98093f70436024c13c548f9cb215d470c548d81b65012a45c34712f151c6a0c8946a1a70dc47c690d321f1519e14380cd050143763c490dca8bb0e5420d5423867a2f72a06c5eb067e1a428a9c49d22a509ee2da827aa2bb02cc14c915ca7fb3e3c0f953b39e0e44c63c89130a70b190ca0c4bdd8d221a3c2d78bdca54b414c3ea87730fae1d94224837121fe4bfc292845ea45701ec104520188620f3c84a841b270a48549fb50d1888e43428ecc17721e945e6224837108c541068208e1ea1a3127422f50c9878e11242e883710cb615944b987df1be61e3c3c6901d0eca1e843b98f0f07da0fa42f3846304b20ec4067814715dd42ce1b891d9222d3f2619e90d09ee33dc422f4f318c8650323e8c7d11e613dc610194669daf1f443374b0fa6f23da47c64465806e00ec2324b07a0921b9a580c33d1eee3dc48914af9961237cc56b450d8c6e143213dc27b07d92bbe915859e95c718d486449738fbe476c88b41f383e625ca56ac41b13cb0ee41ce450d8bb64a9483d85810bea13ae7e4865089b3025c0c841f395c614344f28b0103e613ac56a41f393ca2c0428681f315de0f8435584d915f242cc8bc8b0706e2480458784fd1dae3bf41c283612845480690c850ca2f314344f28b010d5651c2859c9e50a162c0226cc9e51602136428649e583e62bbc4f291790a3e14548598b0ea2f314344f281f315de48645879179216742cc57c51798a1a42662ee86a90c6a4262859c3c72916431a82ac69f069127964f28eff0f12143456a81f315de18d4354905515f21eac2d6903f26522c3a4f2c9e515a92c3607a82a315130f2c1e6947c93cb07cc5778ae3093a111c3cb87710a1a17944f2845f06d613c45448af909ee14b42128fac9513143427885e503e62bbc9fe83d3161e0ff427d945c93cb143431992f915111436586850d0f9e2792286cb0d0a1a2c049948b0f03e62bbc32184fb1dfe522c345489382ee45e2286c6af11262c3c28686969e4b11d476e4a438a1a4bf2449c1f315de190c5718893281a2be2449cae324022b547c687cf1dfe07cc577864314851cc627c90da848713e479c41f3a91e4ca458781f30672090c580873115aa2b8c4488af909f242cc348489182ee3c72398d329161e07cc1218b01067204d428d948f08ce1cc478f8af909f21a443f08f8515c6112488c8dc5097e03cc1e693b3024d1cc6571949526522c3c0f9824316020ce4a47873109ce2be2398c4f9056f1a4433587e08487090c28d84370d5e12bc2b0424383e60ce49948b0f026a146ca4781c703a23c7457c824309260adc1018b00856f111427c86910fc23e14852909515a9090e0f981c71e3a2be40fb833926522c3ca47849b04062c0427c8f250d2107ce09a851b1122224c0f987311f320e5415b82b5291907ce09a851b1122224c0f9826504863dcc31282b709320e54a46c031017a05cc0fa41f39126224409a851b04920ad4a49849703e612c4a4641f3826a0ad417a815f0a36224444981f3017612c403f549589e22c32a49c13505ea224c448851b072252340f980bb20c5523609a82f502b65232a48c15d00fe0ee41df84209487506452149e58f3a2792a47ca430bd6)) (q (ReplayFast.packedGroup 6 0x67408c81b1210e5234a7782f2923745fc1ac82c90b860cc448d93511ec232b44b2491ba4b6188c18e92f705e601aca0247ad8ada15c43d6921b0f5a45fc072835924b60b2431182f3039a246c14e4aef81ca0a7248dc33903ee170c311856b00de0d2c97b832d216e069c65689d7158e2b2451a86290f351eb61648cc106b2246c3d686230c2a069c1708ca11f0e01d403c82089237246431185b905e60bdc0a881cd0d5e082407385f8923316e42fb48b798fa316c13e8bb48f5b16e42fb85570bf10d661ac85b929a617e21acc59f06b2154c48d459f8c2a19521acc2c9189e185432885f324410b262b68615202a0b2432a865109361abc1ac88b7084a24642cf87ad1736414c3ec86bf0a61246e02083bf24b6188c073815d00fe0984a7882f28f5b185432a86510d5e167c1df86230ad615c41198f5100ea01e417982f718ae5384913459f8442185432a83bf0ca217cc31485cf0d5e414c3eb901d0af600ec1d686230ad615b42b882331ea2092c17b8c5715de246c2cf8b9b0f5a07ec0fc805e95df2bbc1a98c850b1e31aa577cc6d0b1e327a48cc2c90c2a195445b86510be60d643118919223a0b840d38aee92330b2430a88b70ca217cc48c8c3118c753dca6d4c31834e06a465e49198592185432a8fef0ca222dc80a83590c521abc2e1891903ee039c1048ca1209a3dbc51a89d7151a0cec3cd49198c2a0b2432888b70be6318c1ac8655123230bc6158c3104fa275a48cd3271232487a631cc630592185432a8fef0ca222dc80a83590c521abc0738209194241347f6ca352722275a650c5c3032e4d4419b4c638c2a0b2432888b70be60d6432a8aefa64e487c91c891986a631642ba8c82916f0d6430a82c90ca21abc32a85b90bf245fc0aa88b718ae534c99385b90bf215b42b8921b243e491c8bf862305e62bbc48c4c578ada15bc243839c95df0394a7048b78592185432a85b90bf245fc0aa83590ca21abc2b6857100ee01f41cf83bd077222dc90d94e129a6487c48cc25f249248e40a4890d009624646318c6101a6163c57749198aea08346678ccd01a649e2486cc570aea31ba45bc6230ada15c48f54359a02a0b242b586150ca21abc5cb8911121a195431185b906b217e414c8a2b0f3a1f6c36088b70762233c179833906ae0d5406981f904be45b2467c56d0ae2486a45bcca119d2097c9939247196a06bc61f81fb03f245b21acd015059215ac30a86510d5e2e5c32a849b084a17cc45b88cf06b214c2467c4f50b8218840fb9263243a3cb47f648b7893614b42b583598f321aec8918b5e859316e41ac85f70c9a0c0c92e9015116e18a42e782fd20a61f5c3ea901d0e6a246443a883d119e08a4632857b08b60b2248cc2fd202a246499588570536210248cc9190b720d642fc843920c524662dc8359086a17e245bc5b906b217e42b5890f122610e43f6c43520c5166e1dd922c86b30a6417e90150b8215ac2dc856d2656409c02180330fda40ac48789190c9a17cc2cd905322b61f6c46788b70d820dc41ac8cd122b2333a995c6230ad6244c82e833922af40f48295027a2ae488c2f9830305320bf42b587b726562b1c5158a7d204e2c2c9f189b8a72742c499d9342a65719343578303202a170c311932b2726533e97b832ca72718a42e78cb90cda32d461a87cf0a563cf4562941316094cae80a86290b9e0c0c17e85c30c460cdc33687db0d824bdc9c9832ea44716e42fa818901d2418a80ac5b90c2a248c48f92230bea17dc8308651031203a480a52238c2a15ac48f89230b82170c31186af29da2b2418193c5265653d4a7c82e1299e3dfc91189bd243a05cc7a881b705e60bdc0f180a0a44717042e192230356065c05054cf95920c0c311861505c215ac4de8131299d53e60d394f7836a4872a7ac923123e185435794ed15924cac181862329a60b848bf80f7036253d28bfc56d0ae2486c8bf54f58c2a1abca768ac91246247c99583030c46534c170819d210e0cc4a4682f305ee53be0f1834aa47348e4615532ba78a0c0c30a86230ad615c416e932b0c46185416f94db244647140d28193210d53b62b582bd29de53d465794eca49b493461a54f58d5e185432a94f5057a45dc2b594eda9da3172a7ac91f0ad62e842dc85f929b60574073820927c62a0458894f3852e28b2a78d4e105ed42fe32290bea9df0af419b891f27c626f2a76cba1045228b27d9c5710ade3eca93dc1e524f553ae15082c4a9d30a8436754e797d2116c64154e5845231a2a71c1ad07f953860e682089f6705ec7d9522382ba0364311820903a2488aa6fc4f71719537619981f2a9b7498c61a54d38ad615c4995546d84e20a841a9834f28da41e2a67cf5122fd4986150863104e208a483c90510589326e633857519a5320607f92609873326c6408353187151ae2df85f6a7d309dc0c39350a55f03947ef4fd9877e3f628fdcde51bd209f469050779c263b9c2948ef29f4300641a18fa1056641dc132905d02ea0cbc8fd85bf211619248f251719cce45c476451fba38e09228b8c3511c253c963258f528033006483b83431f4209947e0824889cb4e64313439b89ca0e6c44694cf00aa013c355863508421514957867a89cb013c02a94cf07362234272842f0841139644d839b111a533c02a804f1102139444f84210aa21514779839b111a) (ReplayFast.packedGroup 6 0x188c08f810901d606cc6365145a58a048a813c35d071531b608f805900b60b7c20984111906337c091835d25892ece06880d318da2ecc8138c86a0b306cc084502799160fdc8a55015a28a4ae27f7c3a31ebd3e1e1d38f5e9a1f036c9464cffa5ce1b12671cc7105de301a66cc0ef0d95327630a8b430d5e193a2cdc63128890b7e16f859b19392ece06880cb176530360a5813d1819327616f8cd9193931c6026804b18e1336616f8cd922be2ed266dc025026202fa650cca119bd336603e922c99ab07f4359870699a73ffc9334cd181a64962667ccff24ca3382666c6210c46072c0e28108998f072c9a64cb38ba6416263ec17118f932762e08c9d083932c609d947a8dc71c843714cad874a4c3a650ccf708e6303a231c44708c5327e36d932e993b15ac90a4c839a06337c23a8c0e98f30d0408c4c6f8c5231e262fc1512555316e02880ff0121029e8c480a698af0ee462b4c3b82461bec3c384aa983f032c9594c058c422fb6028805509292f56079812297770efc25c4aef81ee49ea16fc2df19a503e602780f88e3715b42b794ba85bf0b7c5f681b519650b7e16f871b193a096c12b901485bf2bbc38d8c9d028a0b7c60280ed17aa044464f8bba97ab1c6c64e856b0ae20af466c4bbb80921c6c64e8145006e338a16fc71b193a2eec37682df18be49fc62d8c1e812315c42b7803d01210b7e38d8c9d028a2eec376810b0c4618548ad82bd05be04440778fef183d2eee5778c9f15de333c5dd871b193a051401b8f5f009631bc5ea807d1f0d2f5601b8aef199e2eec38d8c9d028a3d7c0238bd5009a33343b68c570832334466a852508552eee1cf83af0746343c6684aef8e3632740a2810b0c4618546588c1f01de2bbc15e82e10222534c3738c830db62eec5ea856b26163d446374bbb8e36042c311861515de0b84a698c83193a15ac2b880dd06a60d3461d8cdb198e07442ab820900f208ca577c71b193a2bbc6568c3a95df1c6c64e81450ada15c45dd8aef243631ba5ddd15b18be32c460f80ef0e3632740a2902702221bb436b8c8319422eec13e9158a2b715ac2b88236a2b3021406680a6a04f1c6c64e856b0ae23366160823718bd32c6658916b187532c638d8c9d195b0d4c658471b8e36316e7f78cb28e371c6c7fb8c1f18b62eec66c8c83195a47aa66cc0cd22b6493a656cc1f18b62eec656871b1fee49448ad8cb1990617cc66d4c5b983e03bc658871b0dd2328461d814302220af46578c5f18b6409c12c8cd898b732b402d8cd918b60e9c8ba8ccd0dee1b84208848917a9409e81391671905409e61d8143183e00dc06886c90dbe409c5ea926705160a3463782eb198d409e01b8c3b02860344364870b195a104c66a81fd0a4e487a656d0271906099463780370096093c6568c3b199e456490fccd10c9a336a656d02719061c6c64f8ff7195a456c9278c1f22d70664669515b8ad615c413e915aa04f409c8b58bd522ce2eec041826518de327c0259247006e050ca698c5f049a49128f5d2af1875323e0778c8ea35717042dc81b707fa452a7f7c1a319a5327e66780c9019e034c5ea8bbb193e30ea132c2651f0d1c6e3798fef0e3545de29d84b8a2eb30142b6856f073e33641d38ccd073a413623387baa04f30ec65981af19a53dbe0e582088e3731bc38d8f6f05da409c66c8253209a08f4106925d18bd4136663869d067e0462813c2ed198e1c6c2b58571204e3364826820d22b745d462f504da37a08fc5ea858f08323332813c25319b1405662f94d319053dbe3798f6e9fdf0bbc7b7d255180932c6025804918de0bbc6024aefa9a6336462f820d04a20bf42b6856f0c2a2bbc03e865519620bfc39c86f10e3208fc2c78ccd073a315c2338125180902e605c91ab0dbd316e1cf8c5b074e343e62b8ccc99630af48bb8cb118bd338e37692471ebd32c665982c1034e2fb2656cbbb194306ac6594c9f8b8216e4a71914a991f050c0884c7d82e63dfa63dc6310c5a28a2636c0c501a22f42635ccb11931318ea5a905281f300fc2b8856f012e03e40184c2d987a30b42c78c4e985730ac6874c618ae215ac1194c5b875a0ecc6684c598862525a61ccccd0aea3182618c57518ca116c5f24c2b98f6163c6714bf9a472313a3f6d4e719111eb62e18623299d0b260e88f46831344a4a1b93328233046430a86a90ca20b2408c86150d5216e433e8333060e046435485b90bea06242b5861520c203a47ee87ad06060bf414c87ed2446227493088748fdb21e4930889e8f5b0464354883d1082488a164c1190d52246208cc7ad059204640d98d0682331fb43d681190ad60c14183930922ce2ed62dc85f88fdb1eb401e8119059216e45fc8cd922ce17dc2fc864d01c633fc22d88d10fd922de5db8cb307ce32d23d6c2c902321eb4181833719811eb608c82c90b86188c45b806b00c62ed497b832d065e0bb461587ad023130ae031806b0c42188c30d861501b642340da8d06923716e42fa48b7976a04647ef87ad859215ac92e83030f5a29f4a728a348f5b0b2414d8c8e86b32eac617827d185504663d6811929b60d640db921c86b30d6431186150f5a046463182e129b60cdc5da88b7123630bc62c8be9069e0b0461c834312c92ed641e93e31275246e1a994ab185504661648cc122fe0d6492d86230c2a246c19b94a505c2)))) (q (q (q (ReplayFast.packedGroup 6 0x10470b403f8d561774571403d8c6a1aac85440339ffa07f200dc2a122f9005600a801b0e5a0cfc030826f0bd60a6c40f94190fca3d94149886f27723f0c80f803f007a00cc02080430d5238646c38e591a5632443e0825704fe030c04181451e120f8c05486d50dd61c5c364811706de08aa40fc72d002a21bc320872d0bba1aa48f2903110d51cb6030801b05360cfc2f58015103e190439685dd0aee407c02086a923ca386411489068e5b24545d78595268608ec391872d2049207e00d8061067e0054a0c87e50fc21ca478b93430f7a29e45d7881b86661622030c061002a20dc2c4c5dd0c6a1622030c015106e0cd440e85dd00360cfc35491e5106a3e3c3f08f170f7a0ccc40f401b802a214400d80610e93177431c85898d5219f2030c01510a20cd400dc01510a215dc42780430036212c3548e9906e23fc4424401b802a21441998843002a21442bb884f103608a442282a10d863cf431a86a90fa500661a08588802f190c41340158086424c3a4884b0e92209400a8749111e231413785eb00321d2432d90531f121f5c80e939107c63c4442d40158e92005479a884b104a23146598882802b018400b8015003618fa447c62d10b5217632184fb21c9006600c87491049162613994bc80331d2400c863911421624462862910960a6c19f8f6722ae220c17e82ad294900662eb87491096216c2f5826f0c5a0cfc39f90b121ae220c3e786431dfe006445e482789f61a2a3a4c7492062448c3eb87cf0e523cf48218827108a210c999881a904f410c2f5882710b309cc34648278086424c44788592686207a3a4c03d0086424c81891230f9e3bfc3a4884f10864fdc424881197be206a3a4d0310e92506400c864310b91d26021909300325064321874911b2228c5ef8826803300643209418803300647e088109047177c4114bdf86e22efa5ebc48709712f4635494b08b13010402185e30b112f1e7eb8690906317744184bc389f252bc8524bbf9e3640647884bbd8c5e43225dcc6291f9d2ece11d8594975f010c849890a9753012465845858bb616125d3c04921592e962b290009747068c78e4b77a0d6384253cc88f0aee225a456c62f213d20c635494868fdb511c8944749807a010c9fb469d8c720aac9cd45e186e23c422bbc63b0bc10fc63a4933286ff014c028862505f507160e285df038a36ec2ed857706fe36fc0258da3038a176c7a88da107e234641f388ad0aea37221bfc04b1b4607142ed8f511b420fc468c8dbb076e17c41bf8da51b9236dc13e857510610fc60238d47038a16fc60a8c1322960fc46e245779b6e129e1da837e838b36ec0238d47082217e40238d47009652346d140f98ba215da02cc059011e03e40e281b7186907160478c4681f301640d681ab19790166047805905be0dac34e80cd038a03e491a871b094e32146178c01191211cc64581a917d21fb407691a9014a27ea2a5c45b231d129e07c81c5059317cc83f40f981f21a7406680c3019e023c0608c3f17ae321c8bf88cf0c460b2417d41c58c4618542a5861b0ada0ee484784670d3a033c2538c0901f2033c0478c3f02ba030c5eb8059018208240e881c5024a332490b8c210de6046407980850dfe0cf40b4454b8d3a030c06784a717ae023c61f815d019a321c07c85c10836074c7e544a781f21a7406680c301820efc253854b17a210440ae86210412074c53c454b8d3a030c060854b22fd29e624c84b88a970efc2f98bdf0b72013c8158fd2894f1a7406680c3011e2f3461784130822023c4678c2d189e30f45fd82df06d618842b5856d1896126423a8b7729a648e207cc69d011e03e425385530a8a311a253c0cf011e30fc2aa8cf281f3188407c8503092503e634e808f01f229e42a58ba3094e2fec2a68c0e9747310c2a68cf68a970b7c1b585c10b7210142a6854b18a5129e29180cd011e016402d82df0ad615b45d18c2f187a233c1ae8473185a0e3c5918b770eb60dc43bf84a69747155c2a68d0894f303e434e80cf011e170461f8ce90a72106a07cc5230d3a030c067808f00b60b7c1b585c10b721c6c2008c3f18122f5c672841919da11bc1018a79184203e45f7845b193929e623782df0ad603cc809899b06e225ea4dac6f102451a765e2808f175606bc5db408f80b60b7c06580c51766023c5df8ba3119e2f2c5d88411177a0d742c7869d174e2ebc5d480f3136a29e41c78eef246d29e62088bbd08ce11d42398bc7178614ec1df91be936b023c065869d174e016c5df80c517462ecc4678bb1179610445de858f136a0b7c1ae804f01822e9453c847317860efc7e9917e975f0b7c2088bbd06ba03e42098ba5178e11d453cd2c30f751a76065808f17662efc5e580c51746233c5d88411177a163c4da804f19021a724dac2df0ad615b402089070aea2eba34ec08f01962ecc0628ba3119e2ec45df8bcb08222ef42c782df0ad615b4a698baf0aea1a740f189b48d3b170c311856b0ada2ee419781f3136a079434e8c7914f1023e04780d319a20b7c1b591ab196931b602c805b2289023e5d980c5011e17cc5ef408fa2b206840278c5b007a023c7bf80eb18da303a8acc08f009e00f47bf9159018245ac8ba915b017d45d60f180bea2d7188431181090366303a8adc08f009e00f47bf841303ee04c40f75159811e013c01e8f7f0c42) (ReplayFast.packedGroup 6 0x29fc84fc4f90fce449a33cc831213e42cc33c867709f21f9c84b874717ba537431a85f70bea4ed432784eb877e13aa859c589213d0c563078314a13f13e43f387d92166432434786910bfe168c2f5866d213d432627c87e72275430624d8476a16713e43f386910fce1f6427c85a320da44bc34750a9866613ca852c5eb213f3f0453350978bce52e2847c3c723da425a846c0a30375422e13093aca10f177435491e4a1034e7c7e287f30fb6180433740a7a54e020c053506b82360b82831c43924653cae79592a6a0a3024c0584245848a1652821c2630b2940de318822928da4984a75835128361cca371cc790dc608f2818c3cf2412036c77e841ca05713c405791b0852302cc1aa829105fa08ec17b902983c60bca6c2c65d28f10de61fa80ad06f1360e01a8039007600dc6c28d1507f2360a813c6af23e5408e19e8f770fc23c5c3e5c6bb0cde180c3e5501f81f64d9a80cc2fd0cad405e3b6842a8b370a842cd4d9584e20a8401a8039006e1b0c19e87450e861ca439a8287058e17fc98d4d3f806a00ec01b8d3f03623652809c2c720a20a1a63ec62b08924e9c3ba8765006a00ec2ea9140851b0a3463c4015802a31f27ecc0151fb1404600a92f68f5b00543d64fb3802a3eca802c01527a5400600a93229ffb005496c44e5802a13927f9c01521f5143600a850c9fe300549a04fef802a52427eec01522250de600a83789faf00549014f81802a3e027e9c01527313cfe00a8f3e9f9b00549a24fc7802a50ba7dcc01527b13ea600a934a9f2b00549aa4f89802a4f8a790c0151e413e0e00a93709eff00549a44f7b802a3e0a7b3c01520093d2e00a8fcc9e6f005497d4f35802a4c12797c0151fa53bee00a91fe9df3005477d4e7d802a47f20bdc01502f5061600a81849cef00548f74e5d802a3cda70bc015221d114600a84509c2300548454def802a42026e4c015211936fe00a90869b7700548314db7802a40426d2c0151fe51ede00a87b68f9300543e44da3802a3be26d0c0151f29351e00a8f7e8f8b00543e24d29802a3d2a018c015006101fe00a807e99ff064c67f4d219a5239741f38e569a33292c14d89ec99ff065c8994cf39a7609f47134ced802a0efc7e34cd38c5e4a9248ac04d122932b632e90e2986301346564c0998620b7a2e3c6591f1109ee2d3827a8b37174c2cd418d8b8e302204ec09d0319212e026884a904f4c9c4134cd18ae2531a664c3cf29451d462888750996718bc8bc4cb18ba2521264ec5d12165322631590fc990f17449ba4c8589f6438248fc13b123d32061d09026849b093496d4c79818a499a1b4c44f06d1144e28994d6860318e41804c538c7243ca625c639238930f631c91d285bb18e416e41c580920712309c6130c2a185c1654c2d82ae056432b4c218d42477a609c641287130262df90c0980318c4a214bef8c5a4c925f4c5db1e5d2ebe357933895c70d7c8b14a79a50214a47ff491f81da044248ac0d31fdd243e1f3881e921737f41a78e72920f1aec78b82a1234a169c18948e78c86516246cc015030247bc9a948a3802a18e4181833127c20c048e291c3222a04da2d9c5b50b66197422490e3287520660278055084220642908055009e0f6420e48199032013c02a842109ea3c7c45188031012239c46c881491cf19a444748d99ef23ed4462d3b5102522f644e81ba915718d47bd48a380aa013c1e7841c914343fc468489d80c6007405848978b7a1072447c8311029125630b84949107348470383e71c0521f619f87f490eb0194031820890df1f7c8ed8f0e90d71f543b990d0831b005413a818c90cf079c09b42e18c720b82359c0c50d661b9a42dc0d91e8d21560a992732329214624d8fa8909f11d4959484b874e1fea424c03519fd21160628cd290871b843af80b500160e2a41ec26905ae47e48d74837875200ec06981490d8920d601a80c30d7120ae0ac811d0c7246bc1de92df06c60b2a413c159077a12e432592d3059646bc22792de904b1a642904823809a129424e92cc903f032c95c47ed96be0a5c52e41898c6209c43f69037069a062240ec81d1c020d346f7481d86a639da408c3ab06e520360a0813f1cf91fee01c91488fef050409147f38e8e3f143c887db098a1fbe2d286708fa700543e944eb802a13aa3e9cfd30ca11d262ed91968b0b486c17b4577802a014480b40718c5640a49b04015a0620052030c5c90801010e0d18e6680831a947dc401580c20104421801510ea1a8c80f881d053639aa020c01500c221d44218041008601c443386a3203e207414d948e80e30104021858480df0cec99a406d868a408a035c2a1251248ec162406180c20054021909300d6247c428890b254220dc14b8345112d01ae0219093002a01b4035806f00e21d2442a8fdd0aee20f23a4c04321264bf427a87490fa6231487f88e70a2e20323e9c7490fa6204442547d38d464bf427a92a10fa6209487f940110551f4e14b8bdf068a220a3a4c6a32056177c95080432126208c42488ab052e0d1443e472da66608a479e87d28e2f165435192a105d619422bbc62d272501862c483350666018434f83490fee15dc3fd87f30fde0a5c406427f8c62446a030c0150aee243c41e827f00c208a43a4887484ff005441e8577121e215419a833310ea0a5c44e4061802a215441e829b203e)) (q (ReplayFast.packedGroup 6 0xb0c09c8143006e18742918cef01a614ac67e8d05077232fc0db81a31792309c4da86d50972055468581c5221126d6487879b260e335a161c1390c3a119c4da8cef0a5633f46828487182a32fc0768143036e068c5e48c27010a048c8c2914f0de60b0c7fb86e9121e1e6c7918112936b119c33286610a46149c2948ceb19ce121c605912b0de63fdc65b81b703462f0461184f301964b4209cc61d0b7631542918c41188a312409c89b5019e2eb40db8c36942f289c50b4139877204e45f18bd717f92f8e09f864d186526d61dc89b517fa121c0aa84b8936b33e41dc8c411a1a26d41d88c50936b01248268be30366067c25c8bad1832119c8d980f31369413602480370d723e66378904d097134360248cf918821994330815917c600dc2798c5107c20ec47f24ceb8a5233aa67cc64d18a2097c6194bd9806e00d45fb81b3179118762e2841a8b77187468685c50a4616ec2928bd902ba3e625ecccf9035e32ea2ddc61d0a4616ec8d48cfd17b234122ddcd050cca17142dd866109e606b420051a982ba4af27ccd4cd097134a61f084f299eb16ec2fc461d8b8a106c1c8841f0c3a33d430f8d288c3b18740a8815d092533d62e28cf49a53074406c8f731a523e625ecc1af17b1343665b81af19d533d620f85232495315667a8c550a523432804c3a92011469e1dc84b8989b16e42e08400988b31342928c44880f4cbc2038c80a32f033c35c86db254d0b4631c82d10c4d38e671c824f1c8907360e691f0a31f05547fe510984be4efa2add10900610a2e1598e1081731124112400f851602e2004d00d08b60024007855aa3133b9c6a083e71da933ce6798e4e8b6316a42d8517d8b2607ca6acc0c51ab11a6e284869aa2f309c42eb93db062540ce2579032a2eb1a8c2864f138c5a3c4a39fc2710e7d45ae14282958ad20a528b1c5d7297d456e32184fb0d1d3f660278fd8a2b30ecc12f92cea29b03cc1d787b0a293097c01b8145234d45162e0841ca27713cc22b935d03660d8c200512f81fe4d3a895c0ed246d449e23980ed095140d60ae84b891cf0a8431688e69f2b08a483c9035222d3cce27e87de98f71a146bd8c7b14293ba653084fd14d535ee6bd84f909f628226bdca1d09ee284a68bc0db00fd28064cb8a011365344e6bd8d1701a6344a6bdc0cf019635ea771c7970a5d129e253937b07091a5e34b84f521e539b624d93e69a4b18bc79993788433086411b472d85421cb263dc4fd141528ae2de8a29809e01542114a27944e13e427d8aaa944f2adc27e8aac942f2b1455f84f7156928363178633158d2806a1589a28e971d2c77447a383a6225a13fc27f0f463c424f9c5750a3d278e13e8d3293ab08a487e47ed9552281c3f68ae6932f265c4d584f71341265e27d84f9132d272629485271dc524d601d8039006a3492455c575075a45b242cc5a50c0212fa28fc93510b2278c1a1851e9147179427888aa9067387c73682c11b15147e28f885913c627cc51488330c5a228c4ea451f93e628a44198a0d10b2278c15989c9142e147c8938a2a9393138c0c08da3065d21664f98a29140218ac28f8a2b067a19bc3e789c90bd6216250fd1a31ea2444a506c9f31452287c5138a0d13c5289e4f98a290a3e28ac41988a313aa31ec7ca4a0d8a3e28ac19e912b141a44bc28f8a2b1f1e3f0451349f3903627cc4f1451fa5fa147c49a51358c720c0c328431784e60d0418b512ba25644be3f086bb22462802895c4fb0c8652a44e4511b85420c4a4f9c83113e613bc50f49f38d52426450b8935069228ac41884f9295e13c450087df13e540161ee90049f2b446c50f8f95142e449e7868a0d1f4224d27cac8331f2a24d288dc833126a3e841a18a0d23ea285c88ac5151fad0d161a292a0a00f18d434f9006a2270aac18182e083130a840c441838576060c194510184420bf416e50fd88920f1c1b8911712e642743d285250ece0fa284ec371213a445a86cc63305421832008c011047d428e44b85faa11f0bf41704e178baa47548504c3b8bce408a5bec2a117492ac627d84fd1709283e5c28fbf166926761698230929b0d8c1c047b1828230ea3cdc0cf25711b6634f92868b5316b42d4943c8ab74aec1f386d8852303cc0b542238ad618dc313403d8c86190401e8fa10446503c5be42258cf213e486c42238c82190c01e8fa1068643f415985ff141e42c43eb87cf0fb63d9477f86c1044629942f5879b05361a440fb82912881088e0ba803d8c82156c4dd803d129a17ac321899d102643f430285ff0cb63ee449b8ab10bae42c4137879b05364e443eb87cf0f62032c04487291eca0a048128fc3044a088c11f871d2485156e320803d0c86267440982b30c6a0ccc70b403d8c8243f40c089a71322156c4dd83330079156e320899102c6190c4ce85ff0c0e423c64489830fc219bc87d87cf135e1e24a5684af09da131427a83c3085e156c88090a2807b18d401e90ed135e260c887c67909f2505287ec6430c8243f47d0833f14c943f6320833f12992ac65588960a1f713e433c868f0d221e4489a4ab19f422ac2879d12b1be5438e15582dc8173093c05c50e182b24af2864c4852167073c9a64fff81863ffc8c3509f8682453253fc6370ca119e633c87e70fb213e478a4679a13e29fc33c87e709f244ec5334a7f8cf213e43f390971f82) (ReplayFast.packedGroup 6 0xdc42e88d2507aa117c1888d850ee90da624d91db09e62be41b4862b22461f543e787731dfe36a419e94a71f1e117c1b590931f822cb41b88b889b533f040f98641283228f21b4c4f315f212cc2588afb165e0cf47e08b8f1f1e1f9c35f8da90bb64fac5c5833706d20dc431c8ed50bda40ea6d4c8eb093617dc2fc864d084a10e4298807f1b5236f43a44da9965e4fac5c583711cae0d4c73c4af989f22be433590ff0fc236e487d4af989f212c424d8af9067a19e435f851b19eb14bc7798e650c9a0d4c73f4af995f2424c28d81351b310c2627c8449067a52bc33c90fb097e1afc3bb87e10b6a0f0c2968f17084a0c4ca4b86031fd10b3624d82cd173a2e1c31591db08924712166c4b30962476c1848749212636f49c4802300fe10e43a48dbd096233d41664309893612c4259830923b613cc326864727d634fc1b4903b084a36a45c88b31171a448c1b887d91cae39e435f9494a077146c67a85f9262616f45158337017a106c79a903a9b5311242128439214e18ac89187d70faa1f643b287730d7e117c2308531021607dc0fd81f9211a22ec03f824b1b5142362ea908c9b53042c89187d70eca119c19b82bd229e36a428f8b390bae423658793b102c642326d4ccd306de22e4363873d05fe04d46d450a788922e8459f862f078e0dc42e890a6a3b7177ca0851d59e7a474e19d9462861312cc258851b23a617dc515833700fe18e41848650a3a7418c2de9002a38b2cdc2ea866d0faa1dcc22f836b06e2424c5cb50e9861201fa76bc39528e5365686e879699e33c6487d4511889a05dc2888f7d29b2401419b4c4f8a5e1afc33c4c2b8fc243ea614cf19213d29fe7f586370bb60b349378a7e982f173c28f4c138bb20f1c2248c1295f32bec27c8af915f52e8e5d18f1e9797261c5ef89b8859b1d2431b9093059a43a2484c4f912122f2c3cb86010bfe43725e5ced7121313e4296488b85be0dac9238c4f19e22f2c61492d5182d09962b5856d0c2a0994275805518562422430d37d037520be480888b105e36544304ce7809e339a8dfc3cf292d46ce0ae8fcaa3633c7427951ab889a3cb28ced49709e5099630a82650ca145160458a78a21314a40fe4d618f76210c37b4ba3974613ca000c8690d92000435c86df0eb602d46408d60a1770fe495f4fc781e648da0bfc17f1f8d413683a89bca09302148c24a7981a629e2415d327105538ce0a19048994714fc6514835808e20d23a6c33f0e9931466288e328c3b050c30e499d8d5e40b21ebc26913390da61eb8368822b00dc08a484981962122824c0cb27553d2e2e48f4aa02b190486d4f378842395420f80551e6d3e1e3208f38987b30f419b4f6f92fa261c27c897e996f013465b4f5b8ce218ac9a34e978a361084740c48703d939ee90a92df1b7b08bc19b4d99a1ce4afc24c4bad9b32453c6de481d903a2eb272ac421207638ce2e0841e9c5f146c210429181160a4270ed0b9066d379e06790149b93172410f8da098f731ec6bd8a249b730cfc19e8a3696d32da472a94df172d367e2b7856d0b822b526c4c175030214826bbc1431b11254e4b2892712c6254c8b1893c9ab3037485d467d8c6a19f269cc0c901aa354a693c0cb0151347e74b83e71a7134363838d0d066d346e1df83fa9a2f057c25c4d15818a032c68844d589aa4d6222bc36308ad3436186904899fb33f47354d0b8c2a188c3108dc89a0b0cdc0de4cfd9c6e163c72d4cf9815e08040df400f818e003a677c65101f60b2a33fc6350cfd33ae07087d2986f38bc61b8d9899cf036c3e942cd859a435266cc3d9079e13ca66bc1d9251501862df8060997f13342794cb7809236e2655c5b90b820ff22add20b0306156a60cc6230c423062651c15d255131561338bf098a348a48a24c499eba0bda622c267233a3d741794c41842e08da0c8d299252e064261bc2c11cf530ce0a18cd89847009c6114bd7986603445eb4c3397ae03540668d1e984f00dc01c80351a292fe6014938086b32fe41ac851e97fb2ff412b825f1c65308e0158190983304246a3439d883e10841eb839c8ea7034c6ac40ab875a15d43a980aa982b027c0184219843208dc2b88626981700a41ce4bfd9c3a09647404bf780a6098c03f49c981b205447b747538ea61b523a5c9c90e951d4e3a9837697e3013c68b4be39b9634ac4878e5897b318e4184865497af2f5c06580d31a4d2f5e68d80cf1bcd2f2606292b29783013c06b807e975b39146f5834f1ca5198e0a18662944f01541da807e89b3077c26c40ab84fa02aa4dac27d0a3d20de13e89f2822f050c7ad81168cc7051c09d8d9e8c3b04f40a58d768b8b01347c345bba59204da1b9c6e9106d0b0e2ef9482838b050c04a8cd90dda001c3ab83728273199433085230c3a04e416181c50a4e14a46758ce717e206cc0cf83b902b213cc25c8bc118460f842338487103e302c36a80f30dea48da0e2c2c3027218742dd8c550cca19842918cef17ee034c2958cfd1a0a0ee40ac819f17b206cc61384f309722f2432683e1090e342c655881f038a052488486d4858704e42dd8c5505861714677852b0c9a33f22e2c5270a52193467342c382720b0c655852919450b0e09c85bb0cca198c2e28523058626d42948ceb1402107c05d8cb7036e068c085861f0cce19840dc8cf5053a0cdc13382e0936b))) (q (q (ReplayFast.packedGroup 6 0x199c22483230c56448c3ea87cf0ee63bfc22f836b21263f044d789ad1f6a0dc427a92f512fd0c8e00089b106433e840b842b9a76619ac2d687e10d2105c600082cd064205c431a86a90bba0ae20b8c17108fa30f41908001131a00040b884f50642120c2c989b312de0cf41918b85142a2e0c3159044864726c480a89ae8643146c0b841739f8a4bba0b8c001059a05c431a86a90bba05cc15cc80b09d617d20b9c1711062068c16681af096218d43548ce7026a07b20b8c00102e2202c00092fd02e212c425982cd13660cdc31c82b90be617bc28891bf28e60da484a417180024bf4166817316b62d5456f8b59067a27fc39f85e702e22d5a0b9c2cd064217cc0b982b1809e01542104173859a000497e832102e21f742f9864d0532126c2338337057a05cc191833d08ca18aca5391230faa1f3c3ed87731dfe1b042308f8f06ae0d540858143144223dc15881351759119600082cd0642126c97e864d02e20cdc0b98323067a0af43ee85ef0be60a645c28a231732112413885e71f1e1d3c3f287e106aa1ea49cb81350b22059423291b518210c8e83e8af5160607cc4f084490c56448c2eb85670c821f547c987bf06720a7c7b94173970e2e7451284490bae3d6c09a82ab0b0a042c9d782e082e312c482185950b264ed48008399064605c40b989d5848e00c23eec2cd064217bc2f98647096212cc0d781a309e646fc74b947306d33b5c73d8bf0864712cc25890430b262fc47404321859a000497e8fc1057223fc482839b11f20c7e3208c3a85733fac25883370c72339c2758f368003000419987dc80031f741888ba3059a27543ee91b30cce000432385f30bde0da440c82b9063e0cc4333901f09624ba4881909303763e2c191832102f2172c72a948d1b910ae67a982b9057636a21b4c7dd0002191c854831f8cce4c047d8831f1c21000616689d50fba46cc33384b105663e9c854800120ba42347ee907701d23cba000c3690fba27547d390a9096229fc9f58d3f06620b347c58fc1056646cc333846706720c748268f6f090a120c79282f71b8e3b746ef8e131daa2ff4a46813d01e60e841ae8c6d000141364c78991208e264a7b7cef3209a13e47b78d25934a256c5ef893086d31f7419884b113aa3e9c53f849b132a0da4692508d890a3c9417a4fdd9c263a0c1a78ec893ab3e843ee49099dba470472147dd97461f7441884e913aa1f7448484b10c6a1aa42ee83352172479453f8fdd211a0cf44c590fb12ae5304496508d9fba0cf484689a512621cb44ad508d867a443c87d892b298225527eec1f30bce19044b48967048625b24eac7dd121212c424d86a9066a275485c8a7f12ee0da45c68a1d14e20a5c55f4909859a1f7441881af096218d43548ce720c20a740d180e91d2d1f767ee91eb066e1a74184d0a709360c2448487ef0fb9242689187d50ee618ac4b68449211a242422f85df084a4662184c99312ea26a484685df061147ae7ee91eb132a0cdc31c939b053e26f489187cf1e7a25dc8e98950a3d7126c4ca8337137a0d2c4d591230faa1dcc315844908be118450fc36b0216424c50f48c1873623043f788cca3bf458c52b51c591d6443c7d888b2a3330dac8df4fdd859a0cdc31c91350c9a17cc2f7851b02723cdc02784658a3618e479b948d017a0abc7fa42b18c56448c3ea877308ca1f5c39485d704e2507ca2682850502183c12b900908bd0abe15782b104f23f723e9c7d300ce0a727f4c06700c60a72166c2cd17471a8c9434311a3322e8a166c2cd21320c4257cc33d067e24fa288c96f136225fc2ea801912910c4616691db17450b3616683110a222be41998b299316263427c89931f82476c4c88b2912f12be61888333059a0c442888af91f0f26a489187cf1dfe3f044d3864128e12be616683110a22260c224849b136218ac89191db0faa25fc3b9845f06d60dc484989ac930713e47e091db15f21cc487f864113052be64dd8af9130914464ca83331f0d0c461668fe9062214444c690a7931625a43f7899286230b347f48511214e268c32d84b30962126c8ed8310a14f429c3eec9a912da448c7e0833d0f9e1f744d350a7a3b6423627c8449211a1fbc87f8966a11b25d45e189849fd30b344ca85111fd10da61b489871be626e21b4ca0d1ede259449d8369137140ee27888309fd30b347c3c9b31356126c22489bd0c56448c3ea877308be0dac84991db1372334c4c348598ce221643374e7f8c5a2a8a166cfa1059936f69bf841a9b530c7c7ee4d2597222cc450e8abf17be2e3267ac6331e452be62f38f8693ab1aa4418833509e229fc3f642cd859a144635485dd0bed0da62ec89d4859b0b34288836915f22b7c5ac8b6396aa2cce00c8a5895f32be459987ef23b62c5452b85d500311fbea53833d09f243eca5787e1097e1aec3f74b3395ba13e47e091db03e62b2c594cf791f692be624d8ae516a20cf427c851b23b619e427986bf19e90da65a98b6515ce3f048ed8b63163e159c2ea91390fae281c1388d850bd22972166c51120e612cc258849b059a0da48ed831116522e1457a85d50c563f0419e8f9317050c4622483110c56448c3ea87cf0ee63bfc22f836b21262be419e8f8f1f822cca57cd3f115a10c4659a8b0311fe3f045cc85670bce19041888b950e92176c6de85f9087201fa188c4490c5e) (ReplayFast.packedGroup 6 0x1774356867a8f930cf486c47c385560b82253c361094d08163c184aa82c3529c19e87f30f863da418a412b8d5e09142fa8f670f920c1c0958205185a058270ad3f71dfa51ca18ac315272938361e5947c862f0d0418b4e09a6ca0bea0c5c18b240a3f5a703cead1b6611bc75b4de98e92147a6e9d0530cda175c28f447b823e11ea6e4c62b1cfd36c61c9859298530d0461487bc9b5302cc7e14d8983e20bb40f64d7d92163a4268acd151bf506163108184862f478c78c83169ab70f4c9364d239a460f9c71041858c46061426f4d3f8e36108a69ac5bd0be9347e68f8ea49a37185c32849b5936a391a68ace7106a63932681c61d0cc635f267ac25104b638da670cd1501863532654c13b232233d49d44c4d85be0dac62644dd9cee137226acded1afe0b046f24107820e1352646c26905f130ee13482308e9732343a58c3a991b1d2c70649b5a082387c4da8d2e98ef0eec9b44c6d81ce3d1a62cc5df0bf1312630c82f6987b16fc2fc4c3b9c2a14947044c23a6fa009c98b4c178c92054c9514c15a986393a608c0ef25da323a148c29123ee1222603c0db0bde026a5fccf7b1e9d2f6e23583a509552eb64b789b3136224cc8b18948846b0e141c1807d0469278e71189e31c912e0e7768dc708e63b725bec0f3230502267328e610a4e37a2043c089010e1e823b0c63923a10e363b0838c9653116c8934aa58c5618a43168aa494ff175c60b40938b96024ca4c4511997a1442527c303223a3d4484249838aca197c15093771e21246631a912c91ef197c5be48f5893a37ca3eec2ab0606512488e45118b1214420c6d215031914462888ff30fba513c28848c38bce23062eb94b29157293c8b189f08fbb1f744b788ab0fba144449989b313620cf49dd8163283e2632455c7dd12de13d43ee89b1126626cc4cc833d1f4a1f84454cf170d7645e241ac30b21d11f763ee880f9d5237e42958ea08fbb37e475985f31c960d4c21a84391b7639ba3cbc6170c9d10fe21f87970a4e14a476f443f9c16383c2928e06887710fc21d807e8f7f011c3d4c25911551e5e772852b1dd51d4e7098eed0a4e3bca387c25d1ebd16c69db93c51891144628885b10f2e3aa43d48eb31bf2052c3338d89037e1d048a58ea10ea61c3a3d4ceaf1f362802387c3af0e1e10aa3cbc5b10a22199c7548df9029614ac2938ea11d663abc2f985ed0826392c758866b1ab609741d98d35254e1b6c41a47418bda19ae07190508b630f842d88ea91bf2052c21893c31d4116c67548df90a5610c4750459184421d222c2d0a10f2219e2288c5111d663aa46fc852b0a4e3a8475785f30a42103c2098e4b1d36356c1a88e8b03c2079c6e9925f1b6114760628cd48a234f1428e8aeb160a2c0c5438af50a22190c22590ea8a3b37e428e8b7315862e74321801b14e9147628e8ac50c5a19bc3e78f3d2825147619e851d142e2fbc774451d9d163abc3a0852103ce07a46d894031ab514465748b0488fb14a47634465886250cc82d4421858209f44e743db89f211242d843698bda172a191cc2317f203fc60a4321877e17e2184d4732296108a0b8c3bd1a35046616f83ad07423382000c0010c4205c4a64850f023220c4000862102e2532427a81190ad6126c2788309100620244028df3101d0c2600081710c42146ca644265918623d41b888a882e3046441881190cee000430a84b108ca246208cc1190962000491682df0b8215ac2dc8171118623d41b88c59115105c608c84b1000248b42dc817104ca0c2432683210bf2472c90e432185be00ec2b594d3236617cc9238d07194a2ff46238c9b0292023c479916c861300040b88d0884cb00040b882df08ce0054132864d184a341c65283ad04be0c2424283da86130b7c01d8059181e01242884265800205c47d9832309060da20b8c1a31e3a108208cc0010b8205c400082df007612c491685c10c42186c2b585b90ada15c430a82650662086419083090c9a1a8c08c91b30be646746338c4717fa341c652921b011e052463b804b1155119667384eb18a1046600081191652260c7c3432180023e24132430988fa09948548fb106410996000826508ca1a8c184811888fb342400044658002108468442658a3a00042338465090a120c132864d08fa496c603805905be00ec00a8c0f19be341c6528c250742097c288c13f01e642b223ec46509ea000408c84b1245a17042dc856d09364674212852d0f321e5c78b8eff080f3ed4a1181f284cb00041328d088647000416f86150962119c00a832319ce13ac5ed8ce9184a101c66f426580020464258922d0b8216e40d781a3233a0c84a2883391232185432882fd053223048e2915704c91196000811905be00ec25885c10c4212cc23394c9002a0da4326842120c601fc12583db00b212642328bf729a631dc6338d07194a303c025813f115511962dc85f91a06309465284f9181e104409f946917b50f6e62b813307b6351a210c001096248b427981b727ed0da6000862129920b7c30a84b106420c8c67384eb19d62f6c67492ad17890c8e48c8000864312c4000922d0b8216e430a919d09d617da188cc8d06a632a20b8c50f23550006000909900020c440b842cd958a2cdc5ef8b9682e3000434e8336800305c41998001064226340b8834500020c844d1849b00020c844d982cd02e2)) (q (ReplayFast.packedGroup 6 0x45fa022c115011e17cc08a805f05be0dac0228cab1f0501161648157022a017c00482df06d617042dc840129a602b40d08c57183a30d45f58c9918ba330465a8ded008a031a164c05f0b120b2427981150c46185431085710ade05ec26f805f0f5a023c0ab86a322fe0b540f3834a85ab31ac61a42c98012023c25785510a7a367a056c0ad034230620b6c5452361055e004805f0233193466141158012023c02f864d29b5023e661805f8ada15bc004800113ca045408c81570be6193404781b1008a534c02f819d02d909967b0929d234505b616f8c4719d232945fe8bc5184a05241f38848811f017c2b6856f001200044f28157008a534c16f803b022a19346238c671aee341c04787a882af002408a864d00be487208acd0900bf06d402f4001895e000202fc61500be055c08a85f30ca104560b686a30012055c2a28001022a46b4630411582da19dc00481570a8a170431081151e5a06dc0d1800100be0b7c1b585c30c4615ac1708359066e0cbc1888a01145234fc05e8ea2822b00240ab8545000206dc0d183bf0a8a104c08a416d80be324a0abc05f176a185432880090a8e00048d6915f18a1045630d84b929a2055468540c786e649fa02fc00900be15141df80918002345a02fc00900b3193448d4045919e31c2004c59f001201140ce805f1979011602f8091037e017c02280092482055c16a8f61023a48d4075871b19c631d45f3805919ee319c6838c0f19be1fec37b91828123017c6c7800880bf002402281b50366490483f85f3015501160048045033a32f4004819f008b0024022805f246206fc16a8f6117ce0b7c6238ce9184a1c4c5e2405f8012017c0da924c80bf011400481b5060630fa022c05f008a311a02fc3a90012490462182df007615ac0478045246233dc6338d07029609642ba88f3259501160d9800980be011404881c124ba0024022805f0122316c91a871b18ea2ea2048c831063a222a02fc09100be17cc0044091812201140d082df06d615ac92e83588123017c3548090815731fc16f856b176e317441b8cc08123017c00485f3188601140d1925d034231fc04780910b8215c42b784f3197e28a40bd409187c20b7c65c8beb176e3174660845b0155017e02281a31985011602281bd008a342400485f3188e01142b883d7011e0b7c1b5856b19ee2fd46128c8b1a0e0eac22d80ef18d2326c4638500808b01142c480450c2a19dc32740458012310c02281b907ee13cc16486230c2a188426f800900be023c20980c7185d017e92e8bf305be00ec8a58c5d17a61efc660404580120b240db800917e6310c02f91db036e1884311861509e6011426f405f811e30bc0668baa808b222c16f803b06d60cc40488caf00a201140298055180a22fc8178c75199e017c8b6890d071a30e2048c5c30c460cbc176861b0826342a004cc4305be0dac1d48009195648c408a8ea505be15ac132809101d6303467b41159ae6002608a8c430012340467d84cd249a0b7c1b585c10b723a6a004c11502da0684004416d834604565d8924d176234045da8c4305be0dac2e085b90cee467425d81b7022a05b4445c303066d05b62e1862305da0cba08ad4d3119e40bc1d48bf305be00ec02c8bff11161b1437f816d066e0af43d4916d18ca2f9460d8c09022905b602c94d305be00ec18687a902da306a5d8cbfb176a0ea45f982df0076534c0db8c7317c2233c5d8902f1f55236e65088bf85be15ac45288bf06e2236a6c7c1b11979344e16a945299cb07b44034cdd81c602c263accdd05bd310e357907e987f3d845f382df06d630d445b8bb70da63072004c3a905be32e465a8bb700122faa606d00d17e92ea602c82df06d633045f58c5d1806363c12c8ba897f70b7c65c8beb247e30725f3cc0d17f52f861d482df188630fc5f38be087530b7c1d483ab19c90c763119011063a41725f9cbf324ad31ce16f808f1a26310c61f8be780122eaa5d8c2df176231d4639800917cd3a9616f8cf719d22fd40048bc49d47078c60c4bcd87520022063c0c717993a6e33b919c97f7310c0a08bfa97ff012c0248bfe98d3097412a925d18d13a562ee91e89ca3079c9a64e399b72294c19d8ad89c573b042958ec49c5333d471c4e099c120bd266ec3a107563372712cf75215608c4017837c8ab73a5c32741878ab6061c0184e1b84a617126fdc4af224119f631a867d0002194a6face291ca209f469e45fb8b7e17ea6f6c25f04b2386a6bfc03b007238aa6bbcd7f029235da6bfcded028a35fa5bbd1fb16ee147a69bc52b1be127ce75a8e251d2a34dc4f946639d5637d46fd461d8c3a198a084c2bb02113a5e30b84929ae70b7c5fa8c25247e33da681c3af07463b62331c6631a0605046b94e7f9d2e39fc77083ad1d9d3a5e1d783a907623b4a73fc3ab07663b426fbc3af084e3f9c73f44b3896612c403f4d458092011c6a24d799d2e35e40a38df69d2f052c0a18d8c9d0314ac8a64e7f875e12aa6fac5270a4a37d273dc347254135d60a38d7488d311a49e34e778452174c1434e719e0230b2737cf172235398686e8ee29bf73a8c2958dfa9cab0d040b9946283170d0c0c5437b8c6e0dea726c1cf0396107a725c33f23c63d8c8124e238ace17a46c249d58b2616541cb89d49c43175c70fc29b04de0a02616c33f1f5d1fce19f8a6e8cf7) (ReplayFast.packedGroup 6 0x13eca5487e30fc21dec7c2883109f621ec43f86430cb613a45658acf088e18cc7ce911907b612fc04680f305463832467c685067e38e41998f9b128122963579093044641ec1b19388852725ec48c8b27052622945e88b24914b19a452588a5067e5284156833104da27b468c85d71086233a149c91b11b6229446d8b25152225ec4f68f1b0f9e3bfc3eb8f6526ae292c68c826d067e50642f5803d17660a4a46dc97b281e236c56649358892243627c8e6091b70c344528d1914960cec1398589121a2c9c46d9289066a2a42486c6a9121922965668a4b164a229459085cf0032246e5938919a65225ea486c34912f522965928acd14962294593916313d9236e2f587451f8a3d943f48f8f05262ecc59148a5914a45d2467d123162522fe1a1911490871f6c36087d70e520a048808354824f049c6e246a789ee112c7ce849d22a211822b7c643207e13f42258f02888303244214407867e24921ebc6af080e11042fa85bf07ae0acc2b78657179e44321ebc6af080e11042fe850d0b2a44d47ae91f30b264afc334852309c615bc32b8e7f0ac22f3c7ef82ef066e523434c80c101c2351449a86a703d6067c6bc83d71c72347c68e92cb04b2389a353c4f50cd20cdc7488af90fda236c4d5456f880e1abc22085fd0bea091429984b5096e2fc498844418d5e151422184411b76195a203c6af080e12d435385330a8a12bc2b7839d01b6339ca4688bf03c636ec62447c79a7638cc6c845bda346422c88e456f880e14cc25a84af0a8a1abc2fe88cf0f8e0e742b780db0b7a02fc605841a8f8f0acc48681a30f8e098ca14490d8566140419748f38c721c4c3ee48cfa5fa0d2c1ce88bf81b6339ca468dbb0c320bca42ad0e704451ea65298a9d16724d0c4fc46a7880e151435785fc880f1a9c35788bf09ea138c276911f20f62a9420387a910aa2c7c7e78b490a0e265242ac4ed154a3c3428188548f532d4c5a78b150bce19042ea90e4880f447c83d8aa509ea13b43d48407119e236e87f93df13f22a745298b3904de4cf48a348cf89ea00f486d440789ea101c87f8a9d15b2294c59c82a11c725152203c66f0f9e3bfc79e84f5080d1ea688f907b09c613b441188ce8d4f1a9c21b87a8919f34944be48c79b42517401848bf886e158245bca57270a2d02445c1432595215658989fb29962952424c62d12ad20de22885c0904710dc7ea47bf983e34aa3d6c22900b11ea628485608013002460347a38012305a168c00905a1119600484648cd70024335436980120da23b0c0090ec11d06004920681270024049473f8012246238dc0090e810abe00482ae86470024191471380124a8a34ec00919dd16ee00485ba8cfb002482846778012407a314c00910a9189e00491948c47002434e44e580121392310c0092735186e004943e813f002404f46158012415a2e5c0092601170e00492f48b83002462945b98012467a2d5c0091e99105e00484168b53002494d42cb80120b2a2cfc00925a5162e00491ba8ae30024896456f8012162a04dc009013503ee00480fa8adb00247a9456b8012172a2a5c0090c4d151e2eb85d513f114f62f38b008a0316fc2fa44dfa832249226ec029005e0f743e2417f82fe137a0c3d20b030d10864cf84fd1351101615582f6880318b43148a9687df0cf44b643d79a5e362c7428e89179a3a1a1d5c5eb1ca90ea62f58e4a871b13747d143798c62260a1b9c62502fd0c7618e867c86b3028c67040a78186029a02fc13f00bd0c763558dfa8623154c8e542df87de31da023c047232d0b561d1882285931e8c290426581fa44ea0d2d087214900ce0a58032830b00dc804415780721ea208cc433206104561fc8378818f16ac2d440ad8c5e43f2055c5d70e7d017e12882fe80b318bc84e404581d20efc797401584e22ef2004c009008a32f2004c059002a0024000805f0aa6534202fc0590002011400a805500a201a400482df06d632ac81a88bf0a7e320a022c059002a0114326925a808b01146614059802a0154028800905be31d402c805f034a33dc66f8c0f16522fd202fc05905be0dac00a85c10b7210140288055180a236a02cc009035e06a400a805105be32e45f5854b1805005606380590c2a02b400a85f309d5005602f8009035200542b886231e9e15ac0d68237015502b62cf805f802a046400480590a9a31b40cc81a9035a02b202cc0c7002a002402c815d0c2a15240cc81a9035a313408a8fcb00be06142c480090a9213ca08ac009035a06a4311856b0ae204647a782370229016602c859e822b188c7a78c4d05be0dac63f8beb18ba2edc45b84211931016602c80c7802a32f202cc00902b6005430a907f0a9e06640d481ad189a01647e5805f030a023e2c484f280b300240d6801524ba02aa00ac009002a057400080590aa62eea02cc015000200240ae861500b219442aa81ab032e069c7a182091b3e017e30d805e80b3016400ac0090c2a023c32a907f02b6155c8e481ab002a069c056c5c10b8615c48348d471832397466681cf1a7d023e00481a7176a00240d782df06d632aca69856b035633dc6838ce9178a2fd464d83e708b62c6202fc1d3039e342a022c1af0013055c92d805f197a00240228157022a017c311819f036602b416e8c4b04ce36fc46780db0966099404740ad808a3d84047c11502ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397c1db800109720ef45f186e3836e399a1dbcb331bd600345ad8d52801b00346e580431c9d0c3e0ce8c1485a71eec6c3400d966637ac0068da7059f04f4053c0c52581003600680f71cce06d40d98d2b059e46bc67980a6859f003473381b51666420a11ec2cf0a95003611e8da71b0e03bc5998deb0286003406281d909120b4c36d81e705da1c1c734908303fa2d542938e5f1cc60edc0aa800109710b4e5998e53103a0a3c1778e36847b2ccc6f5808b018a490c5998deb04231bd43aa400d966637ac63c86df0dea00343aa8da6801b0034599821105de2072108c2f10019083e1d2803283e32d64727400d9c6e2ccc6f58c790dbe1c7437a824d1c321d546d3821103e20034077823d1b0e083c7144211966637ac63c86df0dea1d546d3871d049a38640a181491b0e3914107c2d71ec107c65998deb18f21b7437f808b0dbe1c7471b824d1c3205ac0b486f50eaa369c7fb86eb02c602cc107833903e213d440e834f182a0c3c1698f611b0e02549d484490c66399c16281b70e6634ac3c48fbf103d083e5998deb18f21b7c37a87551b4e1c7471b824d1ca60bb471486e3041e08447278b331bd631e436e86ff1fee022c0b48e67062606dc3a28d2b0e52207ca4e92508eab04f43aa4bb7904e39125dac46f0a4a45325d8cffb22552eae021908280eb01d40ec91ad082b000472741c587c20fdc1fc81b31cbe39647028d8701a610540e24075a03201d22e2c24b0b8a39aa03ace4500ea019c03e8dba9753066c6e54b7d8822396a5acc1b51ccd0ede6c3839f077e0eec1db8e631cb2381472d814706ba11ac1c5918d0eb912463298f050921076673381d916532ca46f54b4b84be17120ecc52316b2372c0d0819f1a56361c0ec8e331aa507660ec8b591b9607dc5a58da7012e459489b8d5920652d665ac8d8716c706d47274b5989da2d8c0ec861309de148c5ac921096c7032c0628d2b2296354a5accb591a5606dc7274b5983fa1c1c37e80ef057a042c0b181f7014602145be81b883b313bc5a58da70a4607640eb8dcb16b2361c0a180ef16c606dc69580cb010a48440fe82bd1a192df60b4830d066d2d8e5a58da703b22d6e0f18c1496b32d2c6d381d903c62d5e0da8c1483b307dc5a58da703b22d5c0da8b591cbe14d40f882ed21052d6621285fc96af354c0ec8dcb018a148c6c3814319a907665a58da70346076460a4b55828645125a5cb331cce2d2c72f85451cc614d4734846f1bd604f429187bf1b0e03b489586f10e0e07f402d87b08f7f067c0d987bf1b952d2e5a58e67036634ac5a58b331bd6034c09e8e670a4607f438387090de23fdc5ab92bb015239641f092bf1cb62d64734884f16a92d66733819f0a66372c5be8e6296af399c0428b55833e372a5a5cb331bd6034c09e85231b0e2d0e0fe8b418e0e1bc492a4a9181a6484c38392b30db611cc5488e5a9667399c594c1af1c9d2c962448d52952310645488d52964706c460a4b219f321c1a58bc0d3018a397c7ec8d5285d7094c1758e36962b0e8c589c4191cb52b7e1788e288c27325c0a58149027a050c7318e451b4e361c174c0f7269a0ba430984810a952b360d08e669547420c54cc2ed18292a5e64b80e307ea0eec33e85db26312a4669c848894b317743509434914b190c286c6bd27161f02234c50d08d201044b2450d88d21abc5218879152111a62868469114a296254ac7730faa19b2452c7490c6e409c3578feb114a418486a4a599486409c3578a5911762a4252cca430c561abc2ea90ff1f1a1f5c3ea876514b2244c548c20307ae516a52cc77309ea0f1c22483711ee232ca234c041204e261c28684691f1a1f5c3ea899d203a1dcc4dc9117057e32ca234c50d149643fc7c687d5133a1dcc3158659137226842b2837108d243e2286c041204e1abc59888f1157e14345c68bdf1439292e25786af14b2292a41cd2af0bf909ee1b885d10aca1f7c4378df312e61e3c3c682590eca36143b9827b196620e49c34a598cae4abc35784370bf9292e3578437206527fe07091e693db000432a49d580b607f24c6c035008d260e833871292370a9c15493308d33175c858933b05011a5e028907089634afc6cc84b1092d1a5682a867f8b6e1a5434f896f0cfe0cd44ae893327fe1a5c27a92188d2f09c485c897f0c6a446c3968747135a1e4486187df09d2268a33fc69f217225fc31a867f1e8a13a44d6869713451a5631a869f0d320ccc34a90b91e8a268c4bf869713591a661a386988b6f246c5ad85b715be4a841a3898c923727545ac89ff1306372452c85eb067e502448d8643168527564c685b7281e2b7a4c1c98d0b6e4bc456f497ba9964e7248dc98d0b6e3e8456f45b78b6e2d6c351898d0b6e0d245ad45b796c616dc5518bd116b116de4c1865f16aa25ec48d85dd16b627fc36182711f8a521c8438b570ace179c85c84e90b6e2c5c1e38b4a93072d544c18b5b0d522ccc5ac4983931a41544bdc2a116aa2d648d287cf1e7a474c52c491ba0aa263248cc1b505c1236e2ca920f25c9233e22690051ef919ee2c9805513a9023640d808d17a219ec46782930c8620c484384ef09d22a645478a9515263e3c4e786790fc209c43bb877d1e2e1a9c30183128cf7233c14990d90c86006c524408d852628dc0468bd11505023631a808d15a213bc33d408d8c86) (ReplayFast.packedGroup 6 0xbf417c8d4908ea35bc2398d691aa2094409f805f05ee1cec15587eb122a353429f81d510e9077e02a8d6300a235242398d6900d20194233847522ee35ba0ecc251174d07160008f4282a734d420d4095809a055a02dc04b21690036733800d1651010e06f93ec801b393c00680431b95003672786e303e2361c0778d2b010a0034309815300b6369c04a81e31cb2083c95c82110e0205ac36f837102c62f8c72f81d903be424c4d6899b038a13dc734421181de1bd4090420f84221b5202dcd8703c6058c02d8e6303ee00340ec8c9702aa08fc722820f02a6058c02d8e63077e0ee472f8e6b1cb62f8c8a486d4847f192c4c184810c4d078e695816300b6398c0fb800d03b2325c1de81e31b4e0554063820f897200040dc41e381e6016c73183bd06d6054c04a800d0c2607640ef8d1721c239146c3834f03c6048407980850de61bc47fb86e90dfe1c1c95c816b03fa13dc65441e381e602140919185229e1bcc22486331fee1bfc22f925102d2506c3b841df80b610547314153801a054a04ac00d012a054e06580c51a56494c6a940959cce2d8c04a40c7a69a3d842408760812b016c731800d0c26361c01b80ef012a49ac37386ed0dfa031c73486b30a52354c72f804f01ba0efc2088e5b24a634ac042816b09ee17148c5807f02aa369a063c1f71b0e03bc04a86e70db61bc437e8e670dda00dc0e28e5f018e077c0018085011634ac6a98b15036e30cc60a81532105077e006861303b205ac25d80b51aa6106472d89150eaa369c41282ed15bd054e1758e6a818f016c7318467090a462c6d3405b9c9e1b8c69580cb0086372c02d8e67036a361c063852b1cbe054c04a86e70db607162098b2482a7126c702849d09460fcc95f84130776396c6a9837d06b646e424440c79b0e03bc04280cb00b613d424d800d0c263254648926b242207f4369923d03be117422c87070e16176472d86fd0f060e940b4816b095609c415083c708e2031c388405b801a016c2338e6908de369c9a6846b1cb6149c24d81f702a634ac0ef8dcb225e2eaa0a9ce690a4e0034309805b08ce11ac72d815303fa1c24374846f1b4e4d346c3849b159a372c04a8e052176399a0a9c0d3018a397c2088d5280b739a4293800d0c26016c72d83a5006612ac06980cb0efe397c695875b152e320472c405b9cd2149c0068e670c2607dc03a81531b4e016c6e581a31545016e5b18d87093603bc0ef8d2b038a016c069900f1cbe2a5c70241c589362d8c0ef8d2b1b0e03bc019926b00ba38140e292be83bf361c077800d0c26032c369926b07c24afc70241538f7e0b4a03ac6fb0de21e1c38389d5095500360068d53047e397c20880751cc6054c6d3800d1aa60c3c6e581df1cd211bc5998deb0a4e078c69580cb041e396a187c00d1aa608fc72f8b331bd6078c69580751cc6054c6d384111cb611cc60f8527082639a211fc0751cc6054c6d3800d1aa62ccc6f5830f1b963a045da823e861f01d473183af166637ac29581e31a56032c0a98da7001a354c0ef8e6908de00ca0f1c0751cc62ccc6f581e31cbe14ac18741e3801a354c0f180751cc6054c6d3847316f90c3e0f1800d1aa601d473181531b4e11bc73481df1b962ccc5488dea83c701d47318b331bd6054c6d3813d061e1bc438381e3001a354c18786f70ebe2a5c2088e591902396a187c1531b4e2ccc6f587bb1f8e2ea46c3423f88e62c4c73441e39cbe034c96b4075966637ac0a98da7027a00346a981e300ea397c2948e6903be372c079823f0de6048211fce67047e06cc11f8ff7001a354c0f18b331bd601d472f85291cd207a472981df03b2325c5f1834f176d08fe37f86e91fee054c6d3800d1aa6078c5998deb00ea397c2948e6903be372c079849b1b0e02546478633047e34ac042879b121e3c8c0b5423f966637ac0068d5303c601d472f85291cd207a473381b7182901d6599800d1aa601d47ec815902be391440e8d87001a354c0f48e690822054c6d380751cb611d43dd914f0df20af416087211c32483c1188e3719ea082c67e823e83c7054c6d3800d1aa601d40f18e5f1fb205646c39255166637ac37887071c9e0c3c06586e31a550c3e0a98da71666484c6f541e3966637ac0a98da7027a034c0f18d871762054c6d381e31b0e2ccc6f580d3001a354c18781dd1ca60d3c722815f076e39a409e81d908ea396c0fe83b916410c3e0a98da7166637ac069830e876f054c6d38b331bd6034c0068d5303be0c3e93a8dca83c72ccc6f580d302a6369c09e800d1aa6076464b81e31cd2077c0f48e53069e391441381fd0e123fdc5918be283c700346a98b331bd6078c6e581dd061d078e0ac8b331bd6054c6d3813d03b2078c6958c1f0da6119c1f390e11cb1078e0a98da7001a354c5998deb00ea035c5e08ffd077a396c72c8475253e3bbc7e34153801a354c59981e302a6361c7338b571bd5054e0068d5303ca39a45998deb03b2042c0a980d30196397c6958a97076e398c70285270b6d0ede5998deb00ea055458b4153876e00346a98b331bd6050c0f28e6903c601d40fe881d0a4e14a40a98e631fb2397a1dbcb331bd6050c085800d1aa6079473481d71b961c2438586e90f0602541db8e631c0a149c7338bdb1cb64afc1f083f90da634aa1dbc00d1aa6075c5998deb1fee01d40ec81551fb2)) (q (ReplayFast.packedGroup 6 0x3c1cd8889092e221c2258225086e2232007d35f02ee058c00781a30b120ce401181c900aa014422e84cb0a8a125c22c83b688bb0ce4475884d062e17fc30490ce801f4d7c19c8023001e3f143f4845d0982132c47288eb1f1e509423888e889830154027904a88bb1174355835888bb3f143f4802308ba3e3c9da88e888e3014c27d859911a511767e287e900a6131c22e84f911ae16647c788f888bb3f143f487470f221302007d35f0672008c0e48053009e0144238845d099613942898e411b8a35ac707813d001e17cc7324513804613e451591430d062192272c0230c7a430c82f84e509f2450c43244e580aa014c02780511c8237146b58edb1c1e38c409e80c50072083493c8ef089970ce40b088ff01722332238c7af10591176291845d009e014402f8e131b8e031409e81fd25e61c1a22ec023039201540288551092e11643d7882888b3190c87743b782c22382011c0230d5e117422c8905004601440348a2b076e23c47d888bb0d52248c70b88e31b3223448108cd312250ede1db845d804611643548923120a0194031806700d23ec445d88170a2a146c23888f088b31a8c011c023078710dc0e443599456521a108c5d10421008e01183c30392015402792870a2610c427994d106b10f0e1e192870692201a1e1c46729a2090e02a80511705008e011805500a6165c484891c80470f0c0118d291f6222ea011c3c311e224140e4842500aa014c011806908b213c445d837d11a20f1c2ee94350486244c5068371219a03e471e8ecd11c6163c2cc891c88b30084033863d218621041188879122608a471a43c38392019400f802300d20edc28784310786248c2ee84e9286a0df446894d1023a36721e1c1c9086222ec1db850f11c613d4482842511a21f447c643b787b228a21bfc857067a211a195c05300a20eda158c26f1c45090ea1a80210046430c31d84f126d508ae1158715049907260e4804f00aa3fa485141c980aa0ac427a86af048619a4351859303920ce41958fb106fe078422c8055009e107471783c30b92132c47488a708ba3c4c85b885e8997132c89884be8997181c225868f1ef20a4a22cc4f511e2228445d432b80aa013c28a8819099610720e4c2b10d5e090c351866908b201940318209039213d428c832b09ca171489188d08b8b1f5c39485c500a6468c19b45c58042019c9f08879046221043a489132686215a272c0550b2613943e78eff1e7a3ed4a1181f30b070acc82e44e5a0a61e7433891230cde13942d185ff2046221228cc2b10d5e090c351845900ca018c28a8208865701542c984f506551396010806727c208c46f4432b80aa013c7d8841d1c5e172419584e5123a23a447c87ef03e5139622e890511e222ec238ce1711c5117632085e71f6a408c4448f791101116627a845900aa164c032806300ce01a440b88131f6a1f8435d879d0fe1116602a859309ea51440b1817702ea116448e942503e511660b184f5082a23c444f908110ad1056a128fb50f1622221bfc4f31031078e00e802306fe078a202c2a10755090e35782b10d521a8c466892300aa164c48b88ff080a23847d880550b26245c2f386411166090c28788ea880b179c02a804f083a0f0c1ec90c711d50ede1818404871f16642904363a1fe2d221acc69f22790c3e2268665044507768a581d103ba06e217cc62b22461f543b991530ef60bae8a88f9c85a718e479a854a8583246416e42b78c664f3214ac3d902ee14543e2423f8a2a4fea0cacdff032a34f2108c449078e432a0f8c3330d0100461d3858f00220e3a07ec639216e0a2c198830125e2199c47983312266199c3b080fd216e16fc13b858306c640820f1cbed09c9077e7158e0081bf037c10440918d5216242ee907b0b0202447ac417982f225bc0ef85891062421c19a84f109d226bc4ae89330b6e19fc4bf89a3054218cc1388c131365077e0ef86a302f225bc4a481df03c626bc0f88211226a2572108c9b10b6e0a843de8743279e146497e41f1929205e419d896e83c725240bc896f0676077c0f1895d0c721c5a0f1c5b7136205e44b782a1289a24ca0efc1791759076614d826f0d3105e61a285b7103626c40f1817903b225fc2ea8f8d0f9e3bfc3eb872913660acc194832d12920ce4136893303be0a6c42141d99366206c0f189b1101625242f58ef9134616dc315865b03b20cfc4999123056e502414d826f27221f5c25e860528961a620ecc81b03c626c44058ef913460f842db89b3129217ac315833f1266322414d826f27221cbc14a4179936616dc0c089a302c62c3c4bf8f31133205f40bc86671016448c3e787890862172c0ec827509ea231a0f1c9b10b6e0cc449983451366451c3eb87cf0e523bfc0efc93312ba077c3a489ad268625220efd20f0b2a00f4a0c894883b3058c0c09119134506761dc85332341017e6ae805f035e35b202fcd5d00be35546a681d9033a344c6a1419d80a235240768037027a04840ce86f683b303447f4800c833b01446a4813b00aa358c0298d511c3635c202fc0511a92017c0ef819d229e350a0cec1e31a2200d402a8d6303e20d640ce83a71ae1067602f805300a235446a4813f03b203cc6a5819d1ab907c60d48d6c83c706c46ae405f80be077e15e802100ce514c6a182c10462353a02fc1df1aca01546b1805100a6) (ReplayFast.packedGroup 6 0x26fa020cba308a229043518517147a010451f8a3b09ee28e424e8df31f4e28da28bc93f0a2e4bf2355cfc114011a5e0ec90a116911a0e317909b08bd1a060468b368cff0964619463f9dee19e2152c4490ace19047da8f390fc61f8443d887f150632b47c282a3054a446454484be892b3a5c20784948c7b0984646463b8c721c4a309c0fb023918160a891c88bdb0cf419f8a388bcb179499489788bcb17945248b1f0bda181458d445d86621172302c5e90c820cfc58e8f770fc21aec3ce89ea8bdb292458f85e51636190435485dd0bda0a4c18e82fd0f8227aa2f6c467011917962f28b1f0bda290c4bc45ed8bca2c7c950833925fa1a8c8438b1d0b264afc8498b190bda2b2c3028a8f0b9e4cd452446058b2618e43278651090646b47a1830b1ff917b62f28b1f29164a822f2c9eb149217945658595047617b41498fa112f117b632183a88bcb421c5248b1d0032173c58c86370bca2fa458d45e5867a179c7c785e5163a23044f545e58fc23c5c5e88a8f251229222ccc2710d310d1e1eb945a83b30d1c2cc8b5316a227f40ec91df15b90d1e0ec8add0b322d4c19e8347066a2a844fe93331f8a1fa47c79087169d0d1e1a381d915ba27f42cc91df16a51666994898a868f16245a841d9868e16244fe8b5103b2166452b829b055a175c137834716a60cfc421879c83b32a842f28b510c5a076452b45e5844208a43a48b4c8b3342f44c54347868e2d4c199833116a22a844fe859913150d1e95083471315171630185ff23ad16ee44b85f88b333c6c3e78eff1e7a1b0c56e8fa1116d026e04d81e50835165e0aa84c08b0700042b4c1550b75155e2b485a50509150629c83d685a715a47e1400f801e0b4a14ac00f052903f600780fc8a33003c4674513801e22fa288c00f118d142e007883687af003c1eb417f801e05fa26ec00f09b9061e007818689d7003c5fc4045801e0112259c00f096504ae007812a871b003c1c644e5801e20d2269c00f0a2110ee007843a855f003c1574323801e0c8a1b9c00f06e5132e0078cea898f003c88a4115801e045204ec00f0139130e00788d88983003c67644a1801e13aa23ec00f200911c6007900088bb003c7f94459801e3fc2228c00f22e910560078fee8817003c31f43c3801e3e021dbc00f26b50e6e0078fd2871f003c79f437f801e3f32145c00f05150d660078fb88657003c7d4431f801e3c82121c00f1efd08960078f6683db003c7a541e3801e3cba0e4c00f1df506560078ef882f7003c73e4161801e05ea03fc00f08a101a60078e1080cf003c6dd4065801e36da031c00f1b49017e00787b680ab003c6d14053801e1f12018c00f00610146007807e809f4fbc70540239d7e11f46ff4021894207e4297401f89f200766ca852c801f007c00e800f0042008c0278203100d013e027805119c9008e00e801f0042142c4034021803a140c02781c9003a008402f801f0a46003c02a8051092e154c2a28ddf1c262f246e340218aa2150434b401f80a6008400e800f0046072400f854d09de019a00fc01d039210bc029800f00ca007c0348063023a22f400e81c90aae0d62034c01d0392014c0108023001e019c2a985570485019e027805103da20544028f311011014e00e81c90a8214ec29a82428043007400793d6803b00740bc800f00a6007403281c92392019c01181e30c82179c2128069100a202427c80210936127434b880680d3003c029801d00ca07248e480670046078c3308685084a13d42908fb50fce1afc03484f10a5a126c402880910060654887406980a60074007806503924724205801f02c204740de81bb066601a444e41e380ca007c2748161023a06ec7d8889c80cf007446240219e761a2a00ec1e300a6503c007804f00a207b42ee866103920074010840b00cd078e02981a3906206bc2c440538656014c9da891703c6068c01141e380a620520d1c64110e2214ca0c87e11e2e4a241bf889a80a74ed40f1831f00461a14029837f044a068c7c7437f8686160a029c023276a078c18f86410046014c02887fd05660bdc3fa82fd0f821fc218fc1f30b060d0c40941e3a76a0cac007802306fe0c7c0f188f911ce1fbc46e875111d1078e011832b276a0c7c150862d03c50c7e18f886c86ff0cac01187f90c5a0a8440981e38c8251620e3c2cf1b85068e3f088210d761e720b0c1c90c7a17b4341406394561a0a007c1c9001e018c29d85350a8205841218503100d065602a8051092a0ce40f1406380c605860ba8177001e13d40b1802303220584444942511d5058627a8161113610549da81f282c30cf40b084590a3623820c8c83103461622034c661003a00842f2806784f215aa031c00f09ea058c011868500ca018c029806700d206540c88809071e204c7da87e10f163e1440a84c3066618d41e390ed1005065627a8163004613340c087fd284a223a007c1c900ca018c02a8051001e07dc0c9819906fe06540e383110412125c2ab8243100d065602a804f00a206546c98ec71b6a3af46af8083018603b409d847522de02d21bfc02310fa05d43428225867e0dfa007c023001e21f400780230d0a08944048181076e0d2c1cd43b789a628a21cdc05500a23b1c6da8ebd08ea3c7c4034225801e058c01183c302f202e4402400f82c6008c0e4805500a24d7c0bb81750672))) (q (q (ReplayFast.packedGroup 6 0xbb417791a31ec104361108e20821304345af409b88aa00c2030c183030d002605290270ae6029403084310012198427885cb058640ac0c64009897615cc0528061001204342b98a0d137a173c33687cf1e7a25944a8928912ed002621883cf0bbe199c90085210136119420e80090bf1026e33385cb04ee09d403f84310bbe48541ca848f1f5a4fdc01881b303420422030c0a5086204342ef857320760184087809b27ea0dac2248573141a04cc0d1845f03e212745ce8bbf144907c65bf8bbf1425068e3ba8773203a1f547889053145904ce2b98a0d158a1b8c4358ab4813715cc0528061021e199c2e58c410bbe0f3c086903b086228341f080a3015e068c1fc921528e6107404d81d303d232dc0f881b11b06084430e81330bf20a747ef824b186e13546819480842346b414e91da83e305d40de84d303064d9a0d1c0a500c2177c0c4c3cf0862525c7cd41339fda2b22087c6670b9609d413b81750862177c28d807f28e6144490a82bb02663eb482c93f680c3029481d8061158a2e7458285cf00de29da030c573014a10c41e785df021e146c20f94730272018405e841708fe3e9c13c864719a1043e2b980a5021a40ec506810f03122c4402085cf0cda1f5c394934313d106260c494f3150106262e7806f14d213dc87890371399043e2b98a0d09762b245468a35156a285c2e782730676526c17c406188620f3c2ef841f28e604e420b921500c23eb4a4b81ad0cc504362b980ad021a2b9c55486310b9e0a8452e833b28ad04361138aa881f30214a3e40ad83122d92052c0f9042218c42b985650cba068c3f68449014a22e445a89f915b2174c11482a104e207c4109907928ce0a1c12e810d015a02a408786d5058e300438e87370e66059480e8f3d0d9e15ec999836d0d6e1b34144824084270a8411486310e4e1ca439a87d7058a0bf478d8b3f0d523d62086c271054208a42e984490c621b2435c86d50e32093c086831d050e1c9c391875911ee3cf418c8167052e09042bd821306da1ac2120c58d04810c7605680a8849f09c415082290ba618c4600901302ce02a20f8c44907660eb434140ad810a0f3426240a58ae6068c3f6844901f2084431883c70ba20dc4056852303e208a45ef85e1193a25cc02c87a5006a029427a849b0ece1ddc1f486e7049e1094369427f8ede10aa127cb1112420a841bc827f08da45620f8c57303461fb41b885d1078e03e41088631107620fc12781f11459093e0d182110ae61fb401f80ad815a289412782a30976284c6bd88f4854718d4141c5890d5208de000864e815b174411480ad0d662c120d1c1a3046d093e5038a2d19a6289211bc23710362cfa11bc9f9042215cc78d87d70e521ea20d1c2110346089e503881b16ca3c6c3eb8729268629720d1c0f90422068c41d883f044e206c516422786e217441e3863103e319b458787d70faa40743b28773222e0fb497f86e7044e02141d880cf2015068e1b885d1078e08442b98bdf045217846438c9d0f4a1e9c0b180a30ece1cac1f4934315020ccc8db82371a464a1439f40f9842203e40d18b6518c6281a0d1c0f90ae6062640d87ec81f3068c07c8211097606242348b3e8313177435681f10311068e07c82110346093c22d8c6f167e206c0c4c9f903122b62127c2110af2206c4fc859b15b1068e07c81a3166e084445a88b9089218c44fc85d3045244a4341879f0f4a1e9c1b7836d0f121afc3bb872b097e11842da83cd021e0434297852d01a610a47f2876b0ed21adc7fb82a30d9a4aec127828283472cdc108857309ea13dc59384a70d8615e44fc82290d52206c0d1903715b1068e2ee858903460c7400082391bc51b0e59b849b0a4e05a42bccb3f0af208a44fc41698d5220c42c481a3036a360207cc449042218c42b2865d078e32c44378f0f115a03e43cf87a5075e14943c4877726f232cc3738085021a1b0c3c28703095611b4a7481688da71ab486246c3819e405a108c573153a2aa41e38a0d0892084429186c319623c3c45680f9019e1e7c3d283af0f121ddc9bc8cb30dce4ea480b86ec8d872a741088aa90da615cc50687d70ba225947c686c315911b4e55485d106e20f1c80e8765222e0fa412c83b115520dc42e8876522820f1c1f480cf084a148c2b98a0d10e621dc80d86d315922a54373c44906e232cc0a3845e8dc7414c56446d38d5a17742fa421195521b4c54e8ac50ae62834108842519a62b242ee86a90be91b4e54e8aa9158a126c6698ac90c6a1aa432746c395520dc41e384ef0d5e080c36184f50fbe37cc3c7849b0eca4e8c2b146c38aba157c24d842504211ace13882a106e217847ca827f0f3e0d34a0d44c5889209c415083190e8e1e44262451789f205e2152d0ff12d1010651c851714761acc51f893f0082291c3618a4528c21aa451e84f905491b0e49f851714761acc51f8041148e3f040f986410e62224451e45178d861aa45228a390d6628fc0208a470a2e13ec32187d50f9e1dec77f8f411f6a0e1c8be46c3937e1acc51f8041148e13ec1528a450d6628fc0208a4709f6190c3e6879d0bce1f540f9877b0b260e1c7a08a38854b010452390b91062421ca5884e903e628e451e85e705491ace359803f14891ace3598a4b14751ace0208a47127e080c1eb86b3147a3cc451c46b382ee4e9228bc62b2162) (ReplayFast.packedGroup 6 0x35720a8c3111d4d053602280a9826a3314063404582a200cc0228137039608048d68414808b317c6ea8151198a03dc6c880b7026218ec022806d81b2336a022cd3b1aba4a9c69d8d5d018621a401586df0dba01147fb8e73249e45cc61d8cf2808b00dc17e8145063a1b241cf84b8806700cc0e780451ce601b46ea80a90a7e12148648d91028a424474e804d25223a9c18e814d008634ea0a6c18523523a62054c033039e02a40a68d3b019e3a9c2a18604815302a469d814d816e00ca054c0451ce63ab40a6803302a2073c0548e9d091e0ecc97590b301d636440c68319063a1b2a0c6c0351ce63ab40a6940b0632106418e92bf1aba1b141f0930c815301b46ea8085006a01147398ead029a00cc0a881cf24e6331402683a5034630c47af86c70daa1bb43ca80a907c206341f68d91281649fc9d48e27057a08d49078eb90ae638ec2c7859c831b01147398ead029a0e9401a804d03463d7c376806d1baa00cc0e791911b224d34233818c8347011418e418d9d5a0e9402680351ce6053489f404585de38ec1768e91008a357401981cf198a18a404b814f9a7602de0d68eb2812f0a3c31c91870dbe1c741268e271876082c75c8253237901b61448032808b00cc0e780d9008a336c8f840458066140c4e440339bfa116c01980b7008a3ab4844837900da3a4c1768dd51d22104c0a58d5d06a2393c0c68e991d7200ec04b92670dbe016c1274097851e093a036c3c100da37547398dfd016e01148448ead1d660de40a5803308b64d346c881b908260fdc4348097093a3ae412f8c3280db02dc0228eb32112148c0198cc503b61334412852121060bc403685f106450116949804515de079492981b8808b4a4c6ea8dfd08b635740d18e9d029e364401b814304560bb474883511c9e011475383a3265e1b7c1778eb900b638ea115cdfd03463a740a78d91028600dc9498dd51aba21a40aa803308b639cc4858e9110ce00b417881bd037238ec16c82511d324a441d08ea7193e1ae20d1c155016e148c01991a6821f0ee4177862706ca4b8a05bc0331bfa116c05b8e9d03463a4c6ea84191aba33540a1810f1b21068e05b8e9d083202dc74e822b1d5a0ecc6fe803308b621a40d18e511af908ae6fe8e73029202dc74e845b252637540fe87070db610642448d5c816f08ac73980b7029e36446fe814308b607f438591491d7108ae05b814f1b2237f40a1803708b607f43868eb91c36093a0a7c033198a03dc7288aef1d22357448582ef1ec220ac71d82bd05ae3a641478e271d7215d411540b7806637f4756814b016e053c9a68e51250607947488dd51aba21141478e3b05de242a05bcead074a37f4026803308b636440d18e931baa03bc176926b28163acc0dc83f91bfa116c756814b00663a4c6ea81fd0e0e1b6c1d28e91016e07946ae932f051a3a9c0c68e4e816f37f422d8ead029607f4386876d198a18a405b842b1d4d068e18e8ead1b2200dc6fe814b2595025e7398d91006e3ab475c825f0d8e44fc3ca940b27e615cc2d040338066121432b40338066025c6ea80bf83423aca04bc097198a146c3148033085236442428ead091e3a741d2804d1bfa052c233845b01de3acc807940b07f218e425587850c6e3ae411a87fb1c4d02de31b93f2812f331428d86290c7200cc21484851d5a123c74e83a5009a37f422d90891d660fdc0d08dd515323ae46c8818d1846502c33f8e26806710a46c884851d5a123c74e83a51bfa119c22d809703b6079c6ea8e91006603bc1a890891c9e0634a0584a8812f34ec2428097211210a46c88037090a3ab42478e9d074a37f40a5845b05da104c74882ef1aba38ec04180b70dbe016c75c40979bfa12147568429198a18a40e086191a76052c0dc82ed01fe025c74882ef1aba068c71d4097899a136404b8327017e16fc30a900285a3389c1688f6088b7034c0628ea708263572214c48b198a0fb63b08f608783079c6be43b3875e0e562078ea686f30e942938e9d081e3ada1bbcb4b1d7109062088e9d08263adc23a80f302461bdc3af8c811d323ae41d3838b06b609021a6c34d00190dd60628d5d2296034c75383f71d650dbe6fe8e73029200dc35c86f102aa36cc07681219b6637f4739814902410c76739825f1d710c66026886908323a72163c2c70a763a9c17cc3b11d710b1e0af84b909063a74131c3a71d71096629f903484830eec1be4007800e3ae2008c1a91d65001e3ab875f0dc21c7c7538d3b019e017c0038e2704b209041318ead1b2249dc6d981931baa02141638e99076a3a749978d5d198e119c17780111c750b1e36b92ba800f34ec753805f058e001c16b8c3b005646ba163c6d71d4e34ec067805f05f20ef474c83e7058d0be674e8cc500be0f0417c8d910f2e1a742bf883c85f33ab47538d3b019e00d40a38e1b1c763acc17c81991ba90be6370932f291a3572163d2b9058b3754144c1991d65001e3ab80cf1b220e7c1dc83b51d5a3a64a05814707ce0ddc4088573000e49a47a882531c75098e3ab80cf00be0e7c1208ead028e49dc3fd8db30096093e1778e3a84830e7c1dc83bd1d3a3a641ae83e706e9089e6f3919084270004108406384ce018a108c3bf0aa640d20f8c08b0d610636135818c83470a3c7ff418d877603a42bb4187877e466a0c1c26300c504ce0699108821f)) (q (ReplayFast.packedGroup 6 0x3644076813b02461bdc3af86f31fee4b846ae8eb307e63a642088c811d3900ce0088467000636cc0028d9101da04ec09186f70ebe1b841df80bf1a764a9c6ae841308223a746408d991d310046008803301ce328a019c3bf0972345c75c8e731bfa116c0028d91000636cc024825f06de0e9c02140119d66068469d8eb70332004474e93031d32068469d8dfd01960efc0c38d171d7239cc0028d91000636cc02483ad04be0dba008cdfd0196000c6d983bf000a3644076813b006e11d491b86f71a2e0ddc739400b87e60902002c011000636cc6fe80051baa002c291806d24e9002e6fe800b006600146ea8eb3036634ec01a8ead2112000c6d9803908e6010e2078e9c807302140018db3027a3f1c8c286f309763fdc40f83e1011d00d6065800324ea36ca019c00b006614cc75940339d6637f402681590016000c6d9813d198a067c0ce8dd51d3a00cc25c90e1030e0e7c74c8ea71d72025471380391ce6097c1a992d51c9e27fc69d40339bfa000c6d9819f1baa002c0ac819d1d3a04f42338fc70de61bdc0d98ff70ebe34ec042881f230a0f8425d84f31e8a4fac6408e98801737f40018db31d6e002c29185290a4e3a9c7598ead077e067c0ac84b91baa119c7e381b30de634ec7fb881f07c216240b6400b9bfa3adc0058eb3000636cc09e8049033e37540d98d3b006a032c60f81fd109e119c385870d1d3a00cc36480031b6601246628eb904be1fec7398e270073167c8d7403382b23ae41d683b11d322b8c753400b8006381c7568dfd000636cc09e80751f8e3754002c19f1d65000e01980430006001400580390ac216da01cc437000a000c2db400b800a000c00584b50b6d002e002800b008637f4662803905de019c32583031c763ae4060810f1ec2012c1298e9d1b220e9c01b888a80730014001800b008637f4739814906a6393c01c86390c6e3d842db8d9100da045c935904f01de311466b8dd48073010c6fe80331d6e128467384cb1d4e357469d808314f1001600580431bfa00cc0028eb68007002c0218dfd00663adc00180058a52149c7538eb31d5a05540c340038016010c6fe80391d5a05540018f43235a12e48c7839f077e3a7475380d30151000e01c8ead008637f403680b70772055475c9135012e3d846c88037028607f438387090e161b6c7fb86e9018a02041af8e99075a3acc965805b0a8a000c00288691c763a9c95d811105de34ec8278261178102061ff800b13ca19ec04080bd016a3572062c0431bfa36440a191350772002c662802d01d6040408192e30222088c0a28f5d209d02de05b8e9c812f097c12980968153010c0548dfc816f010c6fe806d1d720e9c054c0a90286364489a8f608153010c6fe81fd0e163ae489a8f611b2200dc8a4805b012f093c739406d81a601b47534039808637f40a5849b00663adc01c940b1d66022c74e83a508d62f6c3bf87850eb61db41c5835b2326025c753408b9e0a193a01cd11f1ec1002e662803900163a7424680a90116502c7b080f70c720b2c329408b80663adc0218dfd00723ab4293808b0b6d02a60058e9d091a00cc75b80431bfa00e4756852708ce331405483e1016e3a9c1fa83f3037e070407f82cb092102de0a580d31bed02a60a8800b808637f401c8ead029600cc75b852708ce0e94255877f0f021d6c7fb8c8107163a641ad800b01523a9c1dd837d1bfa0f841fa8d271a7502a623380391d5a0e940218dfd029600cc75b852709561e143b6809781a610aa01cc1350071013606583751a7500e6662848102aa010c6fe80331d6e013401c85291d4e0efc0a28e73018e121c74e87611d720d4c727859701d22fdc90682671c76413c2c78960809b010c6fe8cc50292050c7398d91026a0ba201cc487008637f401980971d4e02a46ea851d1aba00e40658d3b081a0c2201cc0971d4e05540218dfd0152121c74e84810072375428e8d5d1fb2092c0268263259502a60458179008637f40eb8d5d1d66067c0d087c6812f119c24380971d3900e6662803700720b446c8408b808637f40458d91028600cc21b8561090e3a74753852308ce025e1d180431bfa00cc75b813322d21c1c1f0875b25ba4ad474c835b2711022e21b8033008602a42b0406d8196031469d8d5d085e452a021c0110086022c019806d058a3ab46c8814708ce3a9c1d78eb70a4a12ac3c086e91fee1e1407793a91d66403c15e81ad281634ec24880cf0f36001c92783e119e6477411a857d0b01022e0218ead0066025c6ea8eb30116072c0d48d91031a051c07781130dd602dc022408b8116181205bc1cb030a357204bc08b03861812036c14d00da022e2a68eb280db05340218ead016e4d346c88147006e47c40818c5f1baa00cc6628ea70ab20ebc03688691aba022c06480b50dbe1b240d6831d1a760bb431382ef1d22025c71d406d816e01b48f8414d816e010c75680331d6e0534753852502f1053630280b798be37540218ead00663adc0e58d5d00223acc0a68ea7031a36440778ead028e044c37580b7030a34ea0c6d40b05be0fcc95f8422830b1b7c9534151a57e3a720a6c525075e0324244827f0dc9010e02180478a923aca022c1ad1a75010e02281350086011409a8151008a12042438e9d026a34ec0a68d910746331402381458c96189a023c0351ce60c740a280472562) (ReplayFast.packedGroup 6 0x1a7c85c40c9832e0cba062c3d909c2178c8e6842f0806494c83240c38ee21dcc77f87d521bd030635780750cad02fe42a8384816f4f2c4bb4097812e261a05ac4d109e502a621089bc814f29c427b8a68812f0a4c27e897c80eb1abc03a8437107101d6357843700e9018e25a86af1fd6409c2fe8443012e37ba02fc4b50d5e14fc2a980630306017c005832b0a02087a04bc4e50c9619da02cc03f0a920f5c29992fd0936409c02c84e3012e2e445b28b3f1be626745d040979496409c357849b096a14cc2a2854907ae016427180a7265a025a053c49b1e92190c05381d90bca3efc3c6877b08ee0e1c0a940a78c86029c4fb8a510bd61af419f94a904761f942ca8f651b520e72053c49b0bfa190c2fa815326220e1ca468f6d0b2a1de43bd906d1f0a1f8c3ef87f30d25025e5b68293168e37cc5bc40598a920f5c525809709c6108404b854907ae151429984b509361abc8138a4b09c626740538b6d16f20a4c5a38a110892016411491351565029e32d849b09fa3d2432181d9165e2e2c50d83d500b20a7c11082290bfa34d455e906303c60b0204bc54907ae14cc97e86af09c6267489a803880eb158c03a8560812b190c22590dd0f9e19c42d185a5218d023e24e864309f23d042b787790b5a51ba045c74928ee085c98b408385420ada03ac5090a8201d427785370a66138c040d11f20f600e203ac54109c601d40ec865b0a6613bc276853709ea2cbc0408b6d1e92190c53794a90fca1f8c80e8773223e41ec55e8b8b0c622e941b89117057e118a040c07509c613bc28389a880eb14e429984ef09da14d429b84f50a46140c1eb807520de190c9968db10b2a0a4c5a388df034a2de41c285fd280a39fc060827a80eb140c29c85370a66208c1eb84ef133e01d427a844b1f7e1e443f394a90a7214dc299882307ae13bc4a740758a7214dc299882307ae13bc276898480db0cdc001405d8992014a02dd3f30bf901365e5893a808f29fc6f08670808b16fc33e40438cba0f6a01ccba100122e4201bc5df07f900d654d8ad718522942019c0091371002e30c8650800f12bc2ad4003800e000c0268dfc800700cc75680031b66002c70384731d3a00d420c8d5c806b001c061814e8017001c01980031b6600146c8813b23163acca058199035a375469d80cf01863a9c0058d5c800f00cc75680031b6600146c880ed006a00e46ae804321123acc003849d035a34ec79587f6800f000c6d980051b2203b409d811300663ab40018db300863a9c1d780051b2204ec01b80490dda3d7c18e80031b6601240028d91006e04ec0198ead00863a9c1d786ed1ebe00d47599089000e003412e8eb8808700e46ae80331d5a000c6d980051b22010c0228e9d08e63582022c0390066000c6d980051b22103c7038eb3031a462a021c03500663ab40028d910006010c6d9403980663ab401a80391d6e149475380dd0a4e37f40018e071b6600146c880ed027600dc02487f70de61bdc37480451ebe011ca058112808f0eec023404580663ab40018db3000a3644076813b0946044a01cc03500663ab40028d91000636cc01c8043893e128c8c54039806a00cc20c8e9d08263a9c8448eb303a6066406c8dd5035a34ec0218039006a00cc75680051b22000c6d9804701da04ec01b8049010a1b2c022835b05a9011e125831d02b60142022c037262a4b1a021c0d9006a148c91540398066000c6d980051b2204ec74c940b07ce089a01ac0331d5a00e474e83a5000a364401a80031b6603b43d8403980663ab4002803500723acca0592bf07c20fcc75383af00861dac213404380663ab40018db3000a364409d82048073000c6d980052316364201ac0331d5a000c6d980051b2203b40248e0708e63a7401a8039251e0e5201cc0031b6600146c880ed027600d408986ef0f0e00cc756805d095900d60198ead000636cc2398e9d000a022ca054033800636cc0028d910276004429180331bfa01b45a14033808e004600880031b6600146c8803307723a7475992551d723a9c0018db3000a364409d80370de61bdc37480351c36212c5a58e3b1c4e39cc10a891f057a30ea003c1ad000d00d606980cf008a37f2019c0111d4e000c6d980051b2203b409d8033206a119c09186f7007200d48a74039800636cc0028d91027600dc024805f001a3ae406a83b10e1d00d60018db3000a364409d8037009239cc8278063001a035412d82f91ebd00ce75980331baa00447538dfd01a6000c6d980051b2203b40d08d3b006a00e448590831d22343c6ae92a70dbe1bd4090403980223a9c0018db3000a3644076813b006e01240af8d17058e06742338eb91d3a048c37b8f5f0882092c12e8d5d17e2393a01ac0111d4e000c6d980051b2204ec75b8b41026500ce0028163037237f40028d9100223a9c06980031b6603b409d80370066119c09192b30dee14a43708eb709063a7499789151aba092c06b84b280673d0c8d68d17053a420a008c0031b6600146c8813b00223754759803303ee06e41fb914b014e3572019c0111baa3acc0018db3000a3644076813b1bfa06b469d821108ce048c37b86e1006a00cc74881d11aba030c2444035862237f2019c3bf01ce05740288067000636cc0028d911ce645448278267069900460088467006600d405f8d3a806b0f840018db3000a)))) (q (q (q (ReplayFast.packedGroup 6 0x4467438d371d11043e21a843900cd041622a84d128fd03fe1a58f5481c70d9c22a80e281f70ad49d740e98aba13042af40cf9eca08ec812409f8bde027a036c01500d902b678286548123162c9b1403f802a26f200eceff27f9005601f86d9002a007484c8a09007e1a844fd84512172147c6108292807f0a8c00a801d17a22744048803f213231ec2c4833302d62772048c015213220c42788bd1026603a200acbd10029016e19d8354802b005402d80910cd204f40564091802a007440d86d915b618d434f8451254229645a283390e5a2a7a02dc01d002a016c048909903b20cf4678833d04e242640ec83130c1e20c45e184f10bc9024640d82a315b5020e138833d178643ec307917a80b7005401f85b6802b40ec00a4053878a0f2448d4015802a007440d86a921321774a1a88310266016c2c481b50322421c0298a93150a256c55d8aab157217641b882710f72000455f833d0f6605a46ec8d9707923042029c6350106014c35982370525014e84c8143171a014c5c440838c6a42643308acf15ee0dc411480ff1c59005640d8083002a03ec31a80cf17a200741418009007e02445bd40fb8206443a00ac01d0106033c151803f0c6a2dd446a8aeb01221aa4a588b71020a0052067c083003a00fc5e880911842065c34f8c21027a2abc3dc895e810700741518292803b020c00e80fb030a044c0ce86a1019e18d4843881b25420ce4087872d02220d244b34111a14206843c7410f9036421c041801d01f60614089819d019e18c408785e5140605144ed410f810600740c2819d25420ce440d908701f6044c06786a1089613dc08789f513b2191415088f70221067608982bd001203ea089c2bd033a044c81d813d1671044e15e81130345067615e819d034704f428f4145854205120cec113033906862ec81f3056201020ced08701f61974850878d057a04f45cf881b16160a8415b8b5e832f044c28f418597a2065c81d8083003a03ec09e8185031b00245634185831a127427b8df30309065e00e8196830f061c5544197832e2f4455441978c6a061c19a8e94831b4ca44aa4187a652255a0c2d32912bd03ee84c818d030a4be407d80cf157d03ee84c88a321721a7c50e8b8d01f62bf20c2c6a9030e061484c94b12652256a0c2c187031a426431a908710364a8419c81d9030a2b3c4f7872d16550616223849d0c6a061432f82a1032e1cb40894197888e127484c851f143219141ea4187831a4264a588abf21322cc484c8a1d057a2e3440d8afd0d661fb2046c44b0c8613ec31990dd0ee2434200ecbd1027a206c00e80830c8602340908bd10fc23e1427d84672132061c542408d803a020c32184fb08ce0cf434787e11f0a02340c3c44b1f7e061a046c64309f60cf434787e30ee618d423390990bba1aa47e89435011a2ae485781d8803b020c00e8197103642640ec84fb08963efc3c881030cf1065e2338186832717ac020418f8ef21dec7c287e30f5616b400b401d88ce00740c3d03b011900763e48447093a190c27d81850c6637cc49a8f23282e3ce400e90dd0a3e0d441f283e70b5e3e5a0c2c81b2132277c3d68af68107119c84c803f0c6a16dc5e88185031a063c354881b1fa2061c3408015010628545c086b315e9020e233803f0b6e2f440c2818d031e206c0c386350d523f443408015210e196c27e8f33021e1e3457f80831725005684c803f10c6274c55b8ac1142e0054543418fa13200fc5c38009172d06365e8813c830f00fc4174185807e1a520c1c5d9056105b605d81ea82d710144e1415d8556293a0adc07d00f20c1432a89ed0971054e267847c82a3143c7f140c7a38e031c197414f9e2e1aec8e986030cdd05362eb833b04e61e747cf87d70f9e1f6c0fc87291e7a1b041428281273e474c1aa80850552095c0b582ff0e7a1c120a5c6650c72188c4c191c2828b159c85f41138286033c089921908a220c484384f515a607cc2ec804109d2159c2f4826f15c22bdc6c2936e82271a7c08941438d3e0af418681431c3a401a0a1c2710d3e20c490c92a108a213d419c911b09d21d1c3c88349134a26043ef898e81ff03fc10c413d906213c4099c03f0b121aa4849907b000246b41de8e248247196c77f91050d9d0486a0c8040822f3e6c4d541138666000a088c5b30e86446a087c63521e5041619e872c82070cf419f8040820334b473c40ff8472346a07dc29714e1016e1c2915500b5014e19e83f080570aac1604025805600942dc805280e30f1c224862b00e219b40b187d70faa1d943b983eb27aa118207bc625056a04141bf40eb8c7208f205bcaf9016d03a628f80091439039e311863a81c70f7c01840dd8bb23c2202ec2ad031e18e4333832d236e172402e854a818f09dc018406380c64f12053c0a709f63f6a031c2ad077e018c7a782e302be09a421c805080c718e403185f30941018e06e8667055a031c31c80fb0a96038c0ac80e7216e05f40c9819f0302018c227840b0fb9018e1df935d09720da4031865081cf0ab40ac83bf0c7209dc192806901d208440c3843d19ba06fa071c159077e18e47ab920b04ee142c25c84430aa21f4ca3540dd81ce0efc156817501d203740718201037103a60ac83590971039e33385530a8a10f4a508175037e16fc33540dd89ca3d3a06bc0e923cd034e28b8032819f) (ReplayFast.packedGroup 6 0x1aec891892c83db24ec49784fb0c86164c1c3892528321f8c3bd8f411259067e49d85d50ce21f3c77f819f125e190c26f419f833e19047e08936833f175433887cf1dfe137a02ec18108ba0cc402e419b8d4605c4036417d8c5616da0b8c6a32269011e2ef80630cce1d8418191331896011c8db835903da099422b83fc808f199c3b0817d033e066c02381712789039e332830101cd09f60c081a0809b09f40264307a4e20bda17cce712819025627e8094818718ac061846085e317ac15c90230f9e17fc33742ef920e1f845ee8fbb1e290ba627c84fb049d0ae613983410bd61a32123cf850d762162064c50101920c9a103c6a50d35064e858829b207905fe4b382b9112205fc15c820705de2b620bfc17f040e2b6415c81930c86190414981f31ed616541cc8247071e1d420bfc2e902fd064e0bf820715b2064c34587e10d7619ba177c29309f60bba15cc20715b22b3c15c84fd052613e45258ad085732b3c2f2817f040e2b646dc82b88327081c0c98ad885df4f2456842e98c561792103d32912cd045e32a80250c9d03d617486af170e070c1038abf03b218ac89187d50ee60aac18180f5067226ac7b98b6f21a2287c8a940f5840e2afc0ec81c3022e2bf489183030faa1dcc3158a1d289a183c07a8b8d050f424c9de82e481eb045c57e81c303b2081c55f8a1d289a0a9c30791230f9e3cf43d780f504e2175c3eb8729203a23b447782870442444c0858f5b09364f12143c5d70c560a1ca3394b70af6021495c836d0da10ba61039135157d045e1038abf0662045a103c20714390b9631b8654840f0b943eb8729040e2872172cf1b0385081e53881c30bae0a6c9a1826f171a16441404005800a081c7a1400585ca15540d3800485cb072481a821127da0b940e983b90b750b9681a83b9042236f20e4d1ad053902d6665834f194d001e2838006815303bc58393a880d31704156806927ca02d204dc3310785003e332809b001d011e1fd831f129900961818047004a02a41a181c885c7441c8918a2e8153224c0234015802a02a205ac0150169020600a80808073005401c4035802a00d216fc01519b10b6600a8ff885af00544a942d5802a3412132c01504c90b4600a8a0e8597005455842c7802a41d2162c01520d90aee00a9072856f00545ca42b5802a2e82158c01511610a8e00a88ca851f0054537428d802a28ca144c015133d0a0e00a8a6684ff00544a7427b802a2e1213cc01511f909de00a88fa84d300545784263802a2a2a130c0151131096e00a889484af00544d44253802a2bea127c01516d9093600a8b8e849700545b24241802a264a11ec01514b508e600a8ac2846f00545cc4235802a2e72115c0151605089e00a8b72843f00544ba4219802a26ea10ac0151669081600a8a7483fb005454041f9802a2dfa0f5c0151621076e00a8b3e83af005451641c3802a2e420e0c015066d06fe00a8ac8836b00544b141a5802a2aca0d1c0151579068600a84f2833b00545284197802a26120c8c015165d061600a8a9a82ff005456b417b802a2cea0b5c015115d05a600a89f6828f00544e54145802a286a0a1c0151271050600a8a22827b00544f34133802a2e2a08ec015136d044e00a8a7a822300545844107802a2d72082c01516c103b600a8b4681bf005455340d5802a2812066c01515c9027600a88c8804b005419b8024809b03348054047802a009419b86650c92011c30d87a2808f060400a864d008e250c49e894f0c561a8c4a886af02f2448c3ea87cf0ee63bfc0a88945124a13ec3218447190a454c00b8fa502460d442d782bf0d31011e02386af02f100c602a91c7071a0cbc1ee83df057600c2023c047004a1994324864d056615c422a8453018e0f6418d80570ad6176c1c140478c92186c00a80250cca192432682fd07b21a8c849857109860ce45e7831b00ae15ac2e6804d007a027402384fb133d013600a899512ca01344de409d802a17aca068bc70fc20a6c35d86711271009632480250bde027422985710cca0f742b5802f005209e204fc09f1b5e04ec6c6409f828235d204ec64d0c921a8c3578025013a027c332839b0e82509c9578fdf09a6037c06d84c91b11027ea1385ef0cca0f7c04f856b01324abc6c484d30992189c2d481ea813b00942f7810f0d5e1a8c324864d22e603540bc809d016e044206fc6650c9219343a0862109a2134a04ec2b30ae247841948453013903568b9866505ca16a431084d3099e1344264856b02f60d2a012c0250c9a1a8c0878c3d267e0d2c06a80b71d11035632486a30d5e043c61e933f004a0d2c0bc83070cca03b406f885b0c2602dc6c58e471d0e3a3c6978d57028e0ec406a40ed8d4630f499f80b71be214ac74340d584ba2632012c649020e043c35781050c9a1a8c28a937f09b606b41838665004a047461e933f26fe30f433284bb083e106c0e881cb28ee16ac11c89f3136a501c06a8daf0a4a36b206ac1131b1a392474f89e31a66374407680d52301044e292814108de373c8248d30820b1934a1381070c921a8c357830709a6139c28a817f1b12452c082410782ee1abc0878c3d267e0c1c33281131e8e037c42d807718b204cc2268107262504ce18286a30c921d042d490d50e9202dc1c289b482271abc351864d02263c7c26941138c9a1abc266866302f1)) (q (ReplayFast.packedGroup 6 0x13ec32080f8811f005c18682970695005e10f82b3002a1994065802500ba005c08e87490c6e0c3c172920f01220bda00bc01500ba06d4012803f04fe17ac047817902860acc9a180dd0e46191c77f8621002e0a2206ec143002a060413f826f053609047ca8197278243d2065c14304fe0a6c01f80cb011e44d40da800d20f6047480c8610811f0054120899d0d5e409c08e819706e2138c1948ed527d6195a00ac27f028600545258179007e0cfc163940d0bd61f947b28fc30e52095c33c879101ba09bc14d82410892155c25f4015807e095c1448297048204ac0bc8521011e0e1ca3980148257409c12082970029044e13885d30f65037601f8257058e037207cc2191f820a2206dca7d001229c2025c6af04c900c697880310936036c02540ef89f20c7206dc6af0406208a025c513003e0b8c3e78eff0f1200c473d82b306864d5c7cd8fa12072044c2df85c90096031e53085b71e6229aa025c0a71f6a012c52f8a5514ca11247df8595048a164c149920f08760e4c1cb94970e920e02025c49d012a0762018c01f1f42044c01889c313823cc41848515138900c600f817505660d0c8e393570b7e0b8c3eb87290b9209b47cd8031009606dc06d843127ee485420e859328e6013e0f28e088097007c2eb843123b63c2c9c1403182ea0acc1a193e9207200c41228db10cf611c4028813102d900c600f817505660d0c9f491c726ae16fc09580310a260682018c34302ea0acc8e38e090262031c1ad8f61003e175c9f493570b7e04ac17187d90d7e1f5c394811304da3e847cd830d0062012c07781bb008a013a077c1f7039e30f421282130a623ba4775404b853207249be931724360a141408e3f1b36376c613820d009603bc07c412b8d5e080c813812b07ae38248b88f6110c1044e73d801f146a273452e8f1b0fae1f543948773022629dc9e484688227007c73d8a350c5a29747d08a69139a4d5c2df826d068643441b5902114fa002483c90af01ea4f7c26191d8801b000c0068001039103462fd9350811b1404a50401f828e4bc400f8e7b03f9007e00f8513051d007e7d08283051a0abc10284fb0c86199c225818f21ba1c8c16987e11f0a42843da87ab033a16d42e58431011608f4089808d093a03447ce8e77003e083c48742d3802e0b142c98387011e08f2157c6af0406208c02c945a82b718dc0ad409b8302026a07bc0f706e503761e385eb0d221f847c284bf0c16181c06e425f89f6229212ec61f055d09561699390840f474c944860905d5078e2d1911082af0aac3b08303088a11ec17b40e99f9e0d8a052cb6f014a2dea072c1591ff9013612a804c81c30d4487840dba6ae10c404540d18892190c24e890c81970cfc13f40c990b2076204bc6370071004695780110aaa4cda008c097042219340008010818b0b64020833f03d5025e32685fd01ca45540f14075a6ae01b201fc297007d0196062814280bf175c2cc8e1f0c064754391400b94961abc81380030196002c03280c1062214fc2fe92fd064a017c04b4065a04e292c35780030196002c40087ff0526148c70985e50c56448c22387d50ee60194006832b22e2034403a82ed09363bd46e3846108be097409d83ad2595019681386af0006032c00585e522461f6c36087cf1dfe0a6403282fd00ea057c135835501d20ce427a8207128250344c340658d5e000c0658e1301920192065c1af07ad002e00580c9896e0302005c6af06520cac89c87db0d82002c70980658d5e3a0c0a4832b01823bd412f80650886038406d8ee71a8235b41d8898c80cb12d418d90270d5e01945fb82671c861d2471a804b27d63b542ba8157131e252c065862b2721002e14c86af03ee002c1ab83390182081c18880c9016d0cae3578e83001a0d4c5d78e1286531abc81380750c9612d481693eb065217f42218066865312842659188864b1abc7794015807e065c144827f04ae0054321931c852f0d1410f845102e204740da827f052e050a105c75d04161ad218fc6410a7907165258685063e0c9419187cf1dfe071419386ab007a51c2193d40d128d07160bc831f06461f3c3c48eff09f20c74a0681c50d163f0401e4325a83a0c7a191d1230f3a24b218fc179063e1f8435d8325224625a43f7862303b10c7e0bc8327064605e434286ab063d0c9e57c8f8f064e448c3e78f3d1e3a3f040b181f32286188c4b043279f822642192c6bb224625a44ab833d120d0c8e19181d907de269c7c89122864713e412387ef0fc2535218fc685016e0c744b682f1128d0c761238c2a83933d0c0e441c58b5a1a247838942808b199c9ab81c500890c6e062831984061abc1a3430983162712180c637022d0996198800283db1f6c3f48f14833f1e4c3ed8858818b031449d819f068a24a20cfc0c51276066e186819a818b07b449780c504ca24c2062c30112561a140cf84e702f20c24493845912520c6427a93bb018a058c7e4851e86331a140cf81790612249c22c8929060224ac27393dd28490c26342819f02f224bc47394c512510c06497892d0c861a147988f8d12621f3c0cf8f3d02f2531427f84e312524eec19e902302c650b2132cf31125907b67e089370c82179c49691230f9e3bfc2038f76833f24ec0cf892b03da50c427a892d22461f3c77f940d124907b649d892f09f607b449b8fb50fc2) (ReplayFast.packedGroup 6 0xd40ba910b00621f943f087290d7601fc3168401139e04343a4407f8cde006a02fc33f006100d601a807f006a01540bf801b0bca3cc41788a4c806b05fc19e803502fe006c0f68fc528461f2c3f04035806a0a4c02f84f90016179404f8fc111222cb204fc01b063e05fa02fc17f1156006a01ac17f003600d427d88aa806b006c2f2862b02fe190c34787e11152017c4f8401b801600d410a801b0526027c0bf82b3068605a412f819c813f006c149809f030a1f242f2401b803619047e0817a80373e840bf809f030a006c0ce409f806a0aac10a830302d2027c311805d052605fc2f284fb0c860cf434787e30ef63e7408f82f704761af40ce409f82d200d415e8215032213e404f833102fe52bc0c88035042a0cf433c877d0eee002c27c82b102d617940d08449017243ec25f816702ca1f842d683cb1e2e17148e78609054e1a9c00982930dee04d428d8126813f00d410a819109f2068400583030556447431c8eaf02ba42145f4908a806b05a402a8191033a027c0bf8a4b052613f4321909f0d7a00d43f1823b0ef60aac18186af05ee214488f409f94960a4c32182b3001601541a18191033a05a427e850c80ff292c14940698c7208b49724065804a4f02031c593070e430408b4055a792002a025c37107d10126219842d00cd00ee9db82f6806705dc0054017838237ba008c78d0faa448c0644007802e00cc0d681a9035e001c0d084bb00763a246e68dab013e34bc2379048800f002c00b8033035a07fc0fa9473002e036400393f71c2a091451340078066005c00581f501b2001c0d681ff0022125c74b8fe30caa06849fb91db04d6289a008c017001607d406c84b3002200cc00381af035206b42338dcd1b1636ac697813b229e02148c288330976099c8ed81a0800f153c003403b8066005c0d78e8c80673b1c0058017040600cc00b800b03ea375c05e804b09623aec01d8d3d03563a2a01dc03b1b6a03cc0248467010a015475f84111d7a1264640835d041601fa02ac085176a4aec76186d500221bd473a813f17a9012e8ed947327f20b0c76b89ff07223c1496f403380164ca40194047a652002a019c01703ee36d49dd803308de11d47618ebd077240d2019c033008e2dd41138a610e9a282a023c0a709f207e47cf8d7a806703d452f8b67049e1d346bd40238062002a010c33100c5005e0f7800a802b075c0a080d5028a443c0b4400b802e028c034800b0046011c4b5400b80d2028c00a800b02f200844ab89592246111c24e864309f61f54061877b22a211e2011c069014600cc0108023002a002c0bc805506461f5c3ea87290ee6019402585d721261d241b582211c3e250c86889448097005419187cf1dfe1f543b987d70e52019453f804b10ba190c27d8fa50b5e17ac4a1844722a6038409182bf050101560c0866509ce01542e54069814600cc0348021004600540058179002e25dc4ca89a1224612743ea877321a20dac84989b921a6261c2ef8195015310c48df40a38066199403480150042005c0e2844d12ee25944ca91230fae1ca44a882b3044626e49a18064806701a40108023002a002c0bc801706461f5c3ea87290ee6028c4bb89950066199c84987490c6e0dac11090d113420a2c2e580650a8e387c4a840a3802a002c0bc83230f9e3bfc034802100460714500940d128a47d4193403380d2008401980f480d30084351834500d9012e00a829313362f7c4c44021802e00840b88977002a011c0e2896a808f011c3e78eff002e190c0904047802a005c891896880430054005833100061a8c198806302f2011c1568667004218e4025880f00d23abc75085291bf101a62b68520809733fc07e404788ba0086023804b004218e4034835880970084023804b002e00543118323034225a43eb83e10c563d9495b8fc1067207cc0208065011f17a412a404b802e00540e28976808f00840258017002a071428289768043005404780a3004213b402383310006153c1eb4047802e00544b682a502fd0086051808f057a005c00a8179008e25ac4b682470f32008419189690faa1f3c31587730f12454c91787ab079a02a2023c331008e0682051c4e309ce05e4051827d01f9028e00a83230faa1dcc00b896b02fe25a431590af21a225c4048c36b2125023e27a8091011e06bc0cc81a90006028c01284ea8147024404781af0006153c0d04091802e139c276817914020d14a4f408f89ea18e400b801500ca175c3ce87d70faa1ca43b9808f0136138c4b5817f12d205e4857862b12e24344020836b1c3e08842c3408f802a0f5c0d0405f8c8613ec0f18b00804700543158848802f01940cd8015002e05e418680b70046017c4ca91631285017e00a88a90fc209c42eb830d22461f3c3398f3d05ae017c4a8894509f6508a02fc01522461f543b9862b0bae006401f89a10216454a011c30d03360d2c05b8015002e05e413885d7038a26544a8862b224651343398f9f0536017c9c88193053e25940fb822101460bf44218f55007e0b046fa80b501d6122c76485f3004500fe138829b00be08843ed86c10f9e3cf41898355053e423a00bc00b002b005c186803f038200fc00a86650c460c0c047814b2386468c9e8858305ca3d4201fc017061a005414b803f036a0c0c07380fe807f005c001803f0d5e05e413f84050036))) (q (q (ReplayFast.packedGroup 6 0x26c2db8be9059900fe023801d001a008c005802b007a501c0208b050146175c7e0823f0b6e00047c69335007e2b12020c08f22c602543218040812b2ecc1d4408f85e2278201ec047173600f40f99163144100f601e8a21008e2e6c19f85eb02fa502201ec047007a2e6a043d0b10fae033c2ca40838c6e236a020cfc115d5008e005801d001a00ac53980230082020c518863902ee3f044499421047e18945f485951b623d4408b8d170581020e0238a7711ce3f04530402b8016011c0158a77001a023446189c680570074015805f9122002a015c047003a00ac19c9407098e002a015c0470bd2159c0068659003a002c11f88930b6e0004222862b0baa3e347c987d70faa240c4808b7501461ca47b28773271e09bc14d80d9050a3f0c81287a1041a021c95383e3078a1b7c23180f10d6d00360238235040a0cfc00e802b0456017c11b8f8f0fd21b043f287290c8219940a0826f05360ea411d805d056608e41aa907905fa0adc17b82f306020c3c1a185690019017e0238235067e17ac2ca823b028209bc14d83a9204a190c39782270e4a01741598239061e41e415b402b808e08141398235067e17ac00e814105721d3c14d872306aa0bf402f84e7000203641108749056e4d0c015823880bf011c11a8205067e09cc2f5874f02820a6c1aa8c2d029209dc13c801d0cca017c30482a90542478c18b83a904721f943f18163047609443118f650ef6165417f822701060a9c0ab8fc3046e1ce41c481f0810713d49dd405f808e007411a8205061a17ac02f81410b8a0a6c2db8273067e18348e98227271a05bc1a5405f853e03dc27a83aa803b011c00e830d280e017c00580831f82011c11a82370c820814139830d280e3e3c3f08f1701920c0c1558ff504760ea40a04083808e020c5c38fc10b6e011c53b8b9b0c56448c3eb808f1449020e17880950bce020a04ac2f10b6e2c0432080839f8229ca00ec04700be020c5829407045616dc89187cf1f820072041c05f1f42002a02fc00b017a020c02f81411416025450a4083808e002c05e830d280e020c17880c6810709ec11382cb040a190c84f85eb04e630a43f287e104723d9478b8313053e0c0c0a086bd1f8608ec0598595210a08dc0c190950001017e05e808d0bd6017c041827b16ce175c321817d21ad020e05e808d00be031402380d101e6020c78d40f3853609bc11382cb0c86112ca5487e50fc21ca47c2907905a212fc15b84310b4a18dc79440c5817a017c04685b7017a020c8a392f10455020e2f587d70f9e1ca47b28eff204a3f0c11d8595018a089c1658082818b0a6c13785d712f502f60238235170e16dc05185d7228e1f5c39480bd160a00c4137829b1c3e08843a48b9700124f8415683310672210a05ec047061a501c02385b7046a028c5c3914716ea0aec31587d5017a00fc5cd82710fae3d9439485d714ee0a6c0c185e922d5023e7b28183011d00fe023830d046a164c12293c514ee501c7a180e5007d02f6023844b158a00241508b97271e18dc46d8b9a8107425c11b4037a2723da47df402981f608c200bc3531a41005601b80f3001600541ec851527f605dca6684b9206a05640aa81ef28ca02f40ee82950316070407d87c2802b03f4079800b01c2068400080211e8646b40238037002a031400b93eb01060dc473c8e571d760d4c70181d103aa105200bcf43235a00dc2ed909328ee0c849c490e1042212e401480f9002e055412e82f6802b04f400a833d03ad020e15b82b50222020c09940fd81e6072207cc02f24fa164c12440f380b21abc00580eb8406516a073c05f001500de32680eb0bfa00dc02c8f431fbd00de07585fd1a6a039c01b800122ce4622075c15f077e12e4182822481cf057c1de84b9204e40b49f540dd83ae0a6c0fe40458cce170c8ed402180160084065864701ba4f8401092a10cce46b47a181c90cee476c0d0804503fe40d41088ffd06420b246de404582ea06f402281ba81c307248ed40dd8686002a06cc5d91c3d0086357802081af176c3a485f701ae4cb2068cac504722ab404a8ab681974d5c0e4946a804300840ba902704060d0c9ab93e90566471c2df91e51c123d840608059086e218406840c98472446c11540c385d20a0c20281a48173112427c863e816b16b42da82a1067a05cc18940a7880a08f2051c31b1449027e574801914bd025e536801903e5017e02f8102811b00c4020407f9f42031200dc01b006b002c4498617022d006e0fc8001038642843c98fc5278a07ac0df928903f9004e31c80968003002c000801b2652076a000c07f0fae1ca40058047003600040bf92f113f2151c3d48a530b22387a000c001008e006c01a8b37061a38e45298013166213dc03f814f033e1f3c3978fc50f12474c3d589f927be180c2d694752721004e00d8047006a2cdc529830d1c7212ec5f789f927be0532000c00100fe1f3c79e8293006a002c186801b008e38e4529939f17de058c54e851903410006149800b0036011c2f2816f1662448c3e787890a363cf418688b5117204d47e084b1167a38e4529831504e6474c5f785e902ce059484982a7153a2ce418185c7079612f40098eaf1b8a1bdc000880d024900d618c800a8037002c01a834300350086010808c80ff448c2f2401b803600d401894190c863e84149401b8036) (ReplayFast.packedGroup 6 0x175c1108e1f01e1008e01f803d0056008c14d826f0082061c31c80908083004c3168699044208a43a48040807b004c038803f0bae01d40058513004601bc01e407580e20af4009800d01ea13dc70b8109033e441c00086370e561f3c3c487ab0b6a16942188f29007d01c62338013001a061c03880f5278a385c070800080e300fc00584bb030e4bc401e8013001a008c036c29b029901ae2ef8665004a139c1e982e10126356a032c1b3036e3d3a001c00b00e2000a00fc0b701ee3b22001c06b00160c34046800306620d0c7d0801f067e032c00680031d9206bc0d0843103bd007e7d0801f01ea3e9c06b80090002042408890fe80b703f402d80fe803f002c00f849b226a195c7f085bf00e9007e0059135003e3e84036401f810a007c03291350102004c00682e91d96004c1a18096810b007c03280810026003427a851b049e03b400a8c4f010a3b1204bc0c304d1022605380de803f007c7d38000803f0204009800d09f6190c03285850d1e1f8c3bd801f1f3a076200fc081001a004c0328585226a068c00f82530f92076200fc081001a004c032858509f6190c34787e51eca119c0ba801f004205146ee85eb05f20b3c7e1408583c207a40f38ddd038e35a2040c00b00e3144c035d13500d90196073801280a3438c0d887c2809b025494480868097033408280d50226041a023d085001500e607380ee806f00e401b8f8f208e169c3f08ab91cde2bda01ccb890b9e025a01bc6410bce435c82391608023004401b80390926125c1c8804700a20c149e04039806e00e4023c201001500e601b8011026a082201bc00d00be00e401b875280730684a398391001a10c409c90950022476c5f885c3291a09ac9db8ff4806f004400680131e3e10fc07a8425086210d421c85f30002477402880890baa424c5ec8109001219d487f8b0f18fa04343eb80d300e21d94252852709464ec409a810f0b623794042804c806b003401b80390ea600d407a806509ad00e601b8011001a0b7c01c81a1008e10d421c805100960c1432b404b806e00e40d080252782019a023c74b004a198c9e08f2c8073139c07a40378022003425d80370342177c2189473212a00e40548662807348541da91db18aa1d2201bc4bb001a10fc21284310096000201ac00d079e0b7c1ec8001087e03d4212804b001a0b7c21f8409092e04d40054011806a00440978150802300d400680110002020421885df28e6425409c8129082e0264288821b043a3c9a008c035001a0f840d08047002213d421f800b025a12540878654802300d402380130072076400880370e6a180430780b30212061c3a48637044201aa059c30b0236517c091403981ea43fc009403580f201ec00680b3000200d405e8471007102f6059803503420004006801301ea012c212843f09ea00dc30080e88097003405e801325fe0dac849804b0056010427b8bb880970f1c2ea90ff0096044205ec0130ec61d943c487d71f1a0492059c07323b5011e03d807908e2002a01cc01301ea048487f8e170055006e21d83f3023606ea009c0d10026199401c800107b2006ca0e805d019e03140238015016609bc7ca81030bb61d24172856b042e30ea00dc01300aa003401c801b00be004a033c8930015006e00a801a809347640054039802600a611f800a802701240648067017a012406480130892031c05980390c660a84849874906d6088400581350052000425884f51f7e3c8c3c6849b0e6a01ae7db86548053031c01c80b30e920884319802905fa01ac067402980920324063800b026a00e43a4802904ce476a063c0490192004c048c303001627b415583031fea438c7e0908a8103146c005406780163e84063404988ce0054024800d0d5e0202024c04908ce18cc31780b302060c0c00a82e48093119c00a80bd09ee127402480011be63c8c048810280934f1402485df08ce00e4172874906f6019c8ed811929121652024c49d278a00e465d82e50092022c2e5401994aa006456d40d9824e0362099c515001504ae101813303aa074409541338406068409981ad040207fc84a947327ee072c90a8a270c7a1d22099c1ad040207fc0e9813308620f3c9fb841d242a289c848947704d602b209dcaa51ba504ce10181a0825742540d04061858651cc9fc835f0356018206ec51f06e200fa023c04701b901fe023807e8037011c00d4013808e004a06dc04701b503a602380e8814b011c05240f5808e03d2093c047031902de02380b681a7011c0694081808e020201cc0470071042602381088013011c0044125808e1a5a091c047132904860238996823f011c500411d808e4db2088c04716d1043602389108207011c15a40ff808e2bca07ec04714d103e60238ab481ef011c1a540f3808e1482078c047146903660238abe81a3011c12540cf808e07f2064c04703f1031e02381ea818b011c0eb40bd808e070a059c047037d028e02389d68137011c5094095808e2c2a047c04716f5021e0238a7c8107011c5634041808e2d7a01fc047140d00f60238ae68057011c5a44023808e297200ec4451f1a1f5473693c0801b0074006802b0046002c01e803f0082021c04787e10d76414c28f92f10105023ea0684f50315021e19f85eb012a17fc0434041808e0074006802b0046002c01e803f0146224c28a823f0c2e)) (q (ReplayFast.packedGroup 6 0x164075801e80070304000c00100163e8400140018002000c181863913da0aac16e8fc121163fd407b85bc80030024007833d001e0014003800b000600247e0851b0002068c1269225051d00060018fc100120b1400684f90d221f947b2801101be0a34887800123b6457484a4011801a002427c80a7016a02e2007c00d000e00141298009001e001c005807f0005003e27c826304c2096c00186790f223f040f980cd0c8202e43199119161a010a003c00b00062244003800f001200343f780031f822aec32085e716020762007c009001a001c3f7833d000618b4177890705421f849908f8f0d0e02ac7e08a18800f0014006800900722a1400580031f82146c0f980070002177c2189473212a039c09c8417011600da003c00901ce3c4a002c00b1122000e00780030002002400691390f9e3bfc00284fb01ce3e92002c00f0012003401c800f000a000c00091390f9e3bfc2ea8009002213d408f80e7013e3e3c9f4802102ea0d0c5b5867b0262001a008d40d14bd003e0018001000a0024006800f049e03b4073910e801f000c000800500120034008800f03b100460048005001a0ba400181a1000212740058011002a3bac07390f71d8607ec0f081e703d2376c6e082911acd0046004800d001f039c2c24003800a003421891db000603cc09c85c28007000c07083cf23b610c400785df278a07040089095083a004c00b93b705ce3f7c94a9208802f476c03983cf0862005c7b08e4d250606e40578fdf280a0bca00bc3cf23b6177c17a82fb0c920c147ef920f24fa01dc96f92088027079c02b803b05ca195490a9492802302eca468fdf00764edc814400f8bbe001433380210862172c1e78275001e03cc15992f11f360d0c0459497242a164c027841c801f476c2ef804528e633247ef80ad0311001600280290001001600980110baa001489c87cf1dfe002400c85ed001d004e00883e100060094004805d0566004c09d87cf1dfe002c0c5803109ea5032009c665002d004600280ed0022017400886390012003427d864307c2001400180250cca12ec3b080d5088a006c15180cd013a0cf400787e30fc21dec78b8063239e1ebc029804a80230044004800d09f6001404480cc80230014005803100120034159834304be0352002c011000a002c28981c08023019c01981330786003400180250026424c011800100120044315802709f600ac1b8801c80572bb41788a62804f000c099800b004a0f6430b8117235a53340e484711a29008e27382c2802700cc0018005004a009c00990f50c2e1894229802311b61d2484580468027000c0128013000600940198005005600b43a48301235a4352016d3eb276d00ae95f8593000600940138665017e088c03b807b00fa0eec1b08383005a00bc0158249210900ae09b83070839009e332837309ba4c7c1c180178036088a008c025002a4f02007d15b001900160338003007a114c31280110c720094332800509920b040a98f510466085c1b4859515aa1952002d3c5001e009c0018455004a00147a880fb2346073466b82da800b3d0c0018027007a00ac942862500020094889906b000a0a7425c8b77077e005c080400f804e000c01e802b250a114c3128001057a0094121800f02c2038c01a8d7f2226447483581a7278a3d0c25c80e517fa0e7c1df88830202052417f873b039230f45eb80a11ebe2bbc65b403da35a2f6201ac233235a4f02013c00300ba1154312802b004a199438d805100ca3d448d182f7039a009c121823300f2219a013c625001a009c05880f71e86421421f402b8092139c001802508a60b0c011d3732781006e849801388a64e249e0401180061d2411780692126176c01286650ec20b942298455077a4e240078161206a139c08a801b07a100260018013004618ac89187d50ee600440048665004a00ac3b08445050e003402e82bd006a026c07f84bb002601b407e403580ba0aac15e84bb0006004c00691230faa1dcc315915321a2042c1b5806b000242bc06e809500da021a015c003001200940088013001a008c89187cf1e7a1f543b9862b005600d424e91530016042c0bb8513007a42bc00081c10bbe139c8ec93fb19f23aa416a8625210a50141908258807b0134041403580460044004802b0026448c3eb872901f2023c07e9343013500ae00180250026003489187cf1e7a1f543b9862b212618dc172836b0936434422f80f9088a15c407f928901f900260088013001a008c89187db0d821f543b9862b01ea00ac01a93c5001200f484982e506d60bf408790d100b60a64a3b403d8026003489187cf1e7a1f543bd87730c56023c04a8111010e081c8a940358046004407a811d0026003489187d50ee618ac24d80e108be00041b583711c2e424c047402b8016004c01180f50022448c3ea877300424d5c2df92f100123e6c009862b001a00ac27a90ff000210c4054808b06d64344047402ba6ae17242df82b3068640e40ba91c71f364bc4009800d20c600d40fb812b1f7a0184052863702b60eda008c02b00be03d401180130c56448c3ea8773089200f400487cf1e7a002c01f909306d6117c24d851b002100fe7d080952512036a015c023002618ac89187d50ee6017c07a8449007a1f5c394802a807b18e418193c513da126c9d091248057004c06c80a30e92) (ReplayFast.packedGroup 0 0x402a80011496000435780030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29805 : (runProg 6 (evenMask 217) (s29805,get4 s29805 0) p29805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h91 h96 h103 h106 h116 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4075 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z786 78),(R (R Z5151 u86 86) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1973,Z6186,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z7460 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z175,Z4376,Z175,Z175⟩,⟨(R Z1098 u30 30),(R Z5312 u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2219,Z6458,Z2219,Z2219⟩,⟨Z3208,(R (R Z7728 u46 46) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z427 65),Z4669,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1423 91),Z5567,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2431,(R Z6686 u64 64),Z2431,Z2431⟩,Z3445⟩,⟨⟨(R u78 Z635 78),(R Z4996 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1762 u106 106),Z5817,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2607 u116 116),(R Z7081 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4136 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5173 u86 86),Z864,Z864⟩,⟨(R (R u103 Z2028 103) u119 119),Z6270,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u121 Z2942 121),(R Z7523 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,(R Z4474 u106 106),Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5374 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z6510,Z2249,Z2249⟩,⟨(R u120 Z3292 120),(R (R Z7755 u30 30) u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4731,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,Z5674,Z1479,Z1479⟩,⟨Z2450,(R Z6789 u46 46),Z2450,Z2450⟩,Z3505⟩,⟨⟨(R u78 Z687 78),(R Z5028 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1822 4),Z5862,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7212,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4188 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z942 u27 27),(R Z5229 u87 87),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u120 Z2073 120),Z6328,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3010 57),(R Z7627 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z334,(R Z4560 u106 106),Z334,Z334⟩,⟨Z1302,Z5397,Z1302,Z1302⟩,⟨(R Z2318 u46 46),(R (R Z6562 u30 30) u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,(R Z7786 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4925 u15 15) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z5753 u106 106),Z1568,Z1568⟩,⟨Z2488,(R (R Z6880 u46 46) u64 64),Z2488,Z2488⟩,Z3591⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1865 u116 116),Z6008,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2747 117),(R Z7283 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4285,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z999 68),(R Z5278 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2159 u46 46),Z6374,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7678 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4616,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R Z5545 u106 106),Z1338,Z1338⟩,⟨Z2376,(R Z6646 u116 116),Z2376,Z2376⟩,⟨Z3386,(R Z7835 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z595,(R Z4947 u15 15),Z595,Z595⟩,⟨(R u65 Z1692 65),(R Z5781 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2505,(R Z7015 u64 64),Z2505,Z2505⟩,Z3651⟩,⟨⟨Z747,(R Z5108 u86 86),Z747,Z747⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z7398,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4092 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u96 96),(R Z5157 u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u103 Z2004 103),Z6210,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2922 57),(R Z7478 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4392,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1134,Z5335,Z1134,Z1134⟩,⟨Z2226,Z6474,Z2226,Z2226⟩,⟨Z3231,(R Z7736 u30 30),Z3231,Z3231⟩⟩,⟨⟨Z436,Z4676,Z436,Z436⟩,⟨(R u124 Z1435 124),Z5575,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u103 Z2435 103),(R (R Z6698 u46 46) u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3470⟩,⟨⟨Z640,(R (R Z5012 u15 15) u106 106),Z640,Z640⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,⟨Z2611,(R Z7124 u46 46),Z2611,Z2611⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4156 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5181 u86 86),Z882,Z882⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6286 u116 116),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2951 57),(R Z7535 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4488,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5381 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2266 u60 60),Z6522,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7759 u30 30) u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z523,(R (R Z4907 u15 15) u86 86),Z523,Z523⟩,⟨Z1496,Z5680,Z1496,Z1496⟩,⟨Z2463,(R Z6825 u46 46),Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u78 Z691 78),(R Z5034 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1831 4),Z5966,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z7244 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4206 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z5248 u87 87) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 Z2089 57),(R Z6336 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3091 124),(R Z7647 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4581 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1314 u30 30),Z5417,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2322,Z6578,Z2322,Z2322⟩,⟨Z3353,(R (R Z7793 u46 46) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4930 u15 15) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1598 91),(R Z5760 u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2493,(R Z6916 u64 64),Z2493,Z2493⟩,Z3596⟩,⟨⟨Z735,(R (R Z5067 u86 86) u87 87),Z735,Z735⟩,⟨(R u53 Z1881 53),Z6020,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2751 117),(R Z7290 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4291,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R Z5284 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2190,(R Z6394 u116 116),Z2190,Z2190⟩,⟨Z3158,(R Z7686 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z379 68),Z4632,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),Z5551,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u78 Z2384 78),(R Z6658 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3413,(R Z7841 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4969 u15 15) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1706,Z5790,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3690⟩,⟨⟨Z751,(R Z5114 u86 86),Z751,Z751⟩,⟨(R Z1945 u46 46),Z6122,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7430 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4102 u15 15),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z5163 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u103 Z2010 103),(R Z6220 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2929 57),(R (R Z7484 u46 46) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4402,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1150,Z5354,Z1150,Z1150⟩,⟨(R Z2236 u123 123),(R Z6489 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3235 u64 64),(R (R Z7740 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4691,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1464,Z5586,Z1464,Z1464⟩,⟨Z2440,(R Z6730 u64 64),Z2440,Z2440⟩,Z3477⟩,⟨⟨Z651,(R (R Z5016 u15 15) u106 106),Z651,Z651⟩,⟨(R u103 Z1796 103),Z5837,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2635,(R (R Z7136 u30 30) u64 64),Z2635,Z2635⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4167 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z911 u86 86),(R Z5201 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6306,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u57 Z2955 57),(R Z7561 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4507,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1271 121),Z5385,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2276 124),(R Z6534 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,(R (R (R Z7764 u30 30) u46 46) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4913 u15 15) u86 86),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u78 Z1532 78),Z5686,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6842 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3540⟩,⟨⟨(R u78 Z695 78),(R Z5040 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1837 4),Z5978,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R (R Z7253 u30 30) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4246 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R Z5256 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2125 121),(R Z6344 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),(R Z7656 u46 46),(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4588 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,Z5525,Z1322,Z1322⟩,⟨Z2328,Z6610,Z2328,Z2328⟩,⟨Z3372,(R Z7806 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4936 u15 15) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1614 32),(R Z5766 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2497,(R Z6970 u64 64),Z2497,Z2497⟩,Z3619⟩,⟨⟨Z739,(R Z5079 u86 86),Z739,Z739⟩,⟨(R u117 Z1903 117),Z6054,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),(R Z7357 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4308,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R Z5291 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2197,Z6422,Z2197,Z2197⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7694 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4648,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1384 91),Z5557,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u78 Z2394 78),(R Z6666 u116 116),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3422,(R (R Z7849 u46 46) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z626 78),(R Z4973 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1729,Z5796,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7036 u64 64) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨Z755,(R Z5131 u86 86),Z755,Z755⟩,⟨Z1959,Z6148,Z1959,Z1959⟩,⟨(R u120 Z2901 120),(R Z7444 u30 30),(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5167 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2021 103),Z6236,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2934 121),(R Z7511 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4415,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5358,Z1182,Z1182⟩,⟨(R Z2241 u123 123),(R Z6494 u30 30),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R Z7747 u30 30) u64 64),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R u78 Z472 78),Z4706,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1472 u30 30),(R Z5666 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u103 Z2444 103),Z6761,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3498⟩,⟨⟨(R u78 Z682 78),(R Z5022 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1805,Z5845,Z1805,Z1805⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z7159 u46 46),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4183 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z916 u86 86),(R (R Z5225 u87 87) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6314,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7587 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4511,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z5391,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u106 106),(R Z6550 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3323,(R (R (R Z7768 u30 30) u64 64) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z546,(R (R Z4919 u15 15) u86 86),Z546,Z546⟩,⟨Z1553,Z5697,Z1553,Z1553⟩,⟨Z2484,(R (R Z6846 u30 30) u116 116),Z2484,Z2484⟩,Z3581⟩,⟨⟨(R u78 Z699 78),(R Z5046 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1853 68),Z5994,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z7274 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4258,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R Z5270 u87 87) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2140,Z6354,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4598,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,Z5531,Z1330,Z1330⟩,⟨Z2344,(R Z6622 u116 116),Z2344,Z2344⟩,⟨Z3380,(R Z7823 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z587 68),(R Z4943 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5772 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2501,(R Z6995 u30 30),Z2501,Z2501⟩,Z3641⟩,⟨⟨Z743,(R Z5103 u86 86),Z743,Z743⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6082,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2763 53),(R Z7376 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4312,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5298 u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2212,(R Z6442 u116 116),Z2212,Z2212⟩,⟨Z3204,(R Z7708 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z418 65),Z4656,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5561,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2404,(R Z6676 u46 46),Z2404,Z2404⟩,Z3428⟩,⟨⟨(R u78 Z631 78),(R (R Z4992 u15 15) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1744,Z5805,Z1744,Z1744⟩,⟨Z2582,(R Z7072 u30 30),Z2582,Z2582⟩,Z3718⟩,⟨⟨(R u32 Z777 32),(R Z5137 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1968,(R Z6162 u116 116),Z1968,Z1968⟩,⟨(R u120 (R (R Z2908 u116 116) u119 119) 120),(R (R Z7449 u30 30) u46 46),(R u120 (R (R Z2908 u116 116) u119 119) 120),(R u120 (R (R Z2908 u116 116) u119 119) 120)⟩,(R Z4060 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4076 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z788 78),(R (R Z5152 u86 86) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1974,(R Z6194 u30 30),Z1974,Z1974⟩,⟨(R u57 Z2918 57),(R Z7464 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4382 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1099,Z5328,Z1099,Z1099⟩,⟨Z2220,Z6462,Z2220,Z2220⟩,⟨Z3209,(R (R Z7729 u46 46) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z428 65),Z4671,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5570,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u103 Z2432 103),(R Z6690 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3446⟩,⟨⟨Z637,(R Z4997 u15 15),Z637,Z637⟩,⟨(R Z1763 u106 106),Z5818,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2608 u116 116),Z7087,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4142 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,(R Z5176 u86 86),Z869,Z869⟩,⟨(R (R u103 Z2029 103) u119 119),Z6272,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u121 Z2943 121),(R Z7526 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,Z4478,Z228,Z228⟩,⟨(R u57 Z1244 57),(R Z5375 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2253,Z6512,Z2253,Z2253⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7756 u30 30),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4732,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1481,Z5675,Z1481,Z1481⟩,⟨Z2454,(R Z6796 u30 30),Z2454,Z2454⟩,Z3527⟩,⟨⟨(R u78 Z688 78),(R Z5029 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1825 4),Z5954,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z7224,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4190 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z945 91),(R Z5230 u87 87),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u120 Z2076 120),Z6330,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3011 57),(R (R Z7629 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4564 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1304,Z5401,Z1304,Z1304⟩,⟨(R Z2319 u46 46),(R (R Z6566 u30 30) u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,(R Z7787 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1591 91),(R Z5754 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2489,(R Z6900 u64 64),Z2489,Z2489⟩,Z3593⟩,⟨⟨Z732,(R (R Z5064 u86 86) u87 87),Z732,Z732⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7286 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4287,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R Z5279 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2161 u46 46),Z6378,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4620,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R Z5546 u106 106),Z1339,Z1339⟩,⟨(R u78 Z2378 78),(R Z6650 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3388,(R Z7836 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4950 u15 15),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5782 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2506,(R Z7021 u64 64),Z2506,Z2506⟩,Z3671⟩,⟨⟨Z748,(R Z5109 u86 86),Z748,Z748⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R u117 Z2785 117),Z7406,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4096 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z5158 u86 86),Z811,Z811⟩,⟨(R u103 Z2005 103),Z6212,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2926 57),(R Z7479 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4393,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,Z5338,Z1135,Z1135⟩,⟨Z2228,(R Z6478 u46 46),Z2228,Z2228⟩,⟨(R Z3232 u64 64),(R (R Z7737 u30 30) u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨(R u124 Z1436 124),Z5576,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u103 Z2436 103),(R Z6704 u116 116),(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3471⟩,⟨⟨Z641,(R (R Z5013 u15 15) u106 106),Z641,Z641⟩,⟨(R Z1787 u39 39),Z5826,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2613,(R Z7128 u30 30),Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4158 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z888,(R Z5182 u86 86),Z888,Z888⟩,⟨(R (R Z2055 u39 39) u56 56),Z6294,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2952 57),(R Z7542 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4490,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5382,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2267 u60 60),Z6524,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3302 124),(R Z7760 u30 30),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4909 u15 15) u86 86),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1497,Z5681,Z1497,Z1497⟩,⟨Z2472,(R Z6828 u64 64),Z2472,Z2472⟩,Z3534⟩,⟨⟨(R u78 Z692 78),(R Z5035 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1833 4),Z5970,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2727 53),(R Z7248 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4214 u87 87) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z5249 u87 87),Z970,Z970⟩,⟨(R u57 Z2095 57),Z6338,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3094 124),(R (R Z7648 u30 30) u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4583 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,(R Z5522 u106 106),Z1317,Z1317⟩,⟨Z2323,(R Z6588 u46 46),Z2323,Z2323⟩,⟨Z3355,(R Z7795 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4931 u15 15) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5761 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2494,(R Z6931 u64 64),Z2494,Z2494⟩,Z3613⟩,⟨⟨Z736,(R (R Z5071 u86 86) u87 87),Z736,Z736⟩,⟨(R u53 Z1888 53),(R Z6022 u116 116),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7342 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4294,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z5285 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2194,Z6402,Z2194,Z2194⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7687 u64 64) u116 116),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨(R u91 Z1372 91),Z5552,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2388,(R Z6660 u46 46),Z2388,Z2388⟩,⟨Z3415,(R Z7843 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4970 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1712,Z5791,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7031 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨Z752,(R (R Z5128 u86 86) u106 106),Z752,Z752⟩,⟨(R Z1948 u46 46),(R Z6130 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7433 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4104 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z833,(R Z5164 u86 86),Z833,Z833⟩,⟨(R u103 Z2012 103),Z6222,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2931 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4404,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,Z5355,Z1151,Z1151⟩,⟨(R Z2238 u123 123),(R Z6490 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3237,(R (R Z7744 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z462 u14 14),Z4692,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5663 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u103 Z2441 103),Z6733,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3481⟩,⟨⟨(R u78 Z679 78),(R (R Z5019 u15 15) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u103 Z1797 103),Z5838,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R (R Z2660 u116 116) u119 119) u123 123),(R Z7141 u46 46),(R (R (R Z2660 u116 116) u119 119) u123 123),(R (R (R Z2660 u116 116) u119 119) u123 123)⟩,Z3741⟩⟩,⟨⟨⟨Z35,(R Z4168 u86 86),Z35,Z35⟩,⟨(R Z913 u86 86),(R Z5206 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u103 Z2060 103),Z6308,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2956 57),(R (R Z7562 u46 46) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z281,Z4508,Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5388,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u124 Z2278 124),(R Z6538 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3318,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z532,(R (R Z4914 u15 15) u86 86),Z532,Z532⟩,⟨(R u78 Z1536 78),Z5688,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2481,(R Z6843 u30 30),Z2481,Z2481⟩,Z3563⟩,⟨⟨(R u78 Z696 78),(R Z5041 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1838 4),Z5982,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4248 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z5257 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2126 121),(R Z6346 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7659 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4592,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,Z5526,Z1325,Z1325⟩,⟨Z2330,(R Z6614 u46 46),Z2330,Z2330⟩,⟨Z3373,(R Z7810 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z580 68),(R Z4938 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1623 32),(R Z5767 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2498,(R Z6981 u64 64),Z2498,Z2498⟩,Z3620⟩,⟨⟨Z740,(R Z5081 u86 86),Z740,Z740⟩,⟨(R u117 Z1905 117),(R Z6062 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4309,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),(R Z5293 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7696 u30 30) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5558,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2395 u106 106),(R Z6670 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3424,(R (R Z7850 u46 46) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z627 78),(R Z4974 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1734,Z5800,Z1734,Z1734⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,Z3710⟩,⟨⟨Z756,(R Z5132 u86 86),Z756,Z756⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨(R u120 Z2905 120),(R Z7445 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R (R Z4054 u15 15) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4122 u86 86) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5170 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u103 Z2024 103) u119 119),Z6238,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u121 Z2939 121),(R Z7512 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4416,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),Z5361,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨(R Z3260 u123 123),(R (R Z7750 u30 30) u46 46),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u78 Z478 78),Z4707,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1475,(R Z5667 u106 106),Z1475,Z1475⟩,⟨(R u103 Z2445 103),Z6781,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3500⟩,⟨⟨(R u78 Z683 78),(R Z5023 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1808 103),Z5846,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2670,(R Z7163 u46 46),Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4185 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R Z5226 u87 87),Z917,Z917⟩,⟨(R u120 Z2068 120),Z6318,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2977 121),(R (R Z7596 u30 30) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u103 Z316 103),Z4512,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u121 Z1280 121),Z5392,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6552 u30 30),Z2295,Z2295⟩,⟨Z3331,(R Z7772 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4920 u15 15) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1555 32),Z5700,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2485,(R (R Z6847 u30 30) u64 64),Z2485,Z2485⟩,Z3585⟩,⟨⟨(R u78 Z700 78),(R Z5049 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1857 68),Z5998,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z7275,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4274 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R Z5275 u87 87) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4600,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R Z5542 u106 106),Z1331,Z1331⟩,⟨Z2345,(R Z6626 u64 64),Z2345,Z2345⟩,⟨Z3382,(R Z7827 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z589 68),(R Z4944 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1659,(R Z5773 u106 106),Z1659,Z1659⟩,⟨Z2502,(R (R Z6997 u30 30) u46 46),Z2502,Z2502⟩,Z3642⟩,⟨⟨Z744,(R (R Z5105 u86 86) u106 106),Z744,Z744⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6086 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7388 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4373,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,(R Z5301 u87 87),Z1082,Z1082⟩,⟨Z2215,(R Z6446 u64 64),Z2215,Z2215⟩,⟨Z3205,(R Z7719 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z421 65),Z4665,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5564,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2407,Z6678,Z2407,Z2407⟩,Z3430⟩,⟨⟨(R u78 Z632 78),(R Z4993 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,Z5806,Z1750,Z1750⟩,⟨Z2585,Z7076,Z2585,Z2585⟩,Z3719⟩,⟨⟨(R u32 Z778 32),(R (R Z5148 u86 86) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1970,Z6174,Z1970,Z1970⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z7450 u30 30),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩,(R Z4066 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4084 u15 15) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,(R (R Z5155 u86 86) u106 106),Z791,Z791⟩,⟨Z1975,Z6202,Z1975,Z1975⟩,⟨(R u57 Z2920 57),(R Z7467 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4384 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),Z5332,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2222,Z6466,Z2222,Z2222⟩,⟨Z3211,(R Z7733 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),Z4672,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5571,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2433,(R Z6692 u46 46),Z2433,Z2433⟩,Z3447⟩,⟨⟨Z638,(R Z5000 u15 15),Z638,Z638⟩,⟨(R Z1764 u106 106),Z5821,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2609 u116 116),(R Z7091 u46 46),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4150 u86 86) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R Z5177 u86 86),Z875,Z875⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7528 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z244,Z4480,Z244,Z244⟩,⟨(R u57 Z1245 57),(R Z5376 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2255,(R Z6518 u46 46),Z2255,Z2255⟩,⟨(R u124 Z3296 124),(R (R Z7757 u30 30) u116 116),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4904 u15 15) u86 86) u87 87),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1487,Z5678,Z1487,Z1487⟩,⟨Z2459,Z6798,Z2459,Z2459⟩,Z3528⟩,⟨⟨(R u78 Z689 78),(R Z5030 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1827 4),Z5958,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z7235,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R Z4198 u87 87),Z88,Z88⟩,⟨(R u91 Z952 91),(R Z5233 u87 87),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2083,Z6332,Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z7642 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4566 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),Z5402,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z6568 u30 30) u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,(R Z7790 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4928 u15 15) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1592 91),(R Z5755 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2491,(R Z6907 u30 30),Z2491,Z2491⟩,Z3594⟩,⟨⟨Z733,(R (R Z5065 u86 86) u87 87),Z733,Z733⟩,⟨(R u53 Z1877 53),(R Z6014 u46 46),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2749 117),(R Z7287 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4288,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z5280 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2162 u46 46),Z6382,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7682 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4624,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z5549 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2382,Z6654,Z2382,Z2382⟩,⟨Z3390,(R Z7837 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z618,(R Z4951 u15 15),Z618,Z618⟩,⟨(R u65 Z1700 65),(R Z5788 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3675⟩,⟨⟨Z749,(R Z5110 u86 86),Z749,Z749⟩,⟨Z1936,Z6114,Z1936,Z1936⟩,⟨(R u117 Z2787 117),(R Z7407 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4098 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5159 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2007 103),Z6214,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2927 57),(R Z7482 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z193 1),Z4396,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1137,Z5339,Z1137,Z1137⟩,⟨Z2230,Z6482,Z2230,Z2230⟩,⟨(R Z3233 u64 64),(R Z7738 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z450,Z4689,Z450,Z450⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨Z2437,(R Z6708 u64 64),Z2437,Z2437⟩,Z3472⟩,⟨⟨Z644,(R (R Z5014 u15 15) u106 106),Z644,Z644⟩,⟨(R Z1788 u39 39),Z5827,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2622,(R Z7132 u30 30),Z2622,Z2622⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4160 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R Z5192 u86 86),Z899,Z899⟩,⟨(R u103 Z2057 103),Z6298,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2953 57),(R Z7545 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4491,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1268 121),Z5383,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2268 u60 60),(R Z6526 u116 116),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u120 Z3304 120),(R (R Z7762 u30 30) u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z526,(R (R (R Z4911 u15 15) u86 86) u106 106),Z526,Z526⟩,⟨Z1498,Z5682,Z1498,Z1498⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6835 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3536⟩,⟨⟨(R u78 Z693 78),(R Z5036 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1834 4),Z5972,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z7251 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4224 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z5250 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2121 121),Z6340,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3097 124),(R Z7649 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4584 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,Z5523,Z1319,Z1319⟩,⟨Z2325,Z6602,Z2325,Z2325⟩,⟨Z3357,(R Z7802 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4932 u15 15) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1611 32),(R Z5762 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2495,(R Z6945 u64 64),Z2495,Z2495⟩,Z3614⟩,⟨⟨Z737,(R (R Z5072 u86 86) u87 87),Z737,Z737⟩,⟨(R u53 Z1891 53),Z6042,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,(R Z7353 u30 30),Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4296,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1023,(R Z5287 u87 87),Z1023,Z1023⟩,⟨Z2195,Z6406,Z2195,Z2195⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7688 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4645,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),Z5553,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u78 Z2389 78),Z6662,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3417,(R (R Z7845 u46 46) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4971 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1720,Z5794,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨Z753,(R Z5129 u86 86),Z753,Z753⟩,⟨(R Z1949 u46 46),Z6138,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2899 120),(R Z7440 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4116 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5165 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2014 103),Z6224,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2932 121),(R Z7487 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4413,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,Z5356,Z1153,Z1153⟩,⟨(R Z2239 u123 123),(R Z6491 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3247,(R Z7745 u30 30),Z3247,Z3247⟩⟩,⟨⟨Z464,Z4702,Z464,Z464⟩,⟨(R Z1470 u30 30),(R Z5664 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u103 Z2442 103),Z6734,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3488⟩,⟨⟨(R u78 Z680 78),(R (R Z5020 u15 15) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z1802 103),Z5841,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R (R Z2661 u116 116) u119 119) u123 123),(R Z7148 u46 46),(R (R (R Z2661 u116 116) u119 119) u123 123),(R (R (R Z2661 u116 116) u119 119) u123 123)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4170 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R Z5207 u87 87),Z914,Z914⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6310 u30 30),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7563 u46 46) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4509,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5389,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u124 Z2285 124),(R Z6546 u30 30),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3319,(R (R Z7766 u30 30) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4915 u15 15) u86 86),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u78 Z1545 78),Z5691,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2482,(R (R Z6844 u30 30) u46 46),Z2482,Z2482⟩,Z3566⟩,⟨⟨(R u78 Z697 78),(R Z5042 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u68 Z1848 68),Z5986,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z7261 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4250 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5268 u87 87) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2128 121),(R Z6348 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),Z7662,(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4593,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,Z5527,Z1326,Z1326⟩,⟨Z2334,Z6618,Z2334,Z2334⟩,⟨Z3375,(R (R Z7814 u46 46) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R Z4940 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5768 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2499,(R Z6991 u64 64),Z2499,Z2499⟩,Z3635⟩,⟨⟨Z741,(R Z5082 u86 86),Z741,Z741⟩,⟨(R u117 Z1907 117),Z6070,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z5296 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2207,Z6430,Z2207,Z2207⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7701 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4652,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5559,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2401,(R Z6672 u64 64),Z2401,Z2401⟩,⟨Z3425,(R (R (R Z7851 u46 46) u64 64) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z628 78),(R Z4977 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1735,Z5801,Z1735,Z1735⟩,⟨Z2576,(R Z7043 u30 30),Z2576,Z2576⟩,Z3712⟩,⟨⟨Z757,(R Z5133 u86 86),Z757,Z757⟩,⟨Z1963,(R Z6154 u46 46),Z1963,Z1963⟩,⟨(R u120 (R (R Z2906 u116 116) u119 119) 120),(R Z7447 u30 30),(R u120 (R (R Z2906 u116 116) u119 119) 120),(R u120 (R (R Z2906 u116 116) u119 119) 120)⟩,(R (R Z4056 u15 15) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4126 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z5171 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6254 u30 30),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u121 Z2940 121),(R Z7518 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4418,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5362,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2243,Z6502,Z2243,Z2243⟩,⟨(R (R Z3263 u119 119) u123 123),(R (R Z7753 u30 30) u64 64),(R (R Z3263 u119 119) u123 123),(R (R Z3263 u119 119) u123 123)⟩⟩,⟨⟨(R Z490 u106 106),Z4708,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,(R Z5670 u106 106),Z1476,Z1476⟩,⟨Z2446,(R Z6783 u30 30),Z2446,Z2446⟩,Z3501⟩,⟨⟨(R u78 Z684 78),(R Z5024 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1815,Z5852,Z1815,Z1815⟩,⟨(R Z2690 u60 60),(R (R Z7169 u46 46) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4186 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z938 u27 27),(R Z5227 u87 87),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u120 Z2070 120),Z6322,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2979 121),(R Z7611 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4554 u106 106),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1288,Z5395,Z1288,Z1288⟩,⟨Z2310,(R (R Z6554 u30 30) u46 46),Z2310,Z2310⟩,⟨Z3335,(R Z7778 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4921 u15 15) u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1557 32),Z5701,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2486,(R Z6852 u46 46),Z2486,Z2486⟩,Z3586⟩,⟨⟨(R u78 Z701 78),(R Z5056 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z7279 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4278,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R (R Z5276 u87 87) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2152,(R Z6362 u30 30),Z2152,Z2152⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7674 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4604,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R Z5543 u106 106),Z1336,Z1336⟩,⟨Z2346,Z6634,Z2346,Z2346⟩,⟨Z3384,(R (R Z7829 u46 46) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z590 68),(R Z4945 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R Z5777 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2503,(R (R Z7000 u30 30) u64 64),Z2503,Z2503⟩,Z3644⟩,⟨⟨Z745,(R Z5106 u86 86),Z745,Z745⟩,⟨(R u117 Z1914 117),(R Z6094 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7391 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4374,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R Z5302 u87 87),Z1088,Z1088⟩,⟨Z2216,Z6450,Z2216,Z2216⟩,⟨Z3206,(R Z7723 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z422 65),Z4667,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,Z5565,Z1394,Z1394⟩,⟨Z2413,Z6680,Z2413,Z2413⟩,Z3441⟩,⟨⟨(R u78 Z633 78),(R Z4994 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1760 u106 106),Z5809,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2605,Z7077,Z2605,Z2605⟩,Z3722⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5149 u86 86) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1971,Z6176,Z1971,Z1971⟩,⟨(R u120 (R (R Z2910 u116 116) u119 119) 120),(R (R Z7452 u30 30) u64 64),(R u120 (R (R Z2910 u116 116) u119 119) 120),(R u120 (R (R Z2910 u116 116) u119 119) 120)⟩,(R Z4068 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4088 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z799 78),(R (R Z5156 u86 86) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1976,Z6206,Z1976,Z1976⟩,⟨(R u57 Z2921 57),(R Z7475 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4388,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1101 u30 30),Z5333,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2224,Z6470,Z2224,Z2224⟩,⟨Z3228,(R Z7735 u30 30),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z431 65),Z4674,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5572,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2434,(R (R Z6694 u46 46) u116 116),Z2434,Z2434⟩,Z3469⟩,⟨⟨Z639,(R Z5001 u15 15),Z639,Z639⟩,⟨Z1765,Z5822,Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z7117 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4154 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R Z5178 u86 86),Z879,Z879⟩,⟨(R Z2052 u39 39),Z6284,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7530 u30 30) u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z249 u14 14),Z4484,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5380 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2264,(R Z6520 u46 46),Z2264,Z2264⟩,⟨(R u120 Z3298 120),(R (R Z7758 u30 30) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4905 u15 15) u86 86),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1495,Z5679,Z1495,Z1495⟩,⟨Z2461,Z6823,Z2461,Z2461⟩,Z3530⟩,⟨⟨(R u78 Z690 78),(R Z5031 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1828 4),Z5962,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z7237 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4200 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z958 91),(R Z5234 u87 87),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2086 57),(R Z6334 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3090 124),(R Z7643 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4567 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),Z5407,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2321,Z6570,Z2321,Z2321⟩,⟨Z3352,(R Z7791 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4929 u15 15) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1595,(R Z5759 u106 106),Z1595,Z1595⟩,⟨Z2492,Z6914,Z2492,Z2492⟩,Z3595⟩,⟨⟨Z734,(R (R Z5066 u86 86) u87 87),Z734,Z734⟩,⟨(R u53 Z1879 53),Z6018,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4290,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R Z5283 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2189,(R Z6386 u46 46),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7684 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4626,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1369 91),(R Z5550 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u78 Z2383 78),Z6656,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3412,(R (R Z7839 u46 46) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z619,(R Z4967 u15 15),Z619,Z619⟩,⟨(R u65 Z1703 65),Z5789,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7027 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3677⟩,⟨⟨Z750,(R Z5113 u86 86),Z750,Z750⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z7428,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4100 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5160 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z2008 103),(R Z6218 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2928 57),(R Z7483 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4398,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R Z5353 u106 106),Z1146,Z1146⟩,⟨Z2233,(R Z6486 u116 116),Z2233,Z2233⟩,⟨(R Z3234 u64 64),(R (R Z7739 u30 30) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z456,Z4690,Z456,Z456⟩,⟨Z1459,Z5580,Z1459,Z1459⟩,⟨(R u103 Z2438 103),(R (R Z6710 u64 64) u116 116),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3475⟩,⟨⟨Z645,(R (R Z5015 u15 15) u106 106),Z645,Z645⟩,⟨Z1789,Z5830,Z1789,Z1789⟩,⟨Z2623,(R (R Z7133 u30 30) u46 46),Z2623,Z2623⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4161 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R (R Z5198 u87 87) u106 106),Z905,Z905⟩,⟨(R u103 Z2058 103),Z6302,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2954 57),(R Z7553 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4505,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),Z5384,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2274 124),(R Z6530 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7763 u30 30) u46 46),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4912 u15 15) u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6839 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3538⟩,⟨⟨(R u78 Z694 78),(R Z5037 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1836 4),Z5974,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7252 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4230 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z5251 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2123 121),(R Z6342 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R (R Z7651 u30 30) u64 64),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4586 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,Z5524,Z1320,Z1320⟩,⟨Z2326,Z6606,Z2326,Z2326⟩,⟨Z3359,Z7803,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4935 u15 15) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1612 32),(R Z5763 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2496,(R Z6958 u64 64),Z2496,Z2496⟩,Z3615⟩,⟨⟨Z738,(R Z5076 u86 86),Z738,Z738⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6050,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2758 53),(R Z7356 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4306,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z5290 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7693 u30 30) u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4647,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),Z5554,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u78 Z2390 78),Z6664,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3420,(R Z7847 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4972 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1726,Z5795,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨Z754,(R Z5130 u86 86),Z754,Z754⟩,⟨Z1951,Z6146,Z1951,Z1951⟩,⟨(R u120 Z2900 120),(R Z7443 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,(R (R Z4050 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4118 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5166 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2016 103),(R Z6226 u116 116),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2933 121),(R Z7502 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4414,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1154,Z5357,Z1154,Z1154⟩,⟨(R Z2240 u123 123),(R Z6492 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3258 u119 119) u123 123),(R (R Z7746 u30 30) u116 116),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R Z466 u14 14),Z4704,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5665 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2443,Z6742,Z2443,Z2443⟩,Z3491⟩,⟨⟨(R u78 Z681 78),(R Z5021 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u103 Z1803 103),Z5842,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7151 u64 64),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z915 u86 86),(R Z5223 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z6312 u30 30),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7577 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z304 u39 39),Z4510,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5390,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u124 Z2287 124),(R Z6548 u30 30),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3321,(R (R Z7767 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z541,(R (R Z4916 u15 15) u86 86),Z541,Z541⟩,⟨(R (R Z1548 u86 86) u96 96),Z5692,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2483,(R Z6845 u30 30),Z2483,Z2483⟩,Z3568⟩,⟨⟨(R u78 Z698 78),(R Z5045 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1851 68),(R Z5990 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z7269,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4252 u87 87),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z984 4),(R (R Z5269 u87 87) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2131 u106 106),Z6350,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z7663 u46 46),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4596,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z5530,Z1328,Z1328⟩,⟨Z2342,Z6620,Z2342,Z2342⟩,⟨Z3376,(R Z7816 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4942 u15 15) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5769 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2500,(R Z6992 u30 30),Z2500,Z2500⟩,Z3637⟩,⟨⟨Z742,(R Z5087 u86 86),Z742,Z742⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6078,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2762 53),(R Z7366 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4311,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z5297 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2210,(R Z6434 u46 46),Z2210,Z2210⟩,⟨Z3200,(R Z7704 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z415 65),Z4655,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5560,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2402,(R Z6674 u46 46),Z2402,Z2402⟩,Z3427⟩,⟨⟨(R u78 Z629 78),(R Z4978 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1738,Z5802,Z1738,Z1738⟩,⟨Z2581,Z7048,Z2581,Z2581⟩,Z3713⟩,⟨⟨Z758,(R Z5136 u86 86),Z758,Z758⟩,⟨Z1965,Z6160,Z1965,Z1965⟩,⟨(R u120 (R (R Z2907 u116 116) u119 119) 120),(R Z7448 u30 30),(R u120 (R (R Z2907 u116 116) u119 119) 120),(R u120 (R (R Z2907 u116 116) u119 119) 120)⟩,(R Z4058 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4134 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5172 u86 86),Z859,Z859⟩,⟨(R (R u103 Z2027 103) u119 119),Z6262,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u121 Z2941 121),(R Z7522 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4420,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,(R Z5373 u106 106),Z1235,Z1235⟩,⟨Z2247,Z6506,Z2247,Z2247⟩,⟨(R u124 Z3291 124),(R Z7754 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z493,Z4730,Z493,Z493⟩,⟨Z1478,(R Z5671 u106 106),Z1478,Z1478⟩,⟨(R u103 Z2447 103),Z6787,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3503⟩,⟨⟨(R u78 Z685 78),(R Z5027 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨(R (R Z2691 u56 56) u60 60),Z7197,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4187 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z941 u27 27),(R Z5228 u87 87),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u120 Z2072 120),Z6326,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2981 121),(R Z7623 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4556 u106 106),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1296,Z5396,Z1296,Z1296⟩,⟨(R Z2316 u46 46),(R Z6560 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,(R Z7783 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4923 u15 15) u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1562 32),Z5707,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2487,(R Z6859 u46 46),Z2487,Z2487⟩,Z3589⟩,⟨⟨(R u78 Z702 78),(R (R Z5059 u86 86) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u68 Z1862 68),Z6006,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z7280,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4284,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z5277 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2157 u46 46),Z6370,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7677 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4613,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z5544 u106 106),Z1337,Z1337⟩,⟨Z2347,(R Z6638 u46 46),Z2347,Z2347⟩,⟨Z3385,(R Z7833 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z592 68),(R Z4946 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5778 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2504,(R Z7005 u46 46),Z2504,Z2504⟩,Z3647⟩,⟨⟨Z746,(R Z5107 u86 86),Z746,Z746⟩,⟨(R u117 Z1917 117),(R Z6098 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7394 u46 46) u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4375,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1095,(R Z5305 u87 87),Z1095,Z1095⟩,⟨Z2217,(R Z6454 u30 30),Z2217,Z2217⟩,⟨Z3207,(R Z7727 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z424 65),Z4668,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5566,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u103 Z2429 103),(R Z6682 u116 116),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3443⟩,⟨⟨(R u78 Z634 78),(R Z4995 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1761,Z5816,Z1761,Z1761⟩,⟨Z2606,(R Z7078 u46 46),Z2606,Z2606⟩,Z3725⟩,⟨⟨(R u78 Z785 78),(R (R Z5150 u86 86) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1972,Z6182,Z1972,Z1972⟩,⟨(R u57 Z2914 57),(R Z7457 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4073 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29805 ok29805)
