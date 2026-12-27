import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38448 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 1153030367398641702) (lf 90117)) (node (lf 12013838499) (lf 1144052852743716988) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 1144009971320176686) (lf 8523341883) (lf 8523341883)) (node (lf 17248821465) (lf 855785090914435128) (lf 17248821465) (lf 17248821465))) (node (node (lf 1138699) (lf 3178841) (lf 1044953873557159998) (lf 1138699)) (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7896134315035445444742) (lf 1135009369001164858) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 1153002877996924942) (lf 2056363) (lf 2056363))) (node (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (node (lf 7583703081) (lf 983152) (lf 7583703081) (lf 7583703081)) (node (lf 123158994157712) (lf 1135024762163953750) (lf 123158994157712) (lf 123158994157712)) (node (lf 1728691) (lf 1044936278552281108) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1144009971790233646) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639541) (lf 810742498443296812) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 792716004433461270) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304358953151) (lf 1153022670011826202) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204363) (lf 3522863) (lf 1044938479454617648) (lf 1204363)) (node (lf 810740302977712260) (lf 139648580960286) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139650795946142) (lf 9371783757939645825076) (lf 139650795946142) (lf 139650795946142)) (node (lf 13134604257418382426148) (lf 972880880249536572) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 116562057658446) (lf 130304812916909) (lf 130304812916909)) (node (lf 1777865) (lf 954876378217087054) (lf 1777865) (lf 1777865)) (node (lf 15906480301) (lf 6789122473134578204686) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 14228168788) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 7527109338470707314718) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 138546787582052) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908508340) (lf 1153006177068728342) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 52229017165851) (lf 1135009369605242938) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 9298086849239174463532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627771322520) (lf 124804905287706) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195139) (lf 792721501656055840) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3506491) (lf 7010609525898806263864) (lf 188423)) (node (lf 2751782949) (lf 98967723868206) (lf 2751782949) (lf 2751782949)) (node (lf 5033730115) (lf 1144013269855060020) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 140751984681048) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370651179753903570950) (lf 3285391) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 14228062292) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167947789) (lf 1135020364117442638) (lf 5167947789) (lf 5167947789)) (node (lf 17114718383) (lf 1044936278149627918) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 8265105202209998159902) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109332) (lf 1022418279878557708) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988264583256) (lf 7010591492808599076886) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 52231030431759) (lf 963886877550231636) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 1144008871808630828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402701) (lf 846766896543399972) (lf 8389402701) (lf 8389402701)) (node (lf 3260685) (lf 1153029267484344352) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 1044953873154506808) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 113261777895476) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 927843783860142138) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811051) (lf 6789194529629104635916) (lf 811051) (lf 811051))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 16912449626) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 1135023662652391508) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 94566926385196) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1134993975838375966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1022418280012775438) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 6493974574551758274586) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771350710796430) (lf 8926396506) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551150198964) (lf 927837186790375470) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232909938719) (lf 1022420481317765168) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227927) (lf 1044939578160955428) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 6936804530807277813808) (lf 155659)) (node (lf 8338730055520019054755) (lf 102265185058846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228243487) (lf 9298194936729743179822) (lf 4228243487) (lf 4228243487)) (node (lf 140752589619360) (lf 101161714303032) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 2885902347) (lf 3342681) (lf 140750642462788) (lf 2885902347)) (node (lf 33538124849165) (lf 12483231802) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 6789077437138304417806) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 10604306462) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526737) (lf 17046683768) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 7517012058) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 1153025968144105492) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426501148682) (lf 963869285229969460) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8120639541) (lf 837764096207568940) (lf 8120639541) (lf 8120639541)) (node (lf 123709622509781) (lf 1022425977131155478) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445881521099734106302) (lf 1153025968546758682) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1044939578966261808) (lf 1597587)) (node (lf 6912548903) (lf 112161729380396) (lf 6912548903) (lf 6912548903)) (node (lf 4228325425) (lf 927840486801653812) (lf 4228325425) (lf 4228325425)) (node (lf 13208400242012121219110) (lf 140750105632828) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887797121270128132100) (lf 3457381) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812884109) (lf 13825245262) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 963883577471844430) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 1044923084009897998) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840614172431630340) (lf 1089626) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 7822347315643144585246) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 1144040757646000230) (lf 5973385237) (lf 5973385237)) (node (lf 8121147479) (lf 7010483406417541988374) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121423) (lf 112159112249420) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559987) (lf 954857687056285740) (lf 105016045559987) (lf 105016045559987)) (node (lf 6107586587) (lf 1022408385615937568) (lf 6107586587) (lf 6107586587)) (node (lf 3514795) (lf 7010591498306157215776) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1153024871048380472) (lf 1237127)) (node (lf 3825541157) (lf 116559910174766) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1144013269855141940) (lf 13624729795) (lf 13624729795)) (node (lf 128108541313192) (lf 17181728862) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049777679) (lf 123159664394326) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 963886876006727764) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171696) (lf 855762000834707470) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 711652314142883974) (lf 17046683655) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 9371909846634584522782) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1022425976460066828) (lf 1761367) (lf 1761367)) (node (lf 1693419988130136120) (lf 1044936278686498838) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 105014166282395) (lf 116557158940756) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107771) (lf 1135001672419835948) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034775) (lf 1022413883576811558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 127554087010336) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3260743) (lf 140753059119160) (lf 1646727)) (node (lf 3154468875) (lf 123157382692916) (lf 3154468875) (lf 3154468875)) (node (lf 954875284611965060) (lf 954865383100809274) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1958125) (lf 7231952416195958210572) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3187075) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 15033303136) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893214409) (lf 1135024762163773526) (lf 13893214409) (lf 13893214409)) (node (lf 2007267) (lf 1153009475469443092) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 1144008872412823596) (lf 10268893333) (lf 10268893333)) (node (lf 4228325415) (lf 7527055302971760164908) (lf 4228325415) (lf 4228325415)) (node (lf 118211661586583) (lf 124804099981326) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 720660609083113498) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830161) (lf 123154228772960) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 7896161322331974303790) (lf 516155) (lf 516155)) (node (lf 69825364418639) (lf 1022421580829409328) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 7010555472807673069606) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 828759094768107568) (lf 548883)) (node (lf 88253503491431971867082756) (lf 117658348077086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 1144009971320422446) (lf 105015911243935) (lf 105015911243935)) (node (lf 811075) (lf 140752723574840) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3473755) (lf 140753059233862) (lf 11476770955)) (node (lf 103915728511147) (lf 117661435084876) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286981) (lf 963882476483821644) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 1044917586451677198) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 97318457376912) (lf 9297933719155262193694) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 139646433362010) (lf 14295916739) (lf 14295916739)) (node (lf 8389566549) (lf 140753058824212) (lf 8389566549) (lf 8389566549))) (node (node (lf 86871821664394) (lf 98964972961844) (lf 86871821664394) (lf 86871821664394)) (node (lf 101716906541208) (lf 8265060173910305767468) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509721) (lf 1022405086678351898) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304359002337) (lf 140753058873370) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 172037) (lf 3408183) (lf 7969885249331675054128) (lf 172037)) (node (lf 127005338443943) (lf 11543461932) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094107681) (lf 954862084565925940) (lf 4094107681) (lf 4094107681)) (node (lf 135805324288167) (lf 127558584139844) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 774698310208405636) (lf 3424615) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 138552290541646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 113257214591054) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 6936768483318561112078) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 1089636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834773) (lf 9298086841542593069086) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530389) (lf 1022395190134030348) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040503) (lf 1153009475603660822) (lf 1040503) (lf 1040503))) (node (node (lf 34636696870935) (lf 1135019265209892940) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648923) (lf 963864885774172204) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305365) (lf 1022420480244023328) (lf 6510305365) (lf 6510305365)) (node (lf 3211529) (lf 7969840204539308245024) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204807) (lf 3473729) (lf 1153025970560024632) (lf 204807)) (node (lf 12416524455) (lf 11677761582) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 1135006070466347060) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 5903597691702104670220) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 3391859) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 14362280022) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1135023662652145748) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 127552879050766) (lf 974965) (lf 974965))) (node (node (lf 963857191810515078) (lf 1134993976442454046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 1134993975838195742) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317923927) (lf 140752723214348) (lf 65427317923927) (lf 65427317923927)) (node (lf 1007675) (lf 7969849206241004863510) (lf 1007675) (lf 1007675))) (node (node (lf 87421577519247) (lf 1144030862511161428) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107765) (lf 7822257252446690033710) (lf 8389107765) (lf 8389107765)) (node (lf 53332690001999) (lf 1022421580158320678) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 6936768495413189017636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646725) (lf 3359055) (lf 972880879913992252) (lf 1646725)) (node (lf 11611234467) (lf 12080578612) (lf 11611234467) (lf 11611234467)) (node (lf 98530627489893313900199942) (lf 9298122885732774887482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 1044939576550342668) (lf 1941675) (lf 1941675))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 917604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101190289) (lf 1035945568885309526) (lf 15101190289) (lf 15101190289)) (node (lf 2023651) (lf 6936768486617095995412) (lf 2023651) (lf 2023651))) (node (node (lf 10805780629) (lf 927837189676056622) (lf 10805780629) (lf 10805780629)) (node (lf 4228276247) (lf 8264925065921484406828) (lf 4228276247) (lf 4228276247)) (node (lf 1108004270019068054) (lf 1022413882368851988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 6936768489915630878746) (lf 2089087) (lf 2089087))) (node (node (lf 88521290481808) (lf 138547391594596) (lf 88521290481808) (lf 88521290481808)) (node (lf 516143) (lf 963865983809404974) (lf 516143) (lf 516143)) (node (lf 105784551419033653416149022) (lf 1022435874480783408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359007) (lf 7010591501604692099110) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 7231970450385677025328) (lf 1204357)) (node (lf 99517145063587) (lf 126454441230366) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015844126878) (lf 837768492777685044) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 1022421581634715708) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 3162463) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 13691125836) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 112158239916108) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 7010456380421731205134) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 6862999530218191224862) (lf 3959857203) (lf 3959857203)) (node (lf 963886882651390098) (lf 9298194964217533874272) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852433461) (lf 7010456384819777716246) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 102263507599418) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 9371864818334892130348) (lf 33539064487963) (lf 33539064487963)) (node (lf 8265118743802991411352) (lf 1022418280818081818) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304291885280) (lf 6789194540624220913696) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1220741) (lf 3359035) (lf 1153040263674527792) (lf 1220741)) (node (lf 1035920284480454790) (lf 11543642156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441185969646010400) (lf 98962758123572) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 135805189808295) (lf 127558584156230) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828891648401540) (lf 3359083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349415) (lf 123159530176596) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893198019) (lf 9371954909019137376334) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 1153018271159943182) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813060) (lf 1089648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538661720085) (lf 8265096195010743402526) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 1022405085738827788) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 7010555464011580047382) (lf 17114783975) (lf 17114783975))) (node (node (lf 52231030431771) (lf 113258623959118) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 94566053789740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389353557) (lf 127558583844896) (lf 8389353557) (lf 8389353557)) (node (lf 3326217) (lf 7969849211738563002400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3195205) (lf 7969885253729721565240) (lf 598033)) (node (lf 15637749925) (lf 138550143057966) (lf 15637749925) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 918836585276473402) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 819290) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920488879339945998) (lf 1035944470044786772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974947) (lf 6789077440436839301140) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 954857687928700972) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 86868935606302) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 1022405085873045518) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 1153040261929697302) (lf 2072701) (lf 2072701))) (node (node (lf 720663361889681550) (lf 117656670568534) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100906021045) (lf 9297996778346138517550) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 828759095103651888) (lf 53332689936415) (lf 53332689936415)) (node (lf 3293461) (lf 7231952429390097743908) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384601) (lf 3359063) (lf 140753059151932) (lf 1384601)) (node (lf 12550791339) (lf 113262180548666) (lf 12550791339) (lf 12550791339)) (node (lf 118211393151171) (lf 1008908578629353530) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 5903624714399380570126) (lf 1958059) (lf 1958059))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 3288719405) (lf 15435956326) (lf 3288719405) (lf 3288719405)) (node (lf 1008919579920498832) (lf 1035945569556414550) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056403) (lf 6936804515414115024916) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 95666438012974) (lf 14563942553) (lf 14563942553)) (node (lf 11437512784544570589206) (lf 9371729710346070769708) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1777753) (lf 127558583746580) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 7010591495007622332442) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1008894837821472912) (lf 138547391594608) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 140752723509296) (lf 6510338137) (lf 6510338137)) (node (lf 3277089) (lf 1153024869840420902) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 1153040263003439142) (lf 90119)) (node (lf 11476983971) (lf 94568603549726) (lf 11476983971) (lf 11476983971)) (node (lf 34638576082975) (lf 1008901981559586862) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272225) (lf 1022421581366280248) (lf 15101272225) (lf 15101272225))) (node (node (lf 1006739467) (lf 3211609) (lf 1153040264614051902) (lf 1006739467)) (node (lf 1417261) (lf 12483067962) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1144016568390123578) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 5682272792713718054926) (lf 1663147) (lf 1663147))) (node (node (lf 1450129) (lf 3506559) (lf 1450129) (lf 1450129)) (node (lf 7583703057) (lf 16912449648) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1144031961552912470) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1153022669609173012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845061103626) (lf 837768495663366196) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 466969) (lf 810742498980167724) (lf 466969) (lf 466969)) (node (lf 66526426865689) (lf 1022413882503069718) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358887615) (lf 1153024869035114522) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1153024870511509552) (lf 1335435)) (node (lf 810742502000967812) (lf 95669054717996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228358201) (lf 918833286741590068) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076771388835266596) (lf 103360737558588) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 117661569302606) (lf 130304007577741) (lf 130304007577741)) (node (lf 1908937) (lf 9298113889528636407886) (lf 1908937) (lf 1908937)) (node (lf 1957999) (lf 6936696425724523053070) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 837756398820868126) (lf 12148170915) (lf 12148170915)) (node (lf 5704933397) (lf 139646433427556) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 1144016568860000314) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 7896161321232462676012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087635) (lf 127558583795738) (lf 6376087635) (lf 6376087635)) (node (lf 3260675) (lf 1044931881311010848) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3522875) (lf 7231970454783723536440) (lf 319495)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 1008905280094470196) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 140752723837016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723237347941498886) (lf 3375473) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026184060943) (lf 138552693194836) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124496039062568972) (lf 1135020364117508174) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040714415) (lf 1153022669206519822) (lf 16040714415) (lf 16040714415))) (node (node (lf 118207768879251) (lf 16912539772) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 963857189192777758) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 846753702403866636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583224) (lf 7305739397988488773654) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 86441664369572614550798350) (lf 116557158760532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548349) (lf 1035922479812231212) (lf 1548349) (lf 1548349)) (node (lf 8389304397) (lf 1022420480512458788) (lf 8389304397) (lf 8389304397)) (node (lf 3293453) (lf 1153030366995988512) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187975) (lf 3162439) (lf 1153040264211398712) (lf 1187975)) (node (lf 3154485291) (lf 116560312827956) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 9298086856935755857978) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007659) (lf 6936768482219049484300) (lf 1007659) (lf 1007659))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 105015105904807) (lf 17046683738) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893165199) (lf 1144030862041350228) (lf 13893165199) (lf 13893165199)) (node (lf 111830139851395718072385586) (lf 6789122476433113088020) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 94566926450732) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 1144001175227334686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 846754801915494414) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719037) (lf 6789122479731647971354) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 9060614234) (lf 1318945) (lf 1318945)) (node (lf 138551150198956) (lf 8265069182209072152622) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451407) (lf 846773495223779376) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 140753058955300) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 7010591507102250238000) (lf 286731)) (node (lf 1351717) (lf 112160789856286) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1135002771931398190) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 124806918553656) (lf 1859683) (lf 1859683))) (node (node (lf 5033385995) (lf 3359067) (lf 140753059217476) (lf 5033385995)) (node (lf 90673421238059478307651620) (lf 138550948364346) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 927853679464792140) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 6936651389728249266190) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812127763) (lf 11543814188) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 139654889193596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 139646433263706) (lf 6107586627) (lf 6107586627)) (node (lf 8121131093) (lf 1044942875622146068) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008776339) (lf 98964972716084) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716906541208) (lf 837764096744439852) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764553) (lf 1022435872735952918) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153061709118619838) (lf 972862188216320026) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1597603) (lf 3473717) (lf 1153025970023153712) (lf 1597603)) (node (lf 3154436131) (lf 113261241024556) (lf 3154436131) (lf 3154436131)) (node (lf 4228325409) (lf 927840487338524724) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 140754334220348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797121270329483268) (lf 3539301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936768500368374268044) (lf 126457662455886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 9298122896727891165262) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 1153009475066789902) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645284720644) (lf 1106010) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 837768498751226002) (lf 7896134291938117009438) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972254741) (lf 124805710831654) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 7969714098252183502870) (lf 991351) (lf 991351))) (node (node (lf 52229017165839) (lf 112159112331340) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559979) (lf 9371900847131911159852) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107521051) (lf 1022413883174158368) (lf 6107521051) (lf 6107521051)) (node (lf 3547567) (lf 828750298675085344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375425) (lf 7969849224932702535736) (lf 1368199)) (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 14161600707) (lf 1035926877858742324) (lf 14161600707) (lf 14161600707)) (node (lf 128108541313192) (lf 17181925470) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 91276186993368266130636814) (lf 14362116182) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758931085) (lf 9298122900026426048596) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662171696) (lf 1044939576684560398) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7895918115861830975622) (lf 17046757502) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 1008893184392773662) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721043) (lf 1022435872064864268) (lf 52232775721043) (lf 52232775721043)) (node (lf 1024123) (lf 1153022669743390742) (lf 1024123) (lf 1024123))) (node (node (lf 88521357582479) (lf 116557293158484) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 1144008871808794668) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034767) (lf 1022418281623388198) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 140748226543648) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3293511) (lf 1153025970828460092) (lf 1187973)) (node (lf 3959775267) (lf 12080414772) (lf 3959775267) (lf 3959775267)) (node (lf 1630279) (lf 954865383637680186) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 1044936278015410188) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 15033368672) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101190349) (lf 1144031961552732246) (lf 15101190349) (lf 15101190349)) (node (lf 2007251) (lf 6789140490831622602772) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 810743599364210734) (lf 10805780631) (lf 10805780631)) (node (lf 4228325399) (lf 7822203208151649861676) (lf 4228325399) (lf 4228325399)) (node (lf 135804116066455) (lf 127558583697422) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975676) (lf 1044923084815204378) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10625756950164884619280) (lf 1135030260326170720) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4228341807) (lf 954858786031042606) (lf 4228341807) (lf 4228341807)) (node (lf 52232641437727) (lf 855780694478536752) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195163) (lf 792724800190939174) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 1044936280431329328) (lf 548899)) (node (lf 88255274378863047984037892) (lf 10603937822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 9372080992216517935150) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 140749837393976) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3490139) (lf 140751984640088) (lf 13624254603)) (node (lf 97318390292621) (lf 13690945612) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 9298122895628379537484) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 1153003977508569102) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (node (lf 97318323159184) (lf 9371720695450234617886) (lf 97318323159184) (lf 97318323159184)) (node (lf 14295916691) (lf 138546787582042) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 5903651740395191353366) (lf 8389566517) (lf 8389566517))) (node (node (lf 102265185853586) (lf 1135006071070359604) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416516248) (lf 918828889500385324) (lf 12416516248) (lf 12416516248)) (node (lf 123709622493385) (lf 1022407285701640218) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304291885280) (lf 6493992592248802672672) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 303109) (lf 3424567) (lf 1153030368069730352) (lf 303109)) (node (lf 127005338427555) (lf 123156845821996) (lf 127005338427555) (lf 127005338427555)) (node (lf 4094042145) (lf 9371900851529957670964) (lf 4094042145) (lf 4094042145)) (node (lf 128108608413863) (lf 140752723673156) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918813498284261508) (lf 3457383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 139651802185806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 1135020364117262414) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 7010555459613533536270) (lf 8523735119) (lf 8523735119))) (node (node (lf 954846693886673028) (lf 1106020) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286629) (lf 9371873817837565493278) (lf 33538930286629) (lf 33538930286629)) (node (lf 117112149942421) (lf 1022398488668962828) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1153012774138593302) (lf 7986798679) (lf 7986798679))) (node (node (lf 52228882915351) (lf 1144026464464650316) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399583387) (lf 963864886311043116) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305357) (lf 1022425977802244128) (lf 6510305357) (lf 6510305357)) (node (lf 3227913) (lf 846764697184600096) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3522881) (lf 7969876246530466807864) (lf 204805)) (node (lf 15637749927) (lf 126455514972206) (lf 15637749927) (lf 15637749927)) (node (lf 55530505183301) (lf 1144013269855305780) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 6493893502061884063756) (lf 893027) (lf 893027))) (node (node (lf 113810124955787) (lf 3424627) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943849737030778894) (lf 138552827412566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 1008922871475208276) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 140747018584078) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 783720902088310828) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 1144001175227154462) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 1022398488803180558) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072827) (lf 855766398881218582) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031895) (lf 117656670388310) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389107757) (lf 837765194242801710) (lf 8389107757) (lf 8389107757)) (node (lf 69825498701911) (lf 1022425978204897318) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 1044931881579446308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253521) (lf 3440975) (lf 1044953873422942268) (lf 1253521)) (node (lf 12550774955) (lf 138550545711156) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1008908577555562554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 140746884366348) (lf 1958115) (lf 1958115))) (node (node (lf 10805715087) (lf 3441021) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 983140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101173961) (lf 117655261184086) (lf 15101173961) (lf 15101173961)) (node (lf 2023635) (lf 7010555462912068419604) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 954858787440328750) (lf 12416393365) (lf 12416393365)) (node (lf 4228177943) (lf 783720900679024684) (lf 4228177943) (lf 4228177943)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975096895) (lf 792718203121172506) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1008894837821472912) (lf 139646903238756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 516127) (lf 8265105211006091182126) (lf 516127) (lf 516127)) (node (lf 105785658228184424664186910) (lf 96763667791920) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3178785) (lf 1044936279760240678) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 7305757426680649449520) (lf 1335429)) (node (lf 99517413499043) (lf 10604118046) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044462) (lf 8264979113515059462196) (lf 139650796044462) (lf 139650796044462)) (node (lf 59930162274341) (lf 882808887701962812) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11476885643) (lf 3244383) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 13691191372) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 1135019264605716556) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 693632414249074702) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 483379) (lf 810734801861902366) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 1135030259722092640) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 7969687076654419230742) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454295) (lf 102263507681338) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576115739) (lf 7822347323339725979692) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008925627905638552) (lf 846761398985261082) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249059040) (lf 6936768493214165762080) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1351813) (lf 3391803) (lf 127555160752176) (lf 1351813)) (node (lf 1035923583082487942) (lf 11543707692) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1441185969645944864) (lf 98963563429940) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076870068535266394310) (lf 118753900347480) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 14227898452) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 113257214672974) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 7010591488410552565774) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1106032) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 954849989938020382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1022407284762116108) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 792716004097916950) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696838159) (lf 113258624057422) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 1135001672419590188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353549) (lf 140752723378208) (lf 8389353549) (lf 8389353549)) (node (lf 3178765) (lf 855771896439357472) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3227973) (lf 891813887597920312) (lf 335897)) (node (lf 12416589993) (lf 139649654702126) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 918836586081779770) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 1044923083875680268) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 3375481) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 15435874394) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 9298194957620464107604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 94566926204972) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 1134993975838277662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1022407284896333838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566525) (lf 127553415921686) (lf 8389566525) (lf 8389566525))) (node (node (lf 855771900802187414) (lf 117656670634070) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100906021037) (lf 9371783754641110941742) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 1022418282294476848) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326229) (lf 1044936279626022948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3424599) (lf 891817186132803646) (lf 1646745)) (node (lf 11745452171) (lf 116560715481146) (lf 11745452171) (lf 11745452171)) (node (lf 127007486173379) (lf 9298167921729048674362) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 6493920524759159963662) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 15436021862) (lf 62125695688749) (lf 62125695688749)) (node (lf 113263389507728) (lf 1035945570093285462) (lf 113263389507728) (lf 113263389507728)) (node (lf 2056371) (lf 7231952420594004721684) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 95666438078510) (lf 14564139161) (lf 14564139161)) (node (lf 11437512784544167936022) (lf 6862999537914772619308) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332287348821) (lf 140752723279892) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902398014) (lf 7969822186842263846938) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123156108083344) (lf 139646903238768) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341855) (lf 1035923578652672046) (lf 8523341855) (lf 8523341855)) (node (lf 6510338081) (lf 140754334122032) (lf 6510338081) (lf 6510338081)) (node (lf 3178789) (lf 855775194974240806) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 140748629196838) (lf 155655)) (node (lf 12013854883) (lf 95668115193886) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705583) (lf 9298167915131978907694) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441441) (lf 1022425979412856888) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1812045835) (lf 3227993) (lf 140750239809598) (lf 1812045835)) (node (lf 33538124898341) (lf 126456320278586) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486466154191170060422) (lf 1135009369001230394) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 5903633721598635327502) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 17046683760) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1135030259721961562) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1044938477575569428) (lf 2007157) (lf 2007157))) (node (node (lf 10404368998033136959498) (lf 918833288956182580) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 991289) (lf 7527109346167288709164) (lf 991289) (lf 991289)) (node (lf 103971162662587912732344344) (lf 846759199962005526) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204310388927) (lf 7969849208440028119066) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7969849220534656024624) (lf 1597579)) (node (lf 810742502202318980) (lf 98967589650476) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4228358193) (lf 918833287546896436) (lf 4228358193) (lf 4228358193)) (node (lf 1892455) (lf 127555966099516) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460010125) (lf 13825163342) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 963883575995449422) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 7010483402019495477262) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836929063844724740) (lf 14228185172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9297996769550045495326) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1135033558256975974) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 6789122477532624715798) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636831121431) (lf 963882479369502796) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 8265096202707324796972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087627) (lf 140754333941786) (lf 6376087627) (lf 6376087627)) (node (lf 3293443) (lf 1153018272367902752) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3244349) (lf 846777891324133432) (lf 581639)) (node (lf 3825541159) (lf 112161863598126) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 9298167918430513791028) (lf 13624713411) (lf 13624713411)) (node (lf 15638249672) (lf 15571116126) (lf 15638249672) (lf 15638249672))) (node (node (lf 81605370723245044590043142) (lf 3408241) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 25841409253391) (lf 139652204838996) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980293) (lf 963886874530332756) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712428351662) (lf 846754801579950094) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 118208171548823) (lf 17046683653) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995749) (lf 963857189729648670) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098995421161226388) (lf 1022421578413490188) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466033208) (lf 7969822184643240591382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521357615255) (lf 1008922873689800788) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124085) (lf 1035922480349102124) (lf 4094124085) (lf 4094124085)) (node (lf 1567305452923551820) (lf 1022425978070679588) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3162383) (lf 972865486751203360) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3211591) (lf 127555697623096) (lf 1253511)) (node (lf 3959791659) (lf 117659824472116) (lf 3959791659) (lf 3959791659)) (node (lf 954873085387358340) (lf 954865381624414266) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 614443) (lf 1044931879968833548) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3506553) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 15033204832) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040714383) (lf 1008923970718351446) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 720657310548230164) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 1135001673023848492) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 1144001175227400222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1022420479036063758) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653501) (lf 7010483408616565243930) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214846481) (lf 8926462042) (lf 2214846481) (lf 2214846481)) (node (lf 138551150149804) (lf 8486430111093989425198) (lf 138551150149804) (lf 138551150149804)) (node (lf 52232909873183) (lf 1130506872374657072) (lf 52232909873183) (lf 52232909873183)) (node (lf 3293463) (lf 6789194543922755797030) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 7231952435987167510576) (lf 548875)) (node (lf 55528894275619) (lf 113260301500446) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341855) (lf 1144009971320356910) (lf 8523341855) (lf 8523341855)) (node (lf 827491) (lf 127558584041528) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3391835) (lf 1153040265150922822) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 139650460008506) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 9298086866831360507980) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 7010438366023221690382) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 11543830572) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409704) (lf 6420241643651337650206) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107586579) (lf 1135033558256894042) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 972858889681436692) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008776331) (lf 98964972798004) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416614568) (lf 9371783753541599313964) (lf 12416614568) (lf 12416614568)) (node (lf 119311441764505) (lf 124804636852246) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153061709118554302) (lf 127553684357146) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 1044942877501194288) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 116559775957036) (lf 6912598055) (lf 6912598055)) (node (lf 4228259873) (lf 7896161325630509187124) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 127558584090686) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835723) (lf 3359079) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 13825343566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214723) (lf 9371909873022863589454) (lf 5302214723) (lf 5302214723)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 15033475168) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 927828390697353246) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 138001326563388) (lf 5704818709) (lf 5704818709)) (node (lf 8523800679) (lf 720658410059857942) (lf 8523800679) (lf 8523800679))) (node (node (lf 52231030448159) (lf 112159112429644) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 963864884297777196) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1022418281220735008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1044936279357587488) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3408193) (lf 855785090578890808) (lf 1630343)) (node (lf 11342766245) (lf 11677679662) (lf 11342766245) (lf 11342766245)) (node (lf 14161633475) (lf 9298194940028278063156) (lf 14161633475) (lf 14161633475)) (node (lf 128108541313192) (lf 17181769955) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96217938927759) (lf 3539313) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480269) (lf 1008922871206723668) (lf 15906480269) (lf 15906480269)) (node (lf 202317723713584) (lf 1153025967741452302) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 963853893275631750) (lf 954849991347306526) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 86868130218014) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 124803965763596) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040507) (lf 846759199626461206) (lf 1040507) (lf 1040507))) (node (node (lf 105014166282391) (lf 116557159006292) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 810743597954924590) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 846767996055027750) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 140753058922528) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253509) (lf 3342663) (lf 1153029269363392572) (lf 1253509)) (node (lf 3959775243) (lf 126455917625396) (lf 3959775243) (lf 3959775243)) (node (lf 56630151028807) (lf 963872580879171642) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056429) (lf 1153022669072302092) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893214353) (lf 1008923971792142422) (lf 13893214353) (lf 13893214353)) (node (lf 2007219) (lf 1044925283435839508) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 837765197128482862) (lf 12416393367) (lf 12416393367)) (node (lf 3825524759) (lf 7895990184446622285868) (lf 3825524759) (lf 3825524759)) (node (lf 1108004270019068102) (lf 140752723230734) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606910140) (lf 1153009475872096282) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 123705863954585) (lf 8926396516) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 954858786567913518) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 1022424879364341808) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244315) (lf 1044931881713664038) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 1153022671488221232) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 123155906297886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 7527109350565335220276) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 140754334187576) (lf 1892579) (lf 1892579))) (node (node (lf 10403045515) (lf 3539291) (lf 140753059381336) (lf 10403045515)) (node (lf 103915460059301) (lf 123158993305676) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646791) (lf 1035940071327088716) (lf 1646791) (lf 1646791)) (node (lf 7315693613) (lf 5903651735997144842254) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9297942726354516951070) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1144052852273938522) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 6493947550754970746902) (lf 7852564565) (lf 7852564565))) (node (node (lf 102265185853578) (lf 1144013270325116980) (lf 102265185853578) (lf 102265185853578)) (node (lf 101716906541208) (lf 918828890037256236) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622493337) (lf 1022408385213284378) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249059068) (lf 1044925284241145888) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 565253) (lf 3473719) (lf 972874282844225584) (lf 565253)) (node (lf 783718705347707014) (lf 11543543852) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 3825606689) (lf 963869283820683316) (lf 3825606689) (lf 3825606689)) (node (lf 135805726941383) (lf 1022435875957178438) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 3506535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 117661971955796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 1144027563506221134) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 792711606051405838) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 15435874309) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 7896161313535881281566) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 1022399588180606988) (lf 134704738771141) (lf 134704738771141)) (node (lf 974951) (lf 6789194535126662774806) (lf 974951) (lf 974951))) (node (node (lf 34636696870927) (lf 963883578881130574) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276699) (lf 1008900880974168108) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389402715) (lf 1022435873407041568) (lf 8389402715) (lf 8389402715)) (node (lf 3260681) (lf 1044938478380875808) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3547567) (lf 1044942878038065208) (lf 204817)) (node (lf 11879653541) (lf 11677859886) (lf 11879653541) (lf 11879653541)) (node (lf 55531042086981) (lf 9372080995515052818484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007725) (lf 1152999579327774732) (lf 1007725) (lf 1007725))) (node (node (lf 113811198697611) (lf 3473779) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 139652339056726) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920488879339946054) (lf 1008922872280514644) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 958547) (lf 140753058775054) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 810742499852582956) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 1008893184661258270) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 1153025968278323222) (lf 2089211) (lf 2089211))) (node (node (lf 105014032031887) (lf 117656670470230) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900734477227950124) (lf 837765195719196718) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332690001951) (lf 124805710594086) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 1153018272636338212) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384593) (lf 3457359) (lf 1153040264479834172) (lf 1384593)) (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 102262098313274) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056431) (lf 140753058758668) (lf 2056431) (lf 2056431))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 16912449636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173905) (lf 117655798054998) (lf 15101173905) (lf 15101173905)) (node (lf 2023603) (lf 792714904586289172) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 14563877013) (lf 14563877013)) (node (lf 11437512784544570687526) (lf 783720901215895596) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1108004270018969750) (lf 846758100450377748) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69826438225983) (lf 1153018271965249562) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123156108132504) (lf 139647037456484) (lf 123156108132504) (lf 123156108132504)) (node (lf 1040447) (lf 963865985285799982) (lf 1040447) (lf 1040447)) (node (lf 105785658228184424395685918) (lf 124806381682736) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 1153022670817132582) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 7969840213335401267248) (lf 1138823)) (node (lf 99517413531813) (lf 10604183582) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044446) (lf 837768493448773684) (lf 139650796044446) (lf 139650796044446)) (node (lf 64328208785445) (lf 891816086956720188) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577765) (lf 138552156323916) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 9298194953222417596492) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 1153006176531857422) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161240211) (lf 13825531982) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 810734802398773278) (lf 3959840803) (lf 3959840803)) (node (lf 5973385299) (lf 126451354222692) (lf 5973385299) (lf 5973385299)) (node (lf 16980549813) (lf 693636812295585814) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454287) (lf 102263507779642) (lf 18144022454287) (lf 18144022454287)) (node (lf 32439015923739) (lf 927836087278747692) (lf 32439015923739) (lf 32439015923739)) (node (lf 977398781112287384) (lf 1022420479841370138) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249042656) (lf 7010555469509138186272) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1613957) (lf 3440955) (lf 140749300285488) (lf 1613957)) (node (lf 1035923583015338118) (lf 138550008840236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441185969377509408) (lf 98964100300852) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394278) (lf 124809066037336) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863667727) (lf 3457387) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 126458065109076) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 1035941171509903438) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7969822180245194080270) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563219) (lf 1089656) (lf 2080563219) (lf 2080563219)) (node (lf 93091568025198314593337364) (lf 954849990474891294) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109380) (lf 1022408384273760268) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 1153018271696814102) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882882575) (lf 1144027563976278094) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150619963546) (lf 1144008871808548908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510256205) (lf 140754333990944) (lf 6510256205) (lf 6510256205)) (node (lf 3195149) (lf 1153025968949411872) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3260741) (lf 1153030368606601272) (lf 598041)) (node (lf 15637815465) (lf 102266661453876) (lf 15637815465) (lf 15637815465)) (node (lf 117111747289283) (lf 9298077849736501100602) (lf 117111747289283) (lf 117111747289283)) (node (lf 909355) (lf 1153009474932572172) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 917594) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198023) (lf 116556286525524) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 6789095454835348815892) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 94566926286892) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 1144001175227236382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1022408384407977998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389500989) (lf 140747555454998) (lf 8389500989) (lf 8389500989))) (node (node (lf 855771900802187406) (lf 1144031962022789206) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100905971885) (lf 918829989012013102) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 828759096714264624) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 1153022670682914852) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646761) (lf 3473751) (lf 1153030369009254462) (lf 1646761)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (node (lf 127008023044291) (lf 1135009369001066554) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 6789068429939049660430) (lf 1859755) (lf 1859755))) (node (node (lf 1187981) (lf 3408255) (lf 1187981) (lf 1187981)) (node (lf 7583703087) (lf 138553901154406) (lf 7583703087) (lf 7583703087)) (node (lf 123159128408208) (lf 9298194958719975735382) (lf 123159128408208) (lf 123159128408208)) (node (lf 1859795) (lf 7969822183543728963604) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 95666572296238) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1022401787874983958) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544365527102) (lf 828747000140202010) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2617548835) (lf 138547391594616) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 95665028546606) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018337) (lf 846777891659677752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 1044939578295173158) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548871) (lf 3162407) (lf 140753058971686) (lf 548871)) (node (lf 12013887651) (lf 98966650126366) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705567) (lf 1144009971320258606) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248821409) (lf 1022435875017654328) (lf 17248821409) (lf 17248821409))) (node (node (lf 1812062219) (lf 3277145) (lf 1044953873959813188) (lf 1812062219)) (node (lf 26941055082509) (lf 12483166266) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093574) (lf 1144016568390189114) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 6493929531958414721038) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 10604290078) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 16912449656) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1144037459110920282) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 1153024868632461332) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501148690) (lf 954862085975212084) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639465) (lf 7822257251347178405932) (lf 3825639465) (lf 3825639465)) (node (lf 103972048137830297584074776) (lf 1022420479572934678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153061709118619886) (lf 855768597904474138) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1335443) (lf 3391797) (lf 855780692532379696) (lf 1335443)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 4228358177) (lf 927840485325258804) (lf 4228358177) (lf 4228358177)) (node (lf 13208400242012121219142) (lf 127558584074300) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 123159127523406) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 720654012013346830) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182981044251920580612) (lf 14362402902) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824099) (lf 7822338308443889827870) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 1135033558257041510) (lf 5973385285) (lf 5973385285)) (node (lf 8121147495) (lf 6936696430122569564182) (lf 8121147495) (lf 8121147495))) (node (node (lf 52229017165847) (lf 963882479503720524) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124557991190806554) (lf 954857686519414828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087579) (lf 1022407286104293408) (lf 6376087579) (lf 6376087579)) (node (lf 3416479) (lf 6936804522011184791584) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3277117) (lf 1044938479991488568) (lf 1171591)) (node (lf 3288670245) (lf 113261375242286) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 98963563511860) (lf 14161584323) (lf 14161584323)) (node (lf 15638249640) (lf 17180680286) (lf 15638249640) (lf 15638249640))) (node (node (lf 81605370723245044522893318) (lf 3441009) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 14362034262) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 8486466160781729382484) (lf 13758980237) (lf 13758980237)) (node (lf 202317723713644) (lf 1153024868229808142) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 118208171532435) (lf 17046741118) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995733) (lf 9298122870339612098590) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070629994644) (lf 1022424876948422668) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1693419988264353848) (lf 828744801116946454) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 88521357615247) (lf 116557158842452) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124077) (lf 1135001672419770412) (lf 4094124077) (lf 4094124077)) (node (lf 1567320846489043028) (lf 127558583877668) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 3211535) (lf 1153040262600785952) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3227975) (lf 140749837156408) (lf 1384583)) (node (lf 3959808043) (lf 12080332852) (lf 3959808043) (lf 3959808043)) (node (lf 954875284410613892) (lf 954865382295502906) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 109412288176133264657432618) (lf 1153018271025725452) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3539321) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 126458870415456) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071970524325265550) (lf 117655261102166) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056437) (lf 1044923084412551188) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 1144008872278605868) (lf 5973155865) (lf 5973155865)) (node (lf 3825623079) (lf 9372080983420424912926) (lf 3825623079) (lf 3825623079)) (node (lf 135804250415255) (lf 1022421578547707918) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606975724) (lf 7969714100451206758426) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830175) (lf 139646903238746) (lf 6509830175) (lf 6509830175)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 855780692867924016) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 6936768496512700645414) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 7969822198936891752496) (lf 286739)) (node (lf 55528894341157) (lf 116558836432926) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 1135002771931463726) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 140749837197368) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3440987) (lf 140750776680518) (lf 10403029131)) (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286983) (lf 7896161338824648720460) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 675618015739559950) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 11678031918) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 7822194193255813709854) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 138546787516506) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 1044953870738587668) (lf 8389566565) (lf 8389566565))) (node (node (lf 837756402512576650) (lf 98964972896308) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416614552) (lf 918828888023990316) (lf 12416614552) (lf 12416614552)) (node (lf 123709622509769) (lf 127558583762966) (lf 123709622509769) (lf 123709622509769)) (node (lf 1148555360443678910) (lf 140747823890458) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 106501) (lf 3359031) (lf 1153029268558086192) (lf 106501)) (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094107697) (lf 8265096207105371308084) (lf 4094107697) (lf 4094107697)) (node (lf 135805324288199) (lf 140754334236734) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552868493) (lf 3408231) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 13825409102) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107553867) (lf 1008919572671840334) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 6789194530728616263694) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 8265069173412979130398) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 15571116155) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1044923084546768918) (lf 8523800663) (lf 8523800663))) (node (node (lf 17044242358287) (lf 112159112495180) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648939) (lf 8265105209906579554348) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825607806998102042) (lf 846764697520144416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 1153022670414479392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139271) (lf 3440961) (lf 1044939579503132728) (lf 139271)) (node (lf 11879653543) (lf 123156980039726) (lf 11879653543) (lf 11879653543)) (node (lf 8338874188302428700867) (lf 1135006070466281524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638003880) (lf 17181925608) (lf 15638003880) (lf 15638003880))) (node (node (lf 113810124972175) (lf 3359091) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 14362214486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 116555749474388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 202317723697200) (lf 1153030365788028942) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 963857191877664902) (lf 86870345056286) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 134702859493557) (lf 86868935524382) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232775721031) (lf 127558583681036) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 1153024868766679062) (lf 1007707) (lf 1007707))) (node (node (lf 105014166282383) (lf 1135023663256404052) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034719) (lf 1022420480646676518) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326223) (lf 6789194542823244169252) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384581) (lf 3375437) (lf 1153030368875036732) (lf 1384581)) (node (lf 11745468587) (lf 12080513076) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 963872582355566650) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 1153024868095590412) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 139653010145376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101190345) (lf 9371954913417183887446) (lf 15101190345) (lf 15101190345)) (node (lf 2056439) (lf 6789194534027151147028) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 918829990421299246) (lf 14563877015) (lf 14563877015)) (node (lf 4228276263) (lf 783720899202629676) (lf 4228276263) (lf 4228276263)) (node (lf 972895731106496662) (lf 1022405086275698708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548161054703804) (lf 6789194537325686030362) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123705863954577) (lf 8926462052) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341883) (lf 9298113871936450363438) (lf 8523341883) (lf 8523341883)) (node (lf 69825364353055) (lf 1022425978875985968) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277083) (lf 1153018272770555942) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 7010609521500759752752) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 10604019742) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551768223) (lf 7822257255745224917044) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 855787289937690684) (lf 1859779) (lf 1859779))) (node (node (lf 11476787339) (lf 3342685) (lf 17181769822) (lf 11476787339)) (node (lf 103915460059277) (lf 13691027532) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 1144026463994593356) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 6493947546356924235790) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 12483338298) (lf 12013723795) (lf 12013723795)) (node (lf 434227) (lf 9371729702649489375262) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 1135030259721994336) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 6789095455934860443670) (lf 7852564533) (lf 7852564533))) (node (node (lf 102264984453258) (lf 954865384510095418) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 9298077842039919706156) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638600) (lf 1022413882771505178) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304291885280) (lf 1153012774809681952) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1155205) (lf 3522871) (lf 1044953872617635888) (lf 1155205)) (node (lf 8486285992611741450374) (lf 126455380754476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441185969646010416) (lf 1008905279020679220) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407143297191) (lf 124807858077766) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3539303) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 14227816532) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1008919573745631310) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1044931880103051278) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087049461892) (lf 15436144742) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638464533) (lf 954849988461625374) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 1022401787203895308) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 6936768487716607623190) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 113258623877198) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911211163) (lf 94565516918828) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107603021) (lf 124805307940896) (lf 6107603021) (lf 6107603021)) (node (lf 3293449) (lf 1153024869437767712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3178821) (lf 1153029269094957112) (lf 335889)) (node (lf 12416524453) (lf 11677925422) (lf 12416524453) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 918836584605384762) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 1153003977374351372) (lf 892971) (lf 892971))) (node (node (lf 113811198828687) (lf 3539315) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 15033172058) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 1135023662652227668) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 5903633724897170210836) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 9371954882630858309662) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641470535) (lf 1022401787338113038) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056379) (lf 972859989193064470) (lf 2056379) (lf 2056379))) (node (node (lf 105014031999119) (lf 117656804687958) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399665325) (lf 837765196256067630) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 127558583894054) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 6936804524210208047140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646737) (lf 3490127) (lf 140750105591868) (lf 1646737)) (node (lf 11745452195) (lf 112162668904506) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821735768159698950) (lf 1135009369000984634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958091) (lf 5682263785514463297550) (lf 1958091) (lf 1958091))) (node (node (lf 1187983) (lf 3539325) (lf 1187983) (lf 1187983)) (node (lf 1450033) (lf 17046683748) (lf 1450033) (lf 1450033)) (node (lf 123159128408264) (lf 1135024762163855446) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056419) (lf 1153018271562596372) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 1035923580733145134) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544570687510) (lf 9297942734051098345516) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1108003719927611542) (lf 1022435872601735188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529118) (lf 6936804518712649908250) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123156108132496) (lf 126452763590758) (lf 123156108132496) (lf 123156108132496)) (node (lf 4228243487) (lf 963865985822670894) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 127558583975984) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 846767995719483430) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 846773493277622320) (lf 1204359)) (node (lf 774711505958748292) (lf 138549069316126) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019321196232862) (lf 9297996781644673400884) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604257418382426180) (lf 1022425979681292348) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7453250302387237781643) (lf 3342687) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 139651667968076) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 7896161339924160348238) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 6493974567954688507918) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 14227767301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 9371756724247253647390) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369477) (lf 1135033558256894052) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443416757) (lf 1044919786011836438) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636831121435) (lf 102263507845178) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665770) (lf 927836088755142700) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 1022425977399590938) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 7969786161343779700768) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3473723) (lf 140753059053616) (lf 122887)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 1135006070466101300) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 127558584303704) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81604190059559036492267526) (lf 3539307) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 14227996756) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996941) (lf 9298194954321929224270) (lf 5167996941) (lf 5167996941)) (node (lf 17114718415) (lf 828740403070435342) (lf 17114718415) (lf 17114718415))) (node (node (lf 5838725143) (lf 1106040) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447603) (lf 963857187716382750) (lf 103916265447603) (lf 103916265447603)) (node (lf 972894631594852500) (lf 1022413881831981068) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139654554501334) (lf 6936804516513626652694) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 52231030431767) (lf 963886877416013908) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 1008900882047959084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402709) (lf 1022418281489170468) (lf 8389402709) (lf 8389402709)) (node (lf 3244301) (lf 1044942876427452448) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3293509) (lf 972878680890736696) (lf 598057)) (node (lf 15637881001) (lf 112162266251316) (lf 15637881001) (lf 15637881001)) (node (lf 117111747322053) (lf 7822347331036307374138) (lf 117111747322053) (lf 117111747322053)) (node (lf 811083) (lf 1153012773467504652) (lf 811083) (lf 811083))) (node (node (lf 7600842271574581174406) (lf 3424633) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 983130) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197967) (lf 1135023662652325972) (lf 13893197967) (lf 13893197967)) (node (lf 811059) (lf 693635712783958036) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 94565516541957) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 9298194927933650157598) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1022413881966198798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 140753058840598) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771900802154638) (lf 8926298202) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916332548268) (lf 9298077843139431333934) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451415) (lf 846773493613166640) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 1153024869706203172) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7379454317793767374980) (lf 3490135) (lf 972881979425620030) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 12482986042) (lf 12550758539) (lf 12550758539)) (node (lf 127008023109831) (lf 1144016568390025274) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056395) (lf 666610816484802574) (lf 2056395) (lf 2056395))) (node (node (lf 11879587985) (lf 3441023) (lf 11879587985) (lf 11879587985)) (node (lf 7583703085) (lf 139653412798566) (lf 7583703085) (lf 7583703085)) (node (lf 123159128375440) (lf 117655798153302) (lf 123159128375440) (lf 123159128375440)) (node (lf 1859763) (lf 828743701605318676) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1135002772535476270) (lf 50031738740763) (lf 50031738740763)) (node (lf 466997) (lf 810742496966901804) (lf 466997) (lf 466997)) (node (lf 66526963769431) (lf 1022405086409916438) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457101795695841518534718) (lf 1044936278954934298) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 139646903238776) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 1135002771931217966) (lf 4228341791) (lf 4228341791)) (node (lf 6510288929) (lf 1022420481854636088) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 1153025969352065062) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe2ef8776a3fb23dc4298436a3ef083c8fb4813841e204a8fdc319067547e68d291f2a3ef1a543068717079e0c5c1bf862111530cec45488cb105547d613283c72335204e38b860d0d2a0be413183cf0c420a2c45388e1102547ce18b837f06e947c640f883ea187430c371481991f620628f7c2411bad476e8ed8060a3db01848ed80aaa3d742f442548b19162238443951e9919622a220fc7550eae0b7420f51e78d5a189a3d9c8d90f6601828f2c8a711c223ca717c42b1c5d478e0b6807ea3c30b6411b51df91021f7647487dca38b05dc8e248d191e2234437147f783d61fdc3f051dd91061f4e47587d2a3b747243d851d9820e0502653cca70b92172c2e68cac994f329c65c85dd19dd329e2ef85e3194d475e65785e919c947562d38b508f7b05bc0a4418983121ef28e9c48509cd47461bb88ff1067238441951cf8e2e234e47088d30dc5209e4788826a39b1fcc3e2c8e90f89472e0f58885910a1fde46c87f69957472c6558ce8a397177c2f48cb2a39323ac3de51c782f2471607f807ea387040403f51c180821f7c0a051bf8b722b623dac0610f6a221a8dec04705e91ffe46c87fe93eb27cc4fa807ea37703dc03f509da13a10da0cac17b00fd064e0ca8021032532ae2f18caa8a8f0e8c42185ae8a7f14fc3758546a373112c221853ca36f04040fc91b580f613fa8d9c329064e45628afc7550d82457a421c84310aa22528d8c7550e721ae43c451af8ea210048b6518d8e6e4632892c753224945f68be878890f7238443d51ad914221da45dc6a70bbe1cbc45d51ab820601fa8d4c8551085469e250856ea34b20d4459c8cb116544a63a884012251468e3a8831b07fe0e7a3bcc74d0ef21b741cf51a1a17a23b28cfc2270d92467617b82eca3371d441f49128a333040c280919780fa0c4a8cac7570ed21bb41dc51938d1e44e2438c8fb10e144ae307912aa3231cb43568776a31f03d406d518d827e0dea8c5c46f0c4d462612d8394a30f127c03f51858fe61fa647487e8a3071ed403051818a1215728bbc58922ed45fe3ab84130f19203e319864a8f5b1eb4407517d8dea0ee28bdc6a70eed22f645e866691df1cec3c347a78f4e23ba8bcc75704f2104c360878f0dea0f028bbc50f0ae145d637687010a8145ce3ab827908261b041dc86f50f1d222e47d888a8efb1d343be517180ee01ec0f9476f8eae1dba8b7c8ef11e221328b6c7310ef545ae08a8190a2d304540a8459b8e3615022cbc59700f6166a2bac5110a2600b2187c757082a1e3a186c30f00ea0c322b7c5750de615ba8b3c6b50e9a1cc42058778897312ec25c802ca2cb1d3439686ad0ef118ae307862aa2c7185435d847f0e7a190a8b0c4b3227d457e2098788a2bb185430c8236917742a43bb48b98f5a22e4333481b8cce0b3445d88f11035224e33388ed11f622e23d4c7a91125456e478888ca2b312dc25a802c89fb13f44465157805206428aac703089b0274226811d0059454e1ed869f0559454616c8310a29f1c6c2c48540a29b44c447f514b8c2e186401651498e5e17a43bb51478d3a1db28a2c8ef11e223128a1d09b118544b6347912d0d92450640c88fb118544fe35090fea27b1a9c89dc74d0ef144e617f86caa26f081411e513581ae09e420882f0a24309e417848f985f61b2a410d12111f11eae3d58820a26710bc1ba481d903a44c647088b0a25f099c166512d84c60bec166438f871e199a895c46f0c5544a618d839ea24f099c18d83a68eef1d343bb51258e361d9a891c26705fa0b32890c8fb11d9207e465881ea23f08d435e8238a23b012c11a86bd21a5446e01b911102611ed646087b4a233110c2414365807609340ff822086b70d6c3768364a22f03fc0fd51158096093c16c8234816300dc14f80b0a2271f4c0c4c8eb0fe9061e0c48009030d444608981110e05443e19083b8a21b1bd4380856ca21700e40b9807ea1df18cc24c90ee8c6f185431b8684a21307fc10f510786b6441612c864aa207185c2315101849e093415650ff8eae09cc34250fd82f6129487b50fb8d7643e62598684a1d709bc87550ef809643ba87bc04b04a201fa87ac10f026143ce20c86c1083943c60878173026143be11c802b090943b60bb81f0a1d71af417750e9809a126403f50e7853e0c4a872c6150eaa1ce438150e386960e2a870c10f06a204c286fd0d90166437635082aca1b7128c32650d9806e02c23fec8eb0ff9434602590d0a1a7093486950d7801600041088695042943560bb81f8a1a7012c0ff8238a1a308e400d807ea19f012c127823aa19b018423887af10c723a443150cb89e601fa864c4a300fd431e47687ad1072233c1cf86610dc5431632986570dc60e7c861c8d311c220f2860c10d026d42fe36184e6a17b23ec41c44fd8f4e23f227bc4f700ee13f285dc479005942e61bf8438a16f0c841b1476f87760ef437686710edd214e3d58852a16b05fc1d350ad87421b5c85650b391fa20ee478883aa1630c641cf50af8ea61dba856c3a30cae1d7a855c74d0d6a098c3bc90a98cce23f41c7c8f111750e361c780790719429e38386970ebd42962bf872921471c341c48744a1431d3c0bf83a2a13f0be435a83f9086e1de484ec84b213723ec47c50998e361dba0fbc7a9120507d60fa807303ed191e039807906251916322807d0c8d) (ReplayFast.packedGroup 6 0x4a1613f8574a507024486c527b8e4a49ea940c21b055949fe39c86b90f0d49f634c83d30ebd49ee1fd877aa4f30c54872527783ea3ef293ac023065549ce2bc8740a4e320843af526f8d7a18ea936c22708d6190a935c443090149a63af91a10741499e35c87390c8618ec932c2530c9d09ee287853c819309ec06482f0a4c7118c29e526184a608d292fc173071549761a18130a4b7115c4308060a4b31c2430f525791d61d0492ac87911b5494e13c82f4a4a30df41ae524f812a0362926c7a711b9492e12b8392a4930454923c16d0291145e28b8029090549163848742a35b097c32648b5895e142445788b522b646b443f85af09b606bc2af524385e20bcc13b8238a48305cc098523f84f20ee291ec09501c148ee8888130a473486481e517d8d2645f291bc7a10f8d463e04a918ea46b025406d523184a60bb28f6c6c111dd479e360878c81bf03dc06f51e18d7e23ba8ecc69d0ecd474e08081f2a38b3aac0d28e92a31704540a445178ade15b428b8148a2fb115430f516d8d3e0c32896c25d0c99449e35f87868ab721cc43d855aa23703d406f50e788861212871c57d0e81438601791ec8a8f1d442a348bb8e9a22ea86fc257072143160239230a16b00748e950b185f644b2856c1712235427e01b90de8cab195486248fb8e9642b2478c74d213d23ae399918a91d31d548be48e18ea242d246fc7512161236602091d891af183c8f348d580964782467c25b2389232e0b6838a91930ff489348c18e9a45b245fc17321c122b612b90e2914b03ec87343a38ea20e8a30fc60d0c3d049601881248c4f183c31342178066085a109c033042508560198214842300cc1084459806a116222bc03508ad116e01a845a814f00bc05340a9805e02a2051c02f0145029601780a4815700bc055414180820502094c031025102fe01f80be818700fc06140c1807e0302063c03f018d031601f80c4845f010c117412b806204aa093c031024d11ce022847288e301142384477808a11da23ac04508e91dee3a6877a902323c440848a191e222923dbc8fb0f6d21e647d88ac90d323ec43c482f91f620ba3f8c8fb0fe10056460801490bb230442e480b9182202a400c8c110011f0646087c08f9723043e54867918221a242dc8d910b5202646c88088fc323643f047d591b21f5242ac8d910cd20de42a8836905b2154416481790aa205a43fc8a110fd22f646588bc914f232c464489f91c2237a414c8e11051227647088a69093212444f48979092225a430c84910c12226424888890db21244364823913a208a406c89d1019200e44e88028f4323ac3d0485991d621623f5c8eb0fd51e7e474879e913323a444c480791d2201a371c8d70dc51ee646a86e28f6f233c3714667917e199a030c7b900c11ec63db80608f5f1ec403047a38f5e018200ac7a300291e963d280148f431e8400a477f8d4a18a63078628880f179c203817f07421b843a683a30cca1b7432e877f111b23f4478888d0b5d0e7e3a8839e874f1d441d343a18ea20e821d2c7510749429e3a590a68eff1d343bf45af8e9e16ba310c60d0c41188e3068622a44b013491247bd80921ef28c7c047231d45fe360917e91df1d544775137809644da88ec24d2239447e025911e816303ec05850998ea6426288cc04d2231454e1399152a26b1b0c89a5169809245a28a3c753228d45263599148a21f1d5c8875109849a4422878c03921e143be12990eea1eb00e487a523384be436a11ac04b046908de02582368473012c11c423d809608f2242c04d090912260268488890701342414481809a1202243c04d090d1e2e3aa878a8f131d543c4478d8eaa1e323c3c7550f0d1e3e3aa878e8477012c11d421f8076087a1e0c75707811dae3a9876a816f00dc05b40b3806e02ca104c6190411113e30b844e826f00e409b4133807204ca098c0390261037602380dc81c3011c07046438c2a190a860c0392181052e024814a829b01240a64151809205420a7c049029d037e02380de81b3011c06c40db808e036a05ac037016902e601b80b8826b00e409a41498092052209cc0390271190630a86408c7f185431f463d8c2a18f231dc6150c75089601d8224844300ec11042238076088a231c03d08c5118601e846088cf00f42334465807a1192234c03d08d10ee63ab83b887771d5c1dd43bd8eae0ef21dfc757077d1db63a9876c8ed31d4c3b447678ea61d9a911c04724454576025915ca20700f4881479f8f3e0052918c0d9012e0264342522f9daa06747c84bc7870a41a25bbcbc705fa0bfc5bb4bc798160be45e3522d890a185c2258702a45719f413f827d0e0648a628a85170059489e33e867b013e452a43bcfb7209210d481141f78e9a1acc26c877f03ee21da911c0f709be488a912c4dd0892120a911c09901b54886023804b05dd487e34a820f05154876026856ea437186433e8221055d347e306860f1a3d486683384351f95485e76682bf1ffd474e01284bb23a548562eb85cd1965484e0bc81faa41b483454e521182f60e2a907c01d003e0642906cac30b6e2b82905ca1f03ce2bb241cc60f0d621cd411686288f5b1eb441c52098e1e1a443afc74b0ebd205641588cb1029481e7ef8f07066e4122902c7e90305480e133919aa163099c858520185221a1243ac8cb10e925b61fc83ef12d9)) (q (ReplayFast.packedGroup 6 0x6640db81bd1eda45a479853bf81ea4f24188825d12fa3f3407a93c9062201f445685f70bfa4efc27f53c98d820b743c653bf81ea1afc3c682dd062201f403c825d0b3e42529dbc97d276d4ef60bb81faa36f191484b51a78dca1bcc2a0508d82f24f14801c07703f52ece36084170f1925f6456927f0bee46dc35f91270f1a1b94379897d082e07d25d1cbb30b0215fc5d14bb3975215ec5d94f598d424b924bec101277e0bf44be8f590946193403c91a69eb304042fb908d278a469c03c817702d608ec8318f5906da400a8d3c5f703f54236080807b00fa125425081f90726423484981cd178e15647ac497d820217dc4be91a70a0125f632284e9020217dc9de857902024a9c5e3857f0af625f44bd8bed00fe05c42a04bc7978e2fda9dfc1010bee4f249df81fb00f2193481f53c980fa128c188903ea78f21843ed53c582f2167a8dbc1010bee13fc8d3c07b03f522b62fb91e10e761e2c45691b70202073427f8495234d4f0e4258438a76b1294326537182f60e4a456d3b505fe0c0c17e91e10bee13dc25e8ce3115a3f2c9dc84ff01ee03f47558e5d0106029c3dd87c5017e17649b853b989463f32671c07d00ea13fa456d3b5086a10cc0f385f723c213dc17f830305fa0bdc47786790cd247b445684ff092a12842b78ce3243239ce2fe9062915b01cc07e93b91ce6020c7368e6f144622b415753b981ee17ec7694e7381fa12f405f87c7239202ac2fd8e72a76b1cec3c591ed23c217dc27b93b3097a40f49da9039094213fc071810101ee03f47d28eb91cce079c04180a50f761f149dc80bea78304543de53bf81fe0c449dec07903f54eee07c9212a7730bf42fb93b3276a40e425084ff02024ede2fd8fa4a76b17dc2bc85fd1f4a46dc08081cd09fe12542b753b3820613fc9d8c07d06214ebe85c916f275b1a2c38983d10ebd4eae4538850a7531a7c9d3c71d215d4e9626384cd0d094e8e12f92f2a74314bc29a8702a73f138c06e411b8236023c1d88196a73b0c941c8539b900e08ba9ccc44308c249ac2c484f8a72f16642758480a72b046c3815393820e049a9c8c127264223629c7c20104410d6612c802722220d64110538d849a08d29c1c4e3090d1f6629b81328f87017402c805f0422200c3ec87c3024a0024051400f80ba0164005800f27054e2e2b2814ca71301d432553878c5e192a9c2c10f02654e0e051930f024d4e060848126a6ff14a455c537d811e02ca9bdc5a726d54de602e805f042a04ac9bbc8030fb14dd604180c1014a4dce8e487c6a6e3020c061536f89fe4db6039859ea6d7042c0c281410fc21fb29b4c53508c94d9e04680f101b51de684d90bd0ef14d963a886d9117a20fc48087788db31b6436f9363a27642cc1cf50bba4524cfc2b6814721754d8612a8220a63f12e498f535f84ae087a9aec31706fe0cea9adc5bb15294d660d18157269a042c3e487e10281461e01e9186a6af106c06b841c91cb227c3a1487f90fe23929aac5090a0a33429a9c65122754d463db88daa3cb479430f534f82e60d341ca534d810e03029a5c17306c54d262948126a68f03d416e841f21891ec640187b0a68b01ec03e8392a67301d499c534380ea01cc1ca4ce382da0e4a619cc3318a61c646714c338e161c34619534190921f9a99fd2290ae145363969165229a235a99ec6f50e0215c299dc11f00594ce60398392859f099c16750e78926439a99bc72d22ca491499ac89f11fd4cce0fe8210a6630a6c10f532f878a0f3c513532da106418c2149038a51b0c841df928d07754c9e139932726054cae0ba8138a65309cc1de53278dda0efa992c2f705dd4c8e0b5814ea6431f4c3ef531f8d761a1298ec08f03214c6e04a8190a63303c405c5317835e3a9298ac71d07b20c843b493138ce20efa67fc3f319fd4c46209827922be1bd41e0530f8f821f5a986c319078a0e82985c07306214c2613c83c0a60f1c943bd5305823a1464012819099ff04fc39b92fe99bb3374664858119fd33762bf857b19b94c0e34f83db0ed14c0608a814aa5ff0dfc97ec31706ed4bee33c83c091f70f2447d52f98e3e1c0a97bc20b0c414bd635d873d08fe18ea979c4a50c9d4bc610787170c414bbe20688c0a5db0c5c46952eb8cca0e9a974c6b50ef94ace38e876891d34acc4748768a5cf09bc17852e584de1a12971c20f06754b4634b92d0a5c31b04209878ea1730f4485c52df84aa0c4296ec3850e894b6e1d88702a5b320dc37146678f56199a915d22b077d4ac63c5878d0dea4ac296bc08d00594b5639e86428abb04fc2be855ca5a705a40a452d18d322e4a8d2c735045a20e48d28374a59f183c39a88d2a59b0c841dd52cb84fe0ef2964c89f0e894b1e05e86b7059d3d460cd819f1ea14b1603e80790b414b0e09f9180a5831a0c15852bf827e1cdc8c052bd86360e8295dc16f029d4ae641686e2a56f094411d52b580ea01e40f948e98cd219c447452b38dca1bb43c492b18cf20ee28aac7830f02455487f52af8cca16ba956c2f9086d4aae2878540a5531c7c1af52a782ee0e4a952c45d0a794a8e0398500a5430c841af529f875a064a153c2a70d094a760b58148a53701cc2d0529987b242ba94bc3c704ca0e8a94ac6c30d094a4e44f883ca52309cc1dc528f86421c0a946c27908414a2e04b80e0a51309cc887528784fa) (q (ReplayFast.packedGroup 6 0x506452593dd2291506630a87570e7a1c0c1908329286e29242c485710a8205a409853ff8e624ffc37586e527be293c19d8a59287a2924a1d943f148e29342ef8a4b0b1215b4235847f283150fe2f18a4ca8771a2ca0688af116622843d388e328761d7aa1ed42d14994ffe9ef8a4f0676296434586a7281a1cc43bb88fd0f4e4ffc3af543ba81a1c7c52b8a4114a21d0c1998620a86f0cec52c85b914994ffe1e88a410e3e29342dc8a48a7bf1cc452b86a727fe1ddc9ef8a5911fe227c48088a7286e50e61ed9193144550de3539193286e1a7c51154378e4a0cec527940d0e82160484c8a48a1f7185487d543582fe3c82a19d1a9120a44eaa18d3e90c4150be1fa913aa85b16e42d88a4f28570cec52c5429a7d21d02a12c74124aa189aa0dc32522220d8a25fc33b149e503484c93a914922904528858107121a243a488e311ba47a445388270c3e188410584bf05ee1b3a25fd09914924ea4520940d22a6290c18c83c50a5a0cf219dd40d097e1c745288a4114ae0cec3c88a5b14aa1c9435383890d121d0c471882b914e1b1a19dc33b10561db434f8a5514460c3417f9022905712fc19d871d14821db434f83cf14450cee25f8a570ec6506c1e18a510e3a290438d8a490712509452183db14a2288c1078695281a0c5c19d882b105a47a447386230a4e1d12a12d41b281a509452a5427a27619741cf542586321d441c4860d0d121d0c47188dd23d2209c468861f0a4a0cf2290c829113e234c19e85210e8912fe25f8a4ca847464ca0ec74326cb227c46351fb85fe0a2a2d5c38923f512fe25f879114b60fd425f8a55283a288c17f8a570f22296c2d58a4326ca1a9c392913b120a214c85783c307b210dc1c48a40a83b295c25f8a550f22296c2d58a4326ca0f6c85753658d4e1c94a0686710d0e1a7c3b28a2314a20bfc36488c71186227484d86212276083c1f3910f148116ae25f8a550f22296c3538a570e4a0fbc89d8901114e16ac343869f2272288a2d5c4bf0f22296c52b872514aa1a9c1f7913b11fa20ec9b28665215e0f0c2d583a2a6cb12fc3c88a5b14ae1c9452a86a707de44ec47e883b11fe227ca0690af26ca099451183dd14820e243a1536587860fbc9b2839f0d1e0c6451183dd14810e76330839d11a112fe52a84bf0ed5506646b8a52897f476452283c30ece1a7c511941914861d441328a510c1a288c346942305fe1914a0e86c9118a20441c784bf0519506e3938a530e4a506aa11ca23061a0bfc81f5421917a1ee2a0fd33522755076353941ba4fe296aa0cc28314ae0f64a0bca41061a0e2417f838d202950561c4831911a223743a152b9a6ba0c5c95c5413862e1edaa08c49f08c541ee237907aa6cb1a9c1f79364a81f05fc09f8f20a81b29443848a56a8170b6452a5409870a0fa48fa9407a3d610daa02c2ff086d500e132839ea8031e4489253ff8b9a29329fec6a70e4a4f7489d439991fa456c47f874b0786243c48885030a1e292c526872f0bd212bc2d7817d250a290c1cc88d30c1a2942942c70127724a141df5251920223fc8f4889f0c421d0c1059250a7f71bd41ae53f9a7c624029fbc321216e0d740b98132a7eb1bd41df53f3914223129f8c8e511fd4fbe31093eda7d21d0a9f5c50f0b3d4fa645088dca5ef47a497b53e782f2474a9f2c2b50562086c13a802ca7c7229c36453e1a1361dda9efc5b514994f768a186c6a7b722dc41b837aa7b313dc28080f709cd4f5e30181f2a72f4e5c2304143804e00840a1933ea7ab0cdc10853d3829a046608c81170e054f4604680f121b202cc9b380d9279f12cc3618f588f9f11c443687cea79b14ac0838128a7730c9c13e83bea76f123421f8127278e115a9cdc1710265000e00180a4a35b127c26f86851ce713242314e498f5e2f1e3e9812692fb009c0118196915b21b43f343018d721e3a16cc97d06022f1c03d807d05b240f41c9921885b32f1c03e807b00ee0c0445683110d822ecc1c9878d029e419c16c8f5d06da40125e3c97d06023f2c72488ad0eaa17dc5e3903d2796040c27f86bf096639cc03c859f219b17fc8494e7386223d641894bc792fa0c0493f9219235a425a5a2d39b0ff50c0645685fb060225f493f85f7168a167c03c864d1f992d162fc8fc68603122c03e807b168a0c0c180897d0942125424d8bc7072639cc21a8fc71f863f049db8167008a10fc01a90cc9ce739cc7d753b79f8e153c7e14bc7894601f403d8b4505fa22b42e885d90b964edc1c98bc6a76f2ecc59f4b4592fa22b49db85d10bb24f3403d807d27722ecc5a28393070a128c83453cda76e1344456927f0bee121c27f810301ee40cc2698eb8a77301dc03e83111f4a17f42509038a76f25f49db84a1094642542fe8fcca76f4edc25e897d115a17dc9dc93cb820614029dcc5f71f4a17f4280936d20714ede4be93b70bf64ee29e4c0fd09fd4ee62fb93b91f494efe03e80790b3d4ee607d8dbb0eaa4efc360878d05aa4e949dc8500a77f03ec3aa830d06224ecc149807d0d7e4e9428053b792fa4edc07181e91f4a39740728eab27920c4412e8fcca76f25f445693b7277e17ec72e8eab279a3ebc9e593cea61701e498553cf810603043e391c9014e0a0c18686470d822ecc0a7878d1e620b647cbc36d1f2d4f36041825b279603043e391c9014e0a0c3238392a797) (ReplayFast.packedGroup 6 0x530414f9498a98351f46c7867d05060abca608d4ea8fb05a4a3e54c181d600e4a5f8da321ea043c032930b22960adc0408095014635ac3dd81a30f8a02faa5fc0eb010a066ca51c0a3031306240f554958c325252a46cdb90c325234a53949584420954a4c548d8c2a29bc5368a6b14ea10d421586a522ca1a249fc521ba4361a7c1ee94a3292a5234a52d4af1b71523630a94a5291a07ec03d80790c960e147065495a4360f7434f94951b72185412f864b00f60e528ebc61923ad4dfe34f8766a43752fca57921b29460f7434f94c126fe3834a61c38914d14dfe12d934f072a05ec71f8d790dfa1ba42a0937ea98319f430c82af23ae5262a5fd4af07ba0a7c1c69498a97b42f441254a1804202ca90dc6150c8a486ca5054bb82ae0502a5cc04500823622a5bc52d14c552d62968d76a4371a7c1ee921b29461bf430a86190dd2525490981fb00f601e40b581710442192c2a094b31c7e15fc2c094a7185952ce37886fd0ae152c630a8619047152be30a8644a95b1864721c259044138ce719852b1c85440e30b846528da440a90dc06b00ea03f4081921aa3f31cd41f88839045a47e2489c913122a01fa488c90f122201faa55c49b08c552a61bf8c3ca92300e4a4854a38d3e2bac1ee861929465254a52948d03f601e40b8822114e2185432294a79b8e35e419b8e0ca94b01ac03681faa947185432294a19b72527e2fd8e44a6df12849b7549d82e604e2a4dc49b01fa132c28054999c1a10d46fb5495a92a05dc03581faa3af095c1104ca78ee2329c8eb4e3d9b5a369c19b8d6e9b7736ec70884351bf1363671b8e3d0aaa3632a4bc1d509cd5256a4693bca927097c1c55491821e023c8a5548f8c2a01ec03c8648a91b01d407f80f92435522e03a81faa913040c27f548787d247d48f5843aa90b1a9c392913a901f126440747b58f6a1612a41c6690ce20bc2a40c867110d51fe102832aa71705bc9c5547d821a04c2a3cc51302993b3ea3c80451d9e010c7568ed5101f094c407547b88861192a3cc0451d9e126476a485d90ba221a31cc639047151de2b4856b0e0551d675c84351d8551ce3fa87d3024951c61288238a8df04340b4814ca8db1c6c8ec546b81f64362320c24f04ba1902a34c32704fa0ee2a33c1710261519632192610c75518e35082b2a8c305d487a545f81e6493aa2ec049008e0782a2dc0ff2425516628485aea5930fd44608385259223faa2bc73122754f869f088da87330e6452a545587b24e9aa28c69124a1513e30a873d24f1505e3e587eea5f30f6495952798a1e4be2523c4310e8923ae10792b8897f183c4754399949a513ca0b84bf0732296c35f8a470bba49e2a27d417097e1bcc1cc8a5b061e28142f09279a4f2292aa0bd40d282e23cc44f8a5728831cac1c28742a82f505c19d8a590d1612fc37e87010dd60e6452d940d121e24443ab927d275a1d7c2dc85bb144629041e18a49148a09cc350910f0a1e144c9428415149606440a88a05004604fc8aa8f5ca82f505c52b543b8d7e0c3aa0bca4f097e0e6452d941714b250ec52587290afe5104a278a470dfa243c48887570b6216cc5248a45250e1a7487c544fa81a1aa42d885b31492291434e90990e820f6c4718a232897229c8c954418e52503435f86b9148e495c529543b897e49e6287944e91431e748f044bf949a49e452c94171142294c1cc8a5b0d721ce493c8a5914ae12fc5258729149a5034180830f140a512c1c290e50e86514446e8a4128731e9c9d65419a4fa45148c948a1a4f2296452b84bf149629344509419148d2286352860f0e521a2ca0688eb24ae16e4457857914922284a1d9440a82f16d45275279a4f2293419d8a4f282e16cc8a38a44a82f295c93c83db07b2505c51152798732296c52684bf14960cec52785090e9e503452b87290afe51543b183d914820e243a288e311ba229ca1c86590d4a234493c8a52a8ab0cec5278a4d0b6229242d9871b215e1a74522544da04e109c80f54498b62292225fca572892294c352839914b61cec3958a4d281a51343c7878b0cd20e143a188e31166229c313919308d6288c2b6945507b612faa2aca590f3a16e42c48a48a89b295ca248a530d4a0e6452d873b0e5650341f38415070a1d0c47188db1166229c4178627232611ac511856d0aee09cc09d87bd06ee0ca408a8317077e0f5c52054498732296c39d8a570e56293435c8301061e2814a24833b14b2512ca2690e4a8a711fc97a91ff0aee190c3de8253004e08d2a26ca57289a514638f944fa85a2922a26ca59070a503452093ad11cb2394479544b94ae0e141f38321076a0ea4520838d275e0f447bb81a12089512652b8385140a0e6452d927f149a293c3ce81f50b9e079c7d5838d06421c748725447827e3cb292bc6a90c1e495aa22cf5d20ce50fe0b6814ea87b21e447653df905623d21ccca4d27be293c19d8a59073250662dd84eb148947fe23f873d0ad9464639791fe87334f7c527833b14b21a2ca068a4723222934a168a490a1e292c8a488fd07324ffe3d3875e873350342dc8399149146469ef8a4f0676296434593ff148e50fca0c8a530e5a464448088ff23d2227ca1e8a49288a5106a20853ca88b50342bc874114ad510e25484d4a8831144a06861f14a150de44f9272a8334f7c527833b14b21a2c52386a727fe)))) (q (q (ReplayFast.packedGroup 6 0x3ac422980592b2a1344271901f203611c4006937aab2b03ac73181e30276560403a8de11bca008406e80db03b60ba41729593a74a02ca229c10508a61fdaac8c105203e4d6604380e702ae066c9ac936b0b961fdaac7c01f003205d4ac6c4a100fd0626075808503120292ac3c49700fd560686d9020aa3703f4a8d557fab02406aabec49509c61202aa9c7df0fa64d22a8dc0212799524e25e80a4a79b132c059539da3061fe40f55387a69a4aa6269901ea4bf069c80f52118a36168286dc4a30c9d18e62b2956288a717ec80f4359897a122c229846320310ad60bd949285570e348044229855619c415a4113804e08fcabe8f37022640241248fd1204208a424c84a5093e406c80e901906b23bc486d832d04410d660899009204209247e882451fce08fc0138de11bca0d62114c113201240841248fd1048a3f9c11f80271bc237941148359a79a0d62114c6390451441e0bc951a8c7300a40899009204218e4a9890191de209147f3957d1e6e017c02d8057020a0cb419291070c4a18cc80d843f21b64074908854908e621943e9852d025148462ce859702f217dc7cd852d2aee407a31cc11304520c949544229804e044c80482491fa208fc1104113a042007c00c80270042044c2ba823f1bc2379431c8ef10452406c24c880f1fce09047e88221270e0d0231cc12d24bd08a6114832d071908a6089851b2afa3cdc02f805b047e041409487d10fb61f744449211203218e480e8555045254342c285d9203d18e624f8de502f618e4abf5211822655f479b823f1bca436c80e817b2afe129431cd2110c964e74a27411382263bc4810838d065a18e480d957d1e6e08fc01495312032436cac34113a0420e34192823f004e37846f2811306aa554c3818fe7279b18c411c50db8aaa016c9e687d110c6436aac5c1c727a1561e9b8901c90bb21742c2551388e6544c22d480f8c6608e231cc23f2b0e407440786391de24a9c1c68f9b065a562c8105473a8e607aaac5d57d1e6e017c02d8105005254c480c852b279a1f443ed87dd1112562ca5d81e70b09562eabe8f372b13154c80f4639847e009c6f08de502e644441c895530c723f9a407c38d0dd61b946f08de506823f441208fe7101e4082ac3c23f26e1436e02f823f087e11cc31290daab0b1264242557f82f61294ab1d5630b3d55f6abf957cab0703e4059557fa04208fc01382451fce08e4319901b005209247e88de11bca18c408c83650e3e54c480c843f065a18940868ef100be016c082957f203a14ac09487d110c611ccac0c54f203d55fe810823f25e555f6804816d047e0e4a23ac0f921b108a611f8863004e155423a8625045208e47f3557b8886124c2305579810a0292abbc15d034e55aaabac73b2a211fde0ab819b0fee0502ab9c25f00fd55c633784e6a6030714980556f81060394060556d892e1202ab5c107222555a608a814caacf023407880b2aacb10fc2ac8470aac718048115561a6ce1044a6a50e984b243a2aafcfe704a64082aaec10d0299556e2d381b71425556635f878caaaf15649c855558942180c2cf5553848a090480483511fa1427e047909eaaa3006400f807eaa9f0804195554d802e007403f4353a22204ca1a0c35306821c0aaa5c4c10149552603980770b3e143c2d05547a686484aaa2c4a1020213e2aa1c44508c5550600480a4aa7f011421f925aaa7b191c137930aaa770d041104135826a0d0c1aa8702aa73069ca5d55378d7618f2a9ac15d270154ce08e819681270d3487840918122024c3425531893e1192a97c2c7017d54b60d782bf017d54ae0d7934c9c9300c4724552983aa493aa93c2a106191f6608787d8aa4b1c6c3b5552382de4c02a90ca0d1426178c510551f81e24362a8ec50f0aed546e01b80f900fd546626f84e50d09545e25086010a015456246843f08e2115ca89c85910c9544635f878e91bf0f141f588deaa1f1c1c3af477987de09943bc54978e620fd41bf909d22754ea61ee93a8a41b1afca4b878c85c34834170950f0b862a4aa87cab705c316e42dd8a8e85af0b5c1708684a76f042429693b6aa1b15540a0550b82120cdc09240a7850e029a8dac0732369542624f864eaa0f17fc294888583d622142c251dd824e47742c25505804a0372a81c24103fa08529c8c155020e06cc9c8550180e601dc2ce511383d6444c09350c982064322a7fc0350922460aa7ec087017d53ee38e8220a9f30ab415980fb016553de2aa8d8ea9eb10b42138de0a9e702548a554f181ce4d62a77d09b0ef553b66b781611b6947be8f78dc69aef05940ae8d76a9d700ec01b82b2a9d3021405154e7a9ce37fc2198ddaa9cf10c421a8de0a6c318649b0500380f6400aa72c169021a04caa71c17103f553860b880f903f5537e6d68db1085e36aaa6ec6152465486e34f921b29b71ba4857534b871a4d2c1c948458faa2112a6cd33522c9475e1a891d6a9af096c1c954d5811a0372a69d3650d9153466fb82431bad528e07580852945523603d948ca7fb1a249fe521b87ba0e3490d548d80fa0e5290dc69f0dd2486ca4694cf8c0e1d9aa66c16b039a07c2a65cac129930e2453154c782e204e2a60c15b0aa6477e0a091df0b095236a4694c0a98b043c09b54c18c2a52563228e0ca91b52bc72694af1b72058c90d85f707ba1a7c3c8948d292a) (q (ReplayFast.packedGroup 6 0x22d62f288b48abb1cdc2ae522d809a48b2a19c731286556f61e295bcab3b0394ace55778d1632d23bcc3c70ef14d6608593588fef042c3fb552d8bf655da969c0872a59050e03681428cc70434969439d8cc60e729dac25f27694e6624d93988db3196436c50b18d5642c2ae3c31b2b8d571635c95c4a8af1a9ca2b55a382be568a80dc0492035542e0af950a814f03b4053550d82b65432aa3c6052a8d52fe0ab94beaba70574093537581ca4dd29eac24927a94d6e2da935aa48b1c9c92255b981f656e2adbc16f2b6d39ce2518e728c5b12643165561894644b231cc3d90c7155560bc955486b312dc1ac40f181e25582a9dc2572a751f660ba87d8aba30964a84480f84a6203aaa2c6032a89573e39d92e0a667090499953318d12496225fc6af097d4c9e1ed9326a5a3095499848d98d164b4246bc15511b11cb639688d691ab093c46a48c98ea2232245fc039117d229612d88a494870e64521551f811a547aae6c17127093b3e01f8ecea8f7124ca3d54d581e25352180c7390601572e34e9098a4d7124c9355225892a489288ec1ff223944662499118a21300ec88455c98d86035c17a5433880250cc89455c784ca10041cf55c58e725192ae1c3c505fa56f2ae0c83710a60ddc21e95bf8346069c75f51fd87a20bf48fe93aca71b0c949c645ab8e1a16aa8eec16123b956f61f5940711bd4ace1ee92b2999b04a466655bb8ca2195c9b1419584b6065205ac463004a02d2adcc25505360c4aadbc567029956d6468883106e90d560b9813906aa0d4aad9c0fd017156c6250859cab5f1a7485751ad878a46b2ad6c49f0c9556ae299853b0e055206a408584ab5301f403b8312a693096c985839290b704240b09348800f00d442d87b3000e115aad3c0fb0881569607a924e8f8719e434184e6801f003c3e155a3866e04aaad0c10103f5567e2969112ab3b13049ba55638b4e558aacdc6030b4156660ce94fcab2f19a433c82acab2b081c140558982522b5c55b95818b7e2b82abfc1012425558e2fd8ad6aabf05d42d054bd81ee0372864c25d2191508604e809b0d09502615f8a22a7af110c23153cd82021402316c62d09c2120a9c9c0fd27994e36191802ca70f04a456b536d84ba193a9b4c4cb08c54a3e08184faa4af07fc9c651c381ee13e28d6c31911be52f419e501b82d6470a42ec85d08ad40663ab928e9fcf0f441c49209249a49127e8c3c728113dc6191832509713ac616b8e6381ea431265ac2fd0d9132b624a8482966732b45a48b330bba2d4a656ccb5195a17946754cb58bd6178465a4de58eaa1b043c386f10d09378e0b881f09bc3039c3e483f901890bce03b936c85d70bcc33c82ea8c73443c38e862f8ce242ba30dc8fd10764af22a8c61708c9152e079923488a703e4220c08f21b104a609485b10b6a2b0a1b3c7330afa495a1acc0ad04ea027a164c1850fd21f42094caed0b722ae2089c1552725031e099944f0261004eac0807d00f2004c2a4959508a63cdc0868ef1022614a40634113891e0d6480d40c7802655fc06395812b2e114c79b810d1de2044c0828e490086557a063c0292b0201f400985490902138c7588013203e15442a590210052114c79b901f022a3dc40db8087009e560403e80130a92121424084d12b2e04347788031020a378c6ef8de11bca094c12c825f0c5e3f9c7e89009023207f419b8705025256643e887d720321f143cf8801018e1104a8182c9058a0d9c30d9420802718e480e84531e6e043477885290c724074009901b06b2565c2298f37021a3bc408281270fb622242c285f9203d18e6009863920350d66810802908a63cdc02c9597021a3bc408a8f712b0201d408981050042094c12c825f1fce3f4480483370c72407429481290fae1f0440093332a060a0c1ac95790922398c80c84cb016918e62298f372b0201e403e86388027114c79b958100f201f40148de11bca004c247848d203a40649b495630ace0462009d5812abe4f5c804959708a63cdc0868ef1022a3dc4ac0902104b23f44a85958120424f5c80480131d6201d4010938701b6036436184d1005237846f287d110c611c421f83692032405c17291aca7af5624ac0538788a63cdc0a384531e6e04547b8901f2553169c563401388a63cdc08a8f71010e4aa40cc938701ce3e6c0e6901f202e134c163959b018e004c3e753878332114c79b81151ee20114acb810d1de200c408987b30f924e1a954d2a908a63cdc0229597021a3bc4018958100f201d408981052b36004c238886510c61f4c3d180e71f36049c29493d72039566e022959708a63cdc0868ef1006204547b895810226566c238843f2042406412c825f1fa24024acc91830fae542aaccd58100ea00840729598ab37114c79b81151ee2021c0229597021a3bc4018958100ea044c082802110ca218c3d087a3087e039480c9599a79a398aacbc4531e6e0434778958102be4024ac4c25f2041114e229958100fa152403c95892b2b558c80e5395823a4e52ac4d58908a55646041959088a7114c7cd95950c0e408aacad581291701e4a45559181ca02929bdc5a70be1497e03c807503e1114e2298f71021e3bc40ab810524be52ec3ef87dd0fa61fcc093851b0a5a406480f958100fa00a423084cb1cc603ac2fd81ea88a7055c082817d033652ec3f188672b22) (ReplayFast.packedGroup 6 0x597a198cb0527520cc2875c68927dd30ce80785291ddd0cc6198942d0a3653141ed877f071a30cc90d869f04e642bc57b86ed0d120ee42088b0921d60bdc18382df21fe02748a994f909662acc35495ff0d91585644f9440a2a757aca7d50eb87b609cc34f90af0dda0ee4208921b0eae454c158820b06ca4f4487586450c423c048f4852911c61d22a16c3db04e61a7c1df93f78dda42ba8cfc72b26a25102778c72b16110cc619883db04e61a7c85786ed07723bc42105101a9f2023c1594ef187b64c2c8c4851b04e61a7c85786ed077e531457b818b0efe467c5848ef104aa040c1884ef185ee09cc1ed869f29d6486c15980fb0622019c880825d0412456489f86a31bba14b47804ddd8d124cc4311d3f30d910cc61cb833105fa290a198c3db0a3609cc34f90af0dda0efca628af70d12454c1058ef10c1a146ca628c33071a1dfc6ee8eef0a5a148c53a8b090c460cc439587b711452c5e58b8794a0b303ec05c4c13ac460efa58bcc13162e585418690590e3a33dc28d9622a1b712742324c13962e58541868279077e0c8482c4b17ac62585458b4bc1870a51045ccc43710a6239a58bc51b162e1c749af95af215e00ac013868708ce4fdc10c8b99160a0bfc57b8a9f08aa436c8164b9997822e6438a84550c3e47a4471942c962f146ca628a3f18262c5c778cef10a52180480e5631ac2a4164190871d0c5f18bc1df561587b24162a16d4411795508e35586c8a33f2a7c8abc5b715c53bce0129156888b11142304cf78822582a61fca75079e28fa609c3cf14e92d9e28d8f9d2b9a2d9a5d0c07700f607c25b3cef31f3a14a4302902496cb1ca42be8744962f0bfc582477f870a0dfc629436f86de1dfc3c8964a8eff0dbc1f3877f04e64a241dc83bd0dfe0ca458b8c1316ce1a7c1c68b65070a2e840c886bd013a43fa609c3e704e60ef41dc9289031a30fc5854b1787ce09cc1de83b925122c5c0c68c13187f1bb434f95af29f24e3c03a825501660ac23bfc36f0efe2c2a609c3f118252e8628d86452caa1814ae690610a523c023bfc3e70a36585482c447d809a11f4016436facb6598c5d083d704e60f9c180836f0d824b843918b03160e347c3858af50d12510447188dd1166229c61f86a5233e1dfa661c227233930fe6868c4d062e59021b7c3e70602347c661963f2c761c9c352870b2882238c46e88b30c5230fc1b79640979303f42204ba187ca0f9ca16964704f21b0469083210782146c0c5830125c21b94391873b2c622e8457e9639044e2c0c3578cf70e2a1dfc89888b3118e238c8c994411791348688482ed05ea0954a114cf79a420d9c67b5663acb61e5243cc8791185598617682eb0d8648d2b2fc0ff03e1596612e8312981b28fc17f82f918194166b2c8b089e8b417c7a2855920b1596e3c8965b161159769ca8190acb70f641ed9659947e595e53a95d915ed595682384271f59594e024804703bd594634782632c35593e88687bd0aed2d961f98b64ac9b0c9caed83c0962f0fcc1f88b16ac971e548b9942cac9340742138f9eac8f0fcc50f56458e4e1a9431492550e850a36347828cac671a94b199440ac8700a42324c3f987e47e45ff56418e9e141c468563f87e2303aa16c3f1285a2ffab1ed3650e8158ee1f88c0a99870fc46044ba199861cac5d0563985da0bd432380f502660c4c12d8360ac6f0e4c1b0563585ea508e07a831286cf1c2c1b34ba1974233046618cbf070a1c2c3529422ac674d948c9563184f244d4ae4962f849e58b60818312ac5722cc3154b6787e62d9ab14c3f528ad589e13c8411078158961fd85e70ef5588eaed935eac43023c05b561f8e125876a2092932579586e8c988b91185586634488a70d9d4bde384868927f2521417b890125ee0ab2b0bc3c714594d7e190935eac2b1c74a34832125120eec9afd615021e42dc9af835eac2b0c849fb821f00f2095c099835eac271264327561184ce0c6c116960f86ea0b34b06c81f10694fee37293faa50309c4940414b82da052ab05c279221d582617e93f8a87f3b0ca1f8e92ac0f48f40708097077d5816086814aac071c3cb00d5772bff4d94a2055fd863605fc28490c3257957ee398909b217a44ec32e919aabf31a4438786208707241442988ff10660e0c21c815706ed4d4e3928707109a212c3d3909b26a61d7aabbc6ab2aed57de35084ceabeb00ec037803900da0e4c1ad55f3a6960d72ae2c02d009a5712225c02b08965712af8c21b0411432e27a90caabdf1a2441551a38ebe46848d152c7a7f21c9421793f08ccf12bc33392c6abdb09cc15655ebabb64ee29f8d3f129095236a4695e584be193a9fcc6a70d124fe4a425403878a1a24af287ad280557a635383cf05fe525a90fc3cf05f2098c90f55e78792099c90491a123355796107826523f5578e1e4875f11da42f41f787312336197493846db8bce05fc3be877b0cba196c36d8546abc3126424055df8ebe208497755dd8e2e5752aedc023004e0642a0ed41d0d91576634a87172baa4fa497851958d3e09cc8ca55d7a66a5212938d27122752cee59d85e7199d500e18c83cb280557561c0872b0e854c7e30a931ea4571d5c915559f82ba567a42ec49110b937860d48de0aa0f0594a83556b82ae55aaa9fc48d2a7d04d60b98134a5931c94964511382ba444a9cbc495272d))) (q (ReplayFast.packedGroup 6 0xe14395831b07d259ec5b28439086e0ddc18187f68b0723dc42988ed217a23cc44f8833070a1cac18d967b23362d9421c874506ee09b42c1819b26d55a4e2dc8c74ad232edc17c8bfcad1f1cacb475601ac025a34198568f862e1482b46c5b915b9580619896012d1716e456f568787e6501211bc1ff046d18a635287270c515a068f49674ac035a04198960114fd501693e916f2809580638896012d0e5a26b0a88f2ad0f1a2cb43950e98af170c62b5687878645cc1cc568581825a0e8e681eaad0316e4198547382120574a39567f8e4e1d0aa02c3d32809467e1f383008663467c1988b08acfb1d4418d91f50e6e430a198d19f06622c12b35d66b23e959ee1f492bc91531c2c454563dac7a464a5b2c70b16c959c63859670acef1aa4363567588aa4cc2871c02102653ed60e481f0915710bc21a8fb491531ca48714817a72a065a145c68f0c4222ac44e8817118e0a2c32e86c88dbb1a3c10790eb0c421b7445453f38d121b1a820c6a90d12115477dd33117834fcc36343318662467cb3a85abac7628fa1cec64729ad0cc6b3b919f2cea0cc41e18a752c3a20f48cd839d0a0e2b8a198d6752cee0e348cf83850f2a0cc4820826f0d3e1c2c2d5820b055a0bdc1f48a75078a2f022d5c72b0ea21c2c8758c49078a16ac77d882d0a3a239c3a2504187d20e341c2841b208259e61e28a74acef467c9d48794ac2718f4b098642aceb0cc48cf8a8ca33b089c8ce8436903b0b3440e8628ace720f41ce919aa9a71a24a6995dca80f099c17e9407073d59c630787272c8157c619195f0acdf1ae439c863cac3b1c2cb0a439dac3a1cac385839d2cdb2374a20561d878a1c2c1f4961cacd7585441e56698ea2223c44a88d3235219841d356678e560f1418c83890ea2213c4268521107619848cd45218e161482745d619107d22d623788b5097d36067458d80accb501c8cd56638e725442b2dcfc91d5206f479755f184e257c2b22c66f0d060acaa43c2ff290d467e3c88b0706624bb43c88ae10e161e44283919f15e958ee17f8fd0ac470bfc21d55c1807600dc11455bf8e161154a2093e92661467e30687510636467aad2c17f15c14bb63c88a8aa5730f1c51e4eb383563aca829c4f308c9326e346868919353fc6463889f0e913dbe70095b49e9b1cac9764f2783563ea277ed34321d93bee6fe92b89deb02f42f28ebe8ccf3e847b081b31e45169634d88bc86df096c185433186de0cc43c886670b4a104c77a4ea39d463c9c0de8fb29d1714a429690528b4b1694b2a87911d153bd658182fd14b1199e3c885a50cce104cb2a8e8bac7e0e341808645209d39ee2188c3398663d340d58e8a9867069c0d18ec496cf2d9c6194d819df6149c77e4c339f563c940de8ea096cf56fc7a381ab1d1121167b18fab03663c92333cff10b4a1e4428d8667075a0ed47b7884526924c2c9c2835b043a0c4403b864f16ce569478048458f2221145b3c385160d211619683b5075a105414187910a362d9c99c952921da30cc4228a1f289a0454b1d4845aa52211477a96451cf530ce0b99384908b0eb41cb815d143e36040828013024a21141ea4b678a362d9c7cc86052b9a30ca5b3c51b2b4a3bbca728b67143d5696090835b06be2c0c583820b0e0a1cacb114f6f9fe2199c20a87911ede5694ae056458356287aae0d63f071a2c1c5398a1f0e560c5cae088e72bba2bd27b7c51b298a1e44b1f838d2cb658fc1c68a1f1b0204545b346679fe210543c085a50f22146c79a838d2c7e199c98581392cbe3dbc7718edd2c8a3bfa7b7cf352c7e2c0c5838a731ede1c2c395884f086e0ce4b11d0eb15e93dbe44f8b0714e61c2caea4f3584e60c841eb83be8ccf1e4428d838d2c7e3dbc8089663298e04e409b932b29ca199c0328143201e588c79a5663ac8a596e7cc8605186559160d08a1e9fe31694b2a87912c8a0e34b1f8301219e3fc452c822d15f959561eb9288ac8b0e34b1f900aac77491c99c924f289936066c092470292404403981ab249e3aba6c0cb671b024ce4a9456318d521b2aa26cfa11e4606f474f4d819b02069c0d58e86a7df0e148a9c22d2c89199eb1d8f988b4b1e44b1893ef0f22199c2098415147a2c0c52c8b07070a405c42885a50879405e355944a8b4b0c3457085b7153a287c2d28191012a36042f28deb89d62ac26c0d0111d6a491c0d18f3a8b4b2b843a78b0314b21aac583830d022a37ac0d38d810b4937ae0878ef50a5a377457a4b67a022069c79a4667a2a61e44333960b071a28f45838a73070a0f3c8204667a7de454c3c8851b061a2d9c80b8a3d1606296450f868f0d562b841318deb1bce1e443338ab1289a55d42f08ad2a02f405c218900b28d20e348878679061e1b949af564b8826591e13c83bcac773dbc0d09010a7df454cb1d84130f2228f45818a590d56464c463889f27dd58fe5398389160d58ee1de83bb0cf258e637a878eac6328f417f8b02ac47154c5a35153ac461b048a983b3075a1e441f283210a360c0497086e52c62191c9c294d71a420d82b18c2ed044e2c0c5838afd0e160e14b225623a2a60eb43c8830d16ee379c6f590270b4b28f452c8ae10b4a2c0c131868f0d56586a8a9c79107ca0c8458b8b7722a54fbe58393098e1651028a9c79107862c1c3858bc0962f104c9844331962e0cc43ca50ffa616) (q (ReplayFast.packedGroup 6 0x1b0c97256eb8e165baa470c5e111c15c960a285a0ae4719a4267849b09fd5c8612d910aae3f11e42274cb78d4e1acc65b5671ace22374b3f571d84ca50cab8dc22d107a5c664198374ae2f01d40669242ac5758ac43e48b984ce22e2b8ad0d305d95c4e283964111a623f441e91af074f169c1d35429a8524cc297cc3d9221e19c497c45a58ea2099425485a4ae230f0c3b6570f84a608ea470c3ff06361d44283817f2e1e16bc332865f21862382b87c3ff063605fcb34570d8e4a45ea27ec4fd23215c2ea108196ad831c2c28296c0ae1318543228e4ca6c7023cac1451f881e44ea202c4050d6a099c9b1432f8d121c94385890111fe147c8f4889f0c420cbc3a1451f8c1a1c943a6870b120223fc8f4889f0a3e234a45cc6b7095222e2b4ec4af2d395c1e06b81deae0b19e41585703a9aa0772a13d09b217a509a939d27323fd5c062ef8b40adff1e748d856fd8dd244241ae56fbace6293ab7cca812def0f245765341a68217c2b78c73b0e055ba61c4872511e15b7601e80391b015b361a28702ad1f20ec36f838ea55b1e743c5516fa2de4ab2b02c1692c0951961bb813b0ae14e1e23f873d0d765192708c3f92ddd31eeb7b8a3282535b340944c45ac720f0240dc60f0d6208b440d4c378f361daa60dc71d0ed504a60948a94980717b46724bbf96e22efc17c8c0297c7311460d83d118f52cbe12d92a6825304a43858b2f15de0fd457492c715c92cbe9c3869d0ea65b74a61838d025230dcb78874d0e4a0fd4b748a692df2384470790512d1e0eac47f88c122761a8c34284b3165e10445f156f982521e6ab74d6dd29860e34094879b209130deb6e94c30e165bc439283f5186e1b64b748c78986f306c61b831b0a0e32e2b73d6e715d95bde1e98aecadbb5b749c396f58d3a5152b6eca812de25b749c34cb98e9a32e2b79d5bb2bc55bc60948aee925b141449654efa9de236a496c92d2d631d4441d96b0addf1ad489d4be38d6a2f8ab75d3310a4e1d02478c3cf11e15ba6392870b27e15b7636c8a6902521e6cb6dc69d2dd51b661f787250e9a0e2418c83c50db21484657c83d195d32e636c86e311a646a4657c8ff284d1b6633086d89087210c2d74b2f965e32e42f785e7195d32e668385e519715b4e0ef81db012a03725f1c6b317c531161e483c518892cbe5ab8b4b0bc62cba9d8c69907a649c29c3c51b2b1134162b8856f0a2a120a5b2d4d503b124b646e8b64925301dc9d84129825224a45748ad72dd21c2c496492982525b4c56b4129a70e1dc4494851b2db63414094869d25f22a02682cd0518e61a7497c56db95d25b7428d96db02515b7657493872dba3412b76c38923f95bae38e8766add3146c09456e787a229a29c3c51b0eb24e1ab72d0771d8e06f47a756abad560f02b71c3b30d095ac636f88d0accf0fb41cf561d8e760c3a956c3d325594a2624d846892530cc4b6892892dc61c2c49485b114ce2b7451886dd15b124a63ce85b114ce2b7449589292d622934b3d8a7f078a0e24b0e96672d6a141450996bd158d5ac6b588ad8acf71d5436092e507b659eab71c33115ae0cc4574928906625b8cb69c5072da55b8e94496d106625b8a5b8c2ff05fa2dc2b71c70b0f3a24b65408a69125a28cc36e8ae4925b24bc496875507b65b8c52786c12cf64b92b71d6b115c959ee8d996c6a5130cc4b68967b0b622b742d8879d2dc64a22b70c38507d25b8496e56e3ac764ea451852898b6216043ce869d0e161e7453f83d906425b1c944839914624b7480b88e2adc3239c4298438adbf2824b6bc4172a215ae61ec96b8acf70cc4b3d96d6adbb58ec9d48bb4acf72ba4b6d879ca5274a4cb3d4817a842205ab6dd63b275228cab6bc3312dad5b6699c93bcacbb11f4a3252898e3a1d5490d92891e6a1e043c1841528425972b6bc79d0a36304c54056d186625b442d885bd15255b56909817900ee1682b69d61d14d15b46b668a94ad9f0f6c94856cd8b6e2b5a949d29325b92e462db8b9098274ea438e83d90c720c8485784150ce2304aadec2f92b79048e0918188ad935b2496e4b7f878e2dfab65c17903f11b761c486dcad93504c46d56c7882648faa09c72b28255b163a8831b0e565b0e9a892dc8c771ae431d56c18e524d4445452e58d3e486c97256bf893a11a28e0c7a102aa4702b5ec73b2d6558f635287272c79508e17e9422ace70e24ae1561d878a5874b3956bb83ce0fcc21e46dd879e1b72b5cc4132c155ade39d856cad6b079c1f98438ad671b0420b878ea5bb1cac96e56b185fa1aaca69461f8e82149c30f4015802a1f5ab57c2f705614ab61f892aca18f0f4453a5053a0a6133a32ac3c90e960fa418d87370caa431c3af56ada17a1b7ab55c27307c91b7e33086df073d5aa63cf87baad4f05fc57156a5a6ba10dc10582f7055d5a8e1e083bd06420f92b50c3f114855a5613c841107791c46190962686630cc43ac87110f2958062dc8ae28e230cc4b00969507d21c44580569fa34249f2388c5b90b070f24388969f0b06195ca87569f87921c441c2872b0636466c2c1883d2a1e227c32a851d0e895a7635b88bcad2b0cc4b4a968a90171b043c747f990161fe228fc7410a3e4cc2b4ac3312c0217dc38883c90d161d7c4798833113e23b485e88f710a65a52b4dc04b009a190ab4cc683055d5a5e35286c8ad2b) (ReplayFast.packedGroup 6 0x1a7c38e838d20920f145bf4b9f8a0e09ac19883e9070a1c2c395831b0cb20f0c5bed6b1109a237421c92dd03c6278e2bc86088cb3451c3b6876b0d3e1c741c690490b6e0f141e38b7c84d709ac38584010e5656ec89d86590cba0c6c3a89713080256eca428adc93971cf4b9a426b88021cacadd913b0d4638448b291af290a2e7c650826b199e336459d89cb17d627242ef80d719921cf423f92f50c86139c2518253046613c425d807f0b2242ea135cca1173e278cadd91af08021cac89d86a31c225214135831b213219c434f83851976177c2f38cbf196e2fd45d88b4323ea3f4406b883d05ee5c641774cbfab7646bc4f1826b080252148b290990d3e32ec395831b178634741e387092e5132ee20095bb290a34245db87092cd5328620095bb235e52146508ccf0b9a3352650c26b13c61dc46144b9f880256eca42872b22761acc65089e304d6100439595bb22761acca42909919761a7c384966b173d30a638d8c3693c730a465f870b08021cacadd913b0d661a8c32c9165235e52141c28cc108020c6c3a88d0f1a4a141c2ef95b513c6340265fcc292b761004a428d1b19be32fc6875733906632ba349d3e90d25346e61495bb080246bca428d0f0b9a346ab94c5a3197156ee47e883b23ea56ecb0a8709146956eeadd826b0d3e585438290aeac2b585447f5727878a298aaeac69f2131571e1e28a66ab7756ec614c3c9185156ee47f889f15ea54363849440a8cb0f1453952eb9076456c97553578e16160496e5331835e4daa992c6a70d8d2e5e3468b96a3bf056c8ef437b808601041bd48238e3e14f42a0845f10454bae97585ae997f100439591af22ca32fcb9952d58cee133a959c70d2ba949de998921508a215e429e52158e121d028cec89f195d3dc63a997269957106c0ee4c35893a15124f1c22725a9208e097807e8e5b11442a246938e121a4c31046db8d3e4aca1e5ca39079629ba203c12919a90c16361973e84d7278c13585f70ee21e5c1e18c2908020e5c36d872d0786100418d872b04d632bc4198c29080a278c0cc8305195617348d788fd120a20ec429912904c20e1452c8375086e1b0c06b822726490c164f1872d0786100418d872b04d632bc44f8833185256ec2029215080e46bc359890111fa2414453883b10a64af41c2837706ea10dc21c810b048607a458894bb0fca208c3638304962315fc3a346db883a482c93b4407878630a44f18ab087071b0c973426b93c60f0c6148aed0786100418d872b195e20cc614840513c61dc41cb83830e5a09ac20e8ae1080e2c4458a83852bf61b0c137837510964672203c40721661b6a135c72d186a0e0c1e18c2913c60664655826b080252148d79165197f177c680850f0b1247fc6924cab8786100418d872b195e20cc614840513c62ffc5dd83852bf61b0c06b826f06ea212c1139325086d1cb64f1839705060f8a1c1c3c308020c6c3958caf106630a461a89e3195623f441d92bd2b4a09ae1e188fd107644a41358401257a2414429831b0e5632bc44f9131106630a420289e315c20e141c1818106ee0dd421b843901de1cb2655c4010e560c6c89d91af22ca1acc6558385197e143c2c49464997b0e141bb4ca98cb616ba621c5710e7a446200ac015022530d64f1973b07862b0c614c72b0e0e5bca4f1c77113c630a42fb879b186a0f74654946d2e8130d63b88c290bee1e6c1e1840106361cac6578833072e0e34621946d070a57ec1ba90511096089c20d843705ee30d4361935705de09bc1ef4c358bee13da614c9e3078630a41ee8c35146610041c295fb109610dc17b843906361cac657883306ea089c1bb8771072e32f40cc819b034e10740c98f86997b1cac18d8405140628e419d80d70d4e1b0c1778261286530d62008385078657ec4258437087203bc18d872b195e20cc1bb815706ea30a41ee89e3113e44c42028b9f11fa20ec95e91290216066c135872c973f521489d86b3173d30a6b9c870d0786100418d872b195e227c8988833080a5cec61483852bf60ddc1ba884b086e10e40ab80ef186a1974135913b11fa20ec65e92bc986b44a4a1991a90d4e1ab44828c35235d30a6b9c870d0786100418d872b195e227c8988833080a30a447e89051076214c95e912904d60e141c1843708720ddc1ba80ef197b066c085872d83d6090c3f987dd100e08bc396950d0e8d32a64f1973b18860f745164c43ae721c34b9d8a6293c75ce438683c30e560c6c20287532e760994ae3943323521a9c35686b3120a46bc6218af90ba6176c2e68cb1199e30ec6738bfd13c627847b88b4e98870f0cae391a9120a46bc13294330d5a1a9cb9c87092e7632a455f8d090bbe2ba457c8cb7159d2d160fe8b45042930d66188c4b188630ec2ef8c35196f143cb9e4ca98786571c8d48905235e0994a1986b30d5a1a9c200831b0e5632bc419973b194232dc65e838506ee04ec65885df1952143c2c49728ae8328c42d98a28ae7f035c177573d8b1247fa7b8d44f08fe035c7b890beae771c2cb9cc3c3080257ec46d9440ae6f1604094573588fe15dab99d48522761acc6604c29a90a44ec3598c28a5ab11fc96a56f386361004b79573184de0bbab97d72d02f61822b96d5b10c110a3e147829d0d095c661139718a8cb1cf4a32572b8b7229fab94c73d0ae14bf61c092fcae4f))))) (q (q (q (ReplayFast.packedGroup 6 0x180c7e5575d9a261c141fa975bac2a4c1abacc4eb17cd5a7eb4f8adcaeaf5c343539755abde2402a25d70d0d4e512c48057538e3a1c7c17057518d4e1ad45f5574fa58e2afaba6c7252e1a4cd490a574b87ea2302974cac10b622b7a410c3f925d11df638f9588880720843be43a388060e8aba3c19326fa09cc1584bd788022f5ab45c263071d58ae133969c9a27344c38f968b1581238639b88e0a2531bac37285768abf58ac2af50c38e9a0c6c86191289a275d1c38e8d12ae9349b42af57478e3e2b0438e85b9160d5d16353877ca3471e748af43cd84ca0f348d148b58e6622d2ba1c929251d55de4639576ae831a241e4920911ea5cfe4539422ae7b1cc4b79573b86621e728b7d16f24f946fe8df871f157549ce38286eb24e5126624c82590c9d514e35d9452ac27495c10e9612ae6b16fc0945205a40a1f429a9c38526a610e28dfd1bf2e695ce635985e30eed5cd638e8af4ae5310543c5569f920223fc8f4889f2d3d37763448ddcae37450c89d4ddd8d9237744638527113e4852b8cc8f52e27229cabb56fda28a4822b75c7710e3a1c7c1988ac32dc31c7c55f8ac115761b943c786c12c062922b60c77106615ac61368a7ead3f1c94b755679892e1212b38c2fd173d59b607f8312acd74c3c0895573894655cab26ced303463d72b20c3890e1a1d0ab0fc48509cd582617f8b9ea2f71cbc8bd55dd81ae42fc277848486571c943bb42078d0a081c19555c789364f6238cc3170e322342ac6c1792b1950be398942eab771e448ec44db90ea136aadac3fb1519514604180bea52b0a7cad35157a0723bdc295902e9c270f6caea4b1f87e62c7a707c17121e9345619483c0929310b4828451d8a3a29d2496c33102511476496894907861c2c1c68015151a0f6c28e935d105b28fc1078af68a3b0c5c38583850e56209441688e725ba4d5c09483311c26383c28e87b6925b24b4b008d14929325248ab838d070a412494a83d116154a564a490c718a9455e19887969293455c94a812912922a7a94ac5b115c525261989146928b09e494a45ab8b662a7a0c0c1cf05dd005613585ab002a1c3453a401584d616acb3c8a75160a2b8c1358949128a2bdc1c283e906361caca20961f11ba0604b58850b002916ae2d59450aa771b1ca2dc8a7107d51461358b0b27e71c1c5a2966c8b574ea413585ab16094fa61e38a3ea6cb14fc28884629c93041c7244b4587922d129aad69f23e90dde25588bc841b142432a4015abba236c41788dd104e20ec395870921d6083418d826d07d20f14b0f839f067a0ddc0448014a6631c1c96e88dd168b20ec3d3919b0cae1d7a120c24116894c2637f96fca5e309f4b2652b987924ae2972c3f92c114b4e07492d2828701940a1529b8e761e2a949c75325c945f638a917c99371a2c64d52518d2a4bc28cac3db232946be302945a84030804a9d51558eae4552886c70f28a143ce3849250a17701d42804e4780ea193a349c6932489390634a92f127d2491271dd6d301ea077a692c31b2e36480a44ac23f045d198625084f88c771ce431d43a5911e225446991a90cc20e9268ece3b11a1346e3c390f30f1530e603d8c389a17080c11e4cdf80e613e266cc0772535333e06b90be997f1a2465dd215192f4d94b3b4c3980e613ea613c6a50d8d2dfe04393308cb31d5439d87030aee44340b7858382320522167c60d26a24852136c659059e04a42d8826d07922b821d3c267073d0b3e61383a7070a0fa4135833116fe19641678583192e343a613c3c904d60cc45bf8659059e0e1418d8c27192e30e493f8afc992f32cc385927f1a1a454c1b38bff23da33a261cc70b2ce1309e1e4865916052e7e346963096ff19641358b7f173e34525bfc65904d624b62dc8b0a8cb30e1432c892d025209b41e18b7f04d61964496812904da4d5c47188a7059e0f0c1e296d10d3a42bc38e8c27187630e45bec6a927e524b618d872b070a0fa432c826b06622df464b892d059e1c2c56391ed197620ec1cf8267067532ee93f83850e5620c446e837725ba04ec2bc873b194315bc24a8d04992f0f1cae386db14612df61358ae30cb30e1413585b102520cc41d383c30cb10e9e13585b102520cc428383e9070a1c2c395831b16f90b3e385851b0e560c6c3a882cf074e04a43ce858126ae16c413688dd0792325c8f085971c8223442828ce8992f0e9c094826d059e09ac600c3c916150e9e1d382cf07d2160c13583310e16146c68a91e124fe33a468693550afa183cb624b9f87d2160a1d3c26b06620fa4385872b06364c2446e883b2c8219841d38e46859f0e14385826b0e560c6c3a88b9f025216049ab88dd11b620ec8fa85b104da0f0c1e282cf0a3630048f0859720c639041c687b70e3a14143b4869f175930065de86db18810b3e5cf831b0e5609ac1c283e902524d5c46e88e3107647d42d888db105e0ddc09d88e710a6207c3a996d114622b7490d93cf149a1aac46482fd059e05f4b5d843d0176284c0f181d884db16c418d872b07d20e149ab88db105e0ddc473885311ba20ec2c0870b125a5ad4b709293073e055c136936a925b1c2c4964b9f973e09ac19883e9070a1c2c395831b0ea22dfc1e18ca12c76501c60091e1125a2b1a600c753177a342c600921b279e56fc64b4ca19a2234248f0860d2d82339a5bfc76d0ed6) (q (ReplayFast.packedGroup 6 0x15723f8d1bf1a261c7c0e187f116622cec20a88a911ba1e9c2dc920917770f2453f4b3b8e3e2cc41a7871d0dca5cec3c547f18dca1c74689834f16621c7c3f881291776070c38283312e5249fc1368b3a97775cec8934b3b8afa2a1462e8c628fe31c7c2d8871d15c1070e689871f17a604a42df81c30e3e09b468941c397a62cc438e86e503861fc420a92ac8fe31c7454541c38e3a2a2c38e8bd91562344c38f8bd302522cec38e81c30b622d420e1c0bd0bb216c42049357070a079c46d88e70fe2214c0e196bb02fa0be479a8bba97b32f4c598871d0dca32ca5e9cb3116761c7c1a78d13237e1b945e98bf117fa2f6430f86a317f23774ba0872715092f665e98b3b0e3e344c8df871d0e0a2f643958be097fb2f4c59d871f1a261c745fe82fd17b12ff65e98b3b0e3e344c17e8bf984da5a4a5f8cb310e3e0d3c3728cd097cf09cc1eb90dc97c30e145c74bd397a62cc459d871f069e344c8df871d0dca2f845f38331056e1e1c93f91e10f165ca433486a30c8a2fc464885a71f221cac1d6923d1bba3b5417b8b77057e4a0411e900697e333045b085e519212f9e5f08b3116761c7c1a78d130e3a1c14b9d927f1a1a4fbc6874be18e3e2cec68991bf2c065a325e9c71f17be1c74689872b167646fc38283851a022e3e3448c8a96772cec5c7871f1662344c3728bd317ea457c1368c6e97a72cc438e91ed181633a45fe4b3b8e3e0d3c1988b3b17a52f661368c80971f2e3c5e9cd130e3e2cc41a7871d0dca5cec5e991e123da32445ff8be70bca09b458a972917b12f4e5fc915f04da31c25c7c7051a2646fc598871f19d21c741a7973b16762f8435494190d121b945f891ed0c3e2dbc395826d070a2f4c875941d07ae082c5c74bf197e2457c1368c6c97c31b948938be123da329259dcb3b0e3d33a62dc871e99a31ae430f4cb38f3a449a64ec3c9266131861f6872b06360e146304c938f3a0b62630ccbd173b066c21c471f9a2631848df8691173a1c7c3828c9314f53256284817f0b5d324e1e496892a1d324693f91b699170bf4355941c98cb0f1c8fa91eb2d69318638e871f15853176394846f0d5e509262bc38517f702f409f943e973b2e7438f8abe973b344c8df87050d122e74aff9422973b0e5c5988b9d1486104cb704b9d96621c7438f86e517de104c8af96eb23452e3e17b959696632cc438f834f15892d7e3229078968f41e483484311f9922e63a888b896775cd46894b31869e1c74585834f2c01152e0e3854a8efb4934a8746ad90d2236c96e461f86621e1a28fc6bb08fe272c0e884e6881f1c9462e434f8d5a2cc435a8771069e1084bae861f0bde179c68987250e3a1c142078cb3167659545ce440f9a26103c39286ad1662384447f889f237e4b94bae861f0bda179c9398ce6881f1ab4598975d0c3e179c3be8d13237e1c1428f840e8d5b344c3be975d0c3e176c09485ef0bda179c38e87050d5a32cc6748c65191a3432598d75d0c3e17bc2f685e7069e344c38286eb0dca2f845f89453191a2fea356c61f2eba179c3be85ef168e3184bae861f0bce17b4689877d0bb604a4382872516622d1c1fd8b8f0d5a2d7a5c7c5c327622e3a5cecc5717392d1e5a38b311a261df4bae861f0bce1c948df870524ca2edc62bc40d27612d1e689877d2eba187c2ed81290bde179c35384eb19612cc6bae861f0bde179c37486e7168e2cc43568c57279e2a9262bd75d0bde179c3be8c5718c3170c6454c579a261df4bae85db025217b42f38b5f8b8632446328c94968f344c3be975d0c3e17bc2f386e90dce2cec9e7826b18ad2cee1358c609663344c8df877d2eba179c392965507ce5a7c89d461f869e1df468991bf0e3a1c1430f8b5124ca2d3a30fc34f0efa344c8df871d0c3e16e49728b608c3f344c3be975d0b9a04a42ef85e3069e1c743828c9316622d1c58a8c65191a2d7a28fc6910e4a187c28f440f869e5d7468987250e3a1c1437586e516a234342f6840f0a3e2cec6744c938b721df262ed5d724292f7e2dc8ac6869f344c1358bdf069e3172646c3f529b2510262ec71d1a261c9438283f5070a4fc46874bdf869e33443be975d1a261c742e685e3025231749229271191a5d645ef4c8d9a261df4bae85cd0252177c2f1871d0dd637ac2088279191a324c64e91352b924bd48ff824f25e549c62db877ca48b344c8df86ad0e4a0fd41c2913b266a491262ecd130efa5d742e681290bc61c7463184eb0b6e31721a7c77d0b7229fc38291bf1a261df41a792658d221c94353914d2412377421292c6a29b1a9c39288f511e623b4453889f21361b243a1842929090d3e668834f19ee2ff21a7cbfd069e344c38e84110ee20fd41c2879520a1187e48088ff23d2227c30f4cd19a261c943828ca3ac2a384228fc6b50a3d2cee651914c8efb1c7459d877c994711ac47f94370ad9319636186eb0dca47fc23f92f50b1e49943214c5f98be2cdc2ef8b3498bf179c2f68cc496775d4cbae871d0e3e2cec66885e309d6328a59dcc5f2eba1c7c1fa92710d4e2cea62fc7050e3e344c39291bf0d22317c632975124e20fe45215271a37e1a4468987250e3e1c14ba7927098cb0f241f7975124e1317e689826b09d65d7438f9761082231942f18c5eaec31c7c27583f515425d7468987250e0a1acc2f193b114fe5954518575f8c02) (ReplayFast.packedGroup 6 0x1ffc6208c4918aa30849b0870f1b864d549994c418dfe186437487f106ba0d7c96894e6987f0a146ff86150c320db46e7823904a6389a600c28506fe37fa5d5c0490096440a161c2c31756486c61f4baba18e2c2a311cd951afa0db46cc42c392961bfc16182bb0cfa188c1df8bab0eb22c325d5c6ff0cfa0aec1618623077e1854374828506ba434c3398c0117b6322490d957129be0bbc17681cf0839188e3118bab18034fa490d8c0097570a1437f87f10cfa2eac5ed83b92d5a10825d5c2850dfe1fc4374835f021e452c04a861506ba434c339867d05de55c490d8b0a8c470a1437f87f10dd20d7c087914b012a18541ae90d3041619cc33e8a5b15ee0bbc34882f7160a1a9431195f89127198c88142c38c2a2bfa15dc6150c320adc11e82bb0836374414288931c050aee30a82c30575224e1c28baa8b5b0dfc1078dbe8577185430c82b7047a16b41428dcb05763cd43bf42bb85760adc18645ad8c2a186415b823d050a16b46e58dd108420eb40e48dcf086236a215dc2bb0b5b1854161c22d15fd0aee30a8619056e08f46e88dc9084258441e183ad0c2a186415b823d1b2a34ac1428dcb070a0dfc21a82f91b52073c6ae8dd505760b0c5e5921b1e6a312462a8c410b5a224ab08c2851b9610bc6e751039b0e0db46e74c838e6a1ac41fe9610975734a41168c10850b5374726879519065bac14296e129ba19cc33e921b071a440c198839d1b8e37dc60682ef2a3e353c14396151755440e33586170dd244948ec846699074d141428c830f36440aba7cb092e6b0054546571f80ea4ef2641d4dd19055bbe2478e3eadd7475c12b82850dfa1ba49b8839300f615042a856e18c2a1864a384d479a8e352c2958d32ac3705ec1c9807d0b414a66b56962699071e6472642858c320a1412b821f243653743ca8e4c905b0d341c64285adc2537471892991b8e1bf43748ac5050a1e5490d882d0a8a0d3453a4285adc253747189299158a371c6978c831c4e1e5457b86890c2a2bfc352860b2436572c51f8a9f15c60a14255961aa533537494c851b29b614b46bc54db869a527294cc7950cd6536a641c66b0dd20e3458094d9002a4a6464156e1a9ba3932b56c18b031a452a6f6cded1be156b612e8cc0aae31864ab84e338c2a097cad64d7b9c6635ea6d3cd391b560a1c6d3477d8efa1d0a7f3c7271fcd36466be8d5703463642b55cd931b2e0a1c69b569f894a3302185c06f00d60c2ab4dc1c503e15a4e6ed8dbf050e3502b45c86308e135966ac8d6108623592b42c2af07c5593e30a86170aca1212b1ec5372b2d58de0b581f0ac5751f42b856158cd6426437e86e9069a18042a04ded9ae214ac6f6560d84a64572b00c615271301dc9c455e38d4a5062aebc24f0625565e24e8550ab0f52646dc54e7821a489aa6fd4e729bd560630c82992ae3095410f54f381f2181490940098012574aa6cc7952e1151fe08a94f2a8af33648a7c4a109fd3c26287914e9d033c2477b82c11d0146ee25091ba825304a457554538d32543aa1fd6ab077550de385963ca84b04a44e253ef85f20bfc4bc53dbae6e1d129d8c50f0b354eae3349570a6af1afc25984e6a69751b42d0432b8d660caa99ac6b90e725a6a998d22f1f994b0e86e8cce88471c1c34586a70e4a45349618423084a5072961d14d0e0e1a2c3538725290a4fc4480842f27c545363458707229a543a2aec2fd0aba508a939c6992d1543a601d90e8a4e3125c9c5856500521202922c73107ea47ca91bc049009a15da8ffc6630ae147c637a964ea26748dc060512f81065a125ddc15b26d522de02695868f571adc18d83e90e6e08b45dd88af116e20ec3d58837240644cc89751bf89661174b8f42d38d3e42ba168d18d2c1a0b4a165c2d10cba0b2a8dbd3db0c550b3635882cca3470e3482851a187b2582a895c0d9249e4b2a764c19d1d91437624a848497771ccc5dd43cd8d320f32692c7351a4937ae30a873d08fe1aec4e587030c860464a3f4d138976034c2734ce98d1e586a668c7510ebe23d447696ad2c55224e3068691112648221d1c2670745330630a864a99671c3caf14ca98802515a640c68b0ebd1126321863d08925782166c3fd240608b48f882cc98db070c92b823504a20d7262bc259043d302e48096ee97ff0c9c13e83c097fb09449a54bf99e9e068c7634bf184c60be440d4be18f3651b25ecd09b111614242ef8ca923212f4e237905a97771abc8954b618a12234a59dc69f16631e6c3b64b15811e00b2586cc0115191fc60e1803b00720d8238fc1c300de00ec01c806d2c6d0d560e1835d06aa0d8a38ed1090933190c24c863c8b7f0bfc586455da75610ea1a7d1a1074d070e38f855d0b72344c38f81c30afa1ca43f88b31069e46fc38e87050dca1d0447188a72e7616fc5b0868928462c548af8b3a8b7f1c7c68981c30e521c142be874111b621a42ae85e1258515762ae8d130e3e04a438e95808abb157459886e50b7e449c55245bf8e3e0d3c198455d9a261c7c0e1857d0e521c142ae889f0e81157638291bf1a261c7c0e1855d0b7e04a434888f30ebe0f0c5e984d10a921fc4598834f0dda0cc41e48bbb2d8e581c62b8a429777157438291bf0d2223cc5dd875e97a71fc45094b3b84da2c922aed1bf1a261c7c0e1857d0a0a1ca43f8871d242a236c4348b510bd6))) (q (ReplayFast.packedGroup 6 0x4346448149010203440528da91ad11ebe6b08d670447353ca6880ab1ace355c6ce81650c2e348c24d8463097a1bf437485510a8200f430a8619005e36cca5990e71aaa34ec3d790e123920a0c0529591010202146d6914b025a043c11196aa9b5b011c6b54d619b5a01246b04dad9882348c24d85510c2e118c6b3803d1b5a353c62080ab1b3a059430b8d230936118c25e86fd0dd215442a08615005e03ac6d994b321ce355469d87af23920294ac880851ad6224c6d14db3815603ac0b28d23007a04340b48c89029202040cc80a523921fd42ff81ea9ad335a48ed4dad8dfa186411f91ef104608826c9c02f21c21ecc14182870f7e4424abc8d929b5300fc6b54d699ad235aa6adc02f0f6643843df8283050e56448848d5a9ad3185c691849b08c612f405586151aaa44642688d691c893676691849b1c7e56b46ce8df09b4f097c8c34d9d8156348c21a8e331c0d35a60d593749acf36346914bdf97be2ad26b0cd7d009a35760618926991301246444d5980ce33026abc0ef01d634fa6aad6ef1c71354e2aa87b49a7701140218dd298af00cc0178d3a88bf0674b419598818738fca7b8e388157348cb8480ab0186117c0798c568c9309ac53e40c3818619246b54bdf97be2b4a324c0ab2e121924080817118af181c0fd46499a46030cb8480ab0c92367424f8e330c2e54c428d86152c7a18149e28d530202192c2a482531b52315c0e681c91aaa355c9c88d6898af35746b083691acd192605580f32e12181ca4781fa8157030c69186fd0c2e1ba46ac8db92a62192405585408c93185c6dc963d1b6a127c23184bd0c2a363488192332b5a34e43248db31b5a36ac62b823f008a123c0b380ed21c135be12f910a8157363424d95ad18ae34e46d580ed0c2e118c25e85510a3658f4a6e8d6f1b5a057c05587bf0faa04ac19694ad1c79315e30c828318ae369a71ac6190c2e011c0468e34a207138c88c4e35805a36de37e86ff0396071c08f40c39a46030c6db8e3509361542871c6ab1df71a2477d50dd923209ac49f4e359c6a1bf437485410202180c37e86e924261502653c4d10bae329a863cd4909a6353271acd231b1a18542689119017600f48638049021a38d491350c79a4658f430a84d122321bf437885730ce619ac3748d89180e181ca67878703021acc5658ad3159e2b443488efa9b6f185426891191b66134c6db4dc98cc61502061cd23018652bc6e44e49839a491a6e4c6fd0c2e1ba424d81010aa2118c25e8e4926ea06648638dc90a81431e0b88e490c2e126c23184bd26ea06647dac10103e138d66df86f10dfa38d2724cd8d1a9d38d6b1e856c9c63055472447cd901a1f3270cc5a70ab24daa6d4c45f03e5030e30a8617093636342318d39097a020c07280a50f761f1406182b71b7258346d482bf225a36aa6d8c6fd0c2e1ba42338db108c537fe2dd8aa49b9703e46f14dc982f207c26e1c6032425117e01e86fd0c2e01ec03c806500e605e42a8846310461bf4374845f0a8205c4aa881309b1b185c24d93689b17180cabf4d899b1a362c2a785531b11362e71a85591b1536fe0b59300962b012408a8b149b6312742a04d9d8dfa185c37485412a6136660e281f29b2b4dcc0514d87a82e06126bfc4972c9d35f637886fd009201342b94d65808e4b5a695c1751a5312842cf4d238c2a19147184c89821a452a63fd0e321b1315657585b5160d31269ad8aed0b662a722e0cae10b822a4a610c5fb02ae07aa603c1712b41224e0238892979f185430b90dc8b0f1614b9b8586962b186430b803716292eae12782db22b92e36268847096f30b74a944b5d85060e7258fc4a10b412c4e07c81771f6925a60bb965e92cf0a7c18645ad81ce03bc6af42c39756066c0ce8d548577360c0868d7083030604a6c42858d9245146404181a43606041f382850dfe312462a82c30fe20f645c683f117b616b415d958116f10aee4b382bb1c19259e339867d180e0bc22d6cc492436315416183d9070a321a161d21b0b5a06041f882c28b5b31240c082850dfe16b45e78c2118022c7a2d6c6192436088c6248c7f0cfa1bfc0c083e707820a141f98b5d0b5a25a458989672d592d764f98c0116b931fe1428c7f0b5a2e3262ac18107ce0a1433e86ff0c320ee463f8b8d07e22f6c62a82230b5a308262ac6730cfa1bfc374930906ba55c41764c539c1a0da46eb4c4987d206060c097089883185430c8c3f849e08e2600cc01009619cc33e8411237a30020c0c1810f29301ea8f969298031bfc94c4bcf8fe226525e5c0f31bc52eae6bf81af1ab12de633e867324421bf437f86150c32185c869835705de0bb420e80d103ae075499d48938072186430b8095021e00b23bfc3ad07c11a56b538a2085872de460382850c32088c2d68bce83030b0c0c0877f07b2486c30a83851a46321c5e58d2916021a548fa86a505fe1ffe9f1883e8eff1dfc161c615050a525215dd6012cb1060615d8285058637fc70c87ff11261ba490d82850ce619f437f841d08361dfc1ae93092ae20604a6f489385860a146ff88930efd1ffe1428dff0ffe0dfc14288931bfe0e1462948938dfe19f41df8dff1756185437487f106ba0d7cb5690d311251ffe6008c3f1b0e0a146ff8bab0c2a186420e819903a607340eb8d9d29be36c46b2808711aa039c6e780bf0f92) (q (ReplayFast.packedGroup 6 0x182c6f78d8301da37c42aa8009087e03946af804f1b56038c37886730ee6224c0b88d9703e6042c0cc81cf016208446fa477381da002422886fd0dd2150c6f68ab48c17013c0f4860b165e36e230ec36d1bad182e62081e91b1e375c1b68e0c8b5b038c1cd9213015603b40278dab009e16b21cdc0ab01da013c1cd86031b5616b60f48db887371bc437e8571015603b400484510dfa1ba45e785ad073637c40f48e3e8b5b002422885578cf619ac267439b9b1214f42608527191d0796301839a815702ac6a481e5009e34e42ab86051aa1155e37886fd0c2a185c2b895851a9d0e6ea598bce83cb07940558d49009e34e437886fd0c2a185c5e785710736125c24185571a6203a469f91af1aa1155e026804f1a721bc4339867d0dfe186430b81cf038e36dc06980d71a8a0f043c7802d12da06021cdc04f1a7205c407181fa857705c40f941e5815635240278d3901c61bc437e81e52d9615c20f2c6f10dfe1bdc30a86e922e248b2055cd3500121bc437e846b087e02ac69981071a9a15642bb81e505760e6c2ab8d31037a134c05845578ab2002421f804f1a72038ca2f923509a202c40df8d4505ce34f41b690d51a810e6e15d8559001210fc69b81b301622d042e58b3e85771564004843f08d6013c69c86f10ce6066405890c71a62073c108c78f194e06020f2c5591a66041c004843f08d6013c69c845103ca066405890c71a62180c0e38d47272234da0f2c5f71a66013c69c800908a21bc433986fd0dd2079430287870a8a06042968c5e83cb1564004843f00aa016407184510dfa1ba46a38d4b0a862cd42c281b3037a220469b8d3110c62e3491a40ab9a6a07940558d3101d2084469f40ab809e34e4004843f08d634d437886fd112634dc08580ab016213446a685770012114433d86fd0cd61ba426795450b4e352c29e8527198902ae4498d3703663532027c0eb0156013c108c1e91a9d07962ac8d4c8163015402c81e4809f02ac0f480e7009e35aa045c4e30111013e055804f03d21bf405592950dd2002422880472922151437f861925a20d8c6bc82bb296d022630a86171959013e055808d01c6013c06e82dd0162011c01b914b020a2eac0f4861925a201546c78dd71b8e38b46448d79057604943eb880126662d74629404f8162011c01b808d229604140558bab03d21864968804f00aa016402b80e3001200d437886730c1613442718e451c72363c6eb8da31b8e34bc21f8c89042206840fe8d790f1e38b40c087730eea0aec09287d10fae218c3f4879f100211c4045808921ae540c2ab85df117a18740c3839b0f710aee6bc861925a2371c19c94a7114a389a108c1d705ba03620f4c4a32b5902c6058819b034e3682058c0ab011a011c01b914b0162186496881051756015402c80e3001207a406e84d109c608446ea8dd3087e15640f2c1e50281084637e86ff0276047c08280ab01c60844a5d8d8906da563c12d8e0b0ab23812108c0ab00b2015c3f287df0fc6200c3f58867057616b471b8dc51c3e169c0fe8187078e0f1410845ad8276002421f84710ab2362472284a12b590aee0048da12aca367a0f4c0ab05ba02340588bab03d237442138dce83d30dcc1b68e0329ba38b20f2c7e310ce11c2055c0ef0b5a355c05581e9008e00dc046914b020a015400481e50a5a35c4a488d97057613442718df51bde17ec2d385592682050215dc0ef001207942938df1094214b46b88d570b5a011ca4880ab0c2a185c2418df51bde1bf46cb813b0de217ec2d385590aee33943008df883cb03bc6ab85ad008e00dc046914b03c6002422886fd0dd207942a2853d292204b46cb8df50bf6169c56b8601071a36ea0f4c1a71be9079607785ad1aae02ac09d86f10dfa07a40f282bb16724d9c27584e3166e4c645938df51bde15dc2dd921b0ab2332a15dc047006e02348a582bb1bd207546cb8df50b4e2ada15dc42b29ea376c15d94db1ae10aee09d86fd0dfe048408f83e9031629ea055c047006e02348a5800908a21bf437482bb1b06048458a8d971bea068405595350fa21fa42a285a7166e061c0eb83e91bd102ae0238037011a452c15d852d001302ac00480d18bf652bc72240098c2a191400480ab1aaa5262004c0ab1a460344b1e8d8d1aaa355c6ad815d1b6212f4acb851b093a1bc437e817b29ba353c69d8c5708d6368c00487f503d606647268601249215dc2cf4009a3921f4c00480a49a77356c69180d12b2e146c24e80ab1c72593c69d4d5b9a460344b1e80ab1aaa35c421a8d731c6635e26aacd2301a258f424e95ad1af2348c068849d1ace56b40558d5501d6353a6aac0ab02ba348c068849d2c7a56b408195970a3600f46aa87bf0faa04ac089832d26c2529c6c780490329355669180d1093a58f46d88d672b5a12f4acb851b015600f46a78c572b22368c6b5804728fe34ee722952d1b1d315e0759535261e55e25bcc109033a444a3d7c1a32ad5154630c94d125a247ba111c0f516f10346a578d670c2a18640688075020608e411140d1815636740b286171a46126c23184bd0dfa1ba42a885411ace185430c8d611aae1ebc11c823f1a9e37dc06894b321ce3554a5c8d931126356a068c0ab1ace185c691849b08c6367437487af1a9e18548698c570c3208e411f8079047a35846ab8165097a1bf42a88541007a) (ReplayFast.packedGroup 6 0xdc61c88019007200f4037807106e223944d74371872200641b889ab0ee201b40358039007a01bc038853f166e1804275864f13aa26e484b43718722006401c803d00de01c41b888e58a7e2cdc30084eb0c9e425c3b889b5136d0dc6384860d00321c9447285790b120dc446d921486e3269400c874d213621a44d489bd0a1246043bd83710f6d0e461c8806b00e214024c5c26b13322654aec898a932b0c8438f48e5807200f429f477d87ea14161c284368657175c195439180321dc4672879719ca0e4457589fd0b6a27921c8c03b00de01c43278fe300723c4467280190e4a0e444fc89ed0d2214144c781c313b90e46672877d13ba070c59c83908efb108c00c439180da01bc1c890688a0b1c1c19c83370ef9006601c803b00de01c4282801913fe27444d989f30c9e1c246608ce51402348c0e1899513ce1e4c7888fe306720cdc472920893cf00e401e89e69a4701bc038864f007200f44ee89e7966e14fc30084eb13ce26d484b49dd80da00e401e807113b933960368039007a01c438d946d0a7e151428786010b3d2746282801900de01c432789d1065a27fc0368037007a01bc1c8838120aa130473549d18a0a00644e84cc18a0a006439589fe93bb14fc9f5854493a327744ca49a39346133a483c60d239d006600c890713a25aca656c3e32be9329e2878544991300e401e854498c306dc0d78f2c98833a9c0d98e84971f079c7d749db870a0dfc4c840198d8201b401c803d00e214fc4e8878713b601bc03683930fe2066400c814913a21b043c78787007200f429f8b8f0f22181462082dd122e0f84ae092b9127a0e147d39045034e3cfa620c03d007214fc36089d10f0e18143c8806f00da0e4c3f88b8f1882245a3f8c039007a070c3f88c538e021512620c06f00da0e4c0cc801902922d9c1f08b391cf60f247514bab879251925c7c9d125c1276e2cf850f0a8a1c6c3ce49d1807200f44e2c6e50de615124e1cf65262e3ca24dfc5d5288d268e25984fe929f0f1ca43450593a214144d1494d9e0614b482b492d87123602470c0d70f865722282c9d10a0a006400b81968a0b274428288e1132e01b400c91ed176605344df894d027e50d44e148e1925a267c8f68bb313b6253c4f789e50e2a2382496c26d122d14164e889c5125a267c19889e9171e27a4360806d00d601bc038879d0c9e14144ed96bd03f2253c4f281e70b9e3f22282c9ef0e2a183428285bd2cfa26bc4b184b325252e3e03580710bee13fa496c9d1138a24b403780710c9e27444e2806d00e217dc2d08581007200f45c6cf0f0a5a421a5aec26d1341266e136899a938b265c4e6806d003201bc5ae83e7082e0e4c0a4894d070a0c6c4e28791139e27241e48707168a1a2c418884d18c249a24e2c94d00da01ac4e281f903ce21125aec997139a01b4037838507d20e4c03780710c9e413a4e8c92113a21b04209827900da01ac037807123ce45cc18090d105da5cec035806f07b60c4a597c3db165d2ce64c9838113f927464e889ff13ba14724d1c9d113fe09b44d149f5810603946ca945093bb27fc38f80150642268a4e9c9d50bbe277a4dec9a50bbe26a24dcc9f50bd226e24dbc9d30bd226da4dac9b50bbe17744de49b593ba178c4da4b37807200f42c4853e965f09bc34f94ea919f03dc4674b278a7e0b8258ac49327ad25b60c583292c4d233e24a84e309f5229607b849509c654142414893a7aa219e9bb950a8fcb06d4a7e47b983860e323bad12724fe121a3b9d32b03860d4a390c07900fa590c09947198a6214e4381467d82522ae2305c60b14f5188e545861d8b6a29fa108c211150d182e2d88a7e8423084454445ad866e3c12108c60b14f216b453d8a8304225cdc0e18a5d07122a0438286e90dce1a2436e85bd0e92289c53b88e3279e229ca118a428b5b070c52e838904221c6c1f08a8b0f3a0f442d6460b838629743058a7b0e362a0c5458689275a4514b3b460b838629741c482110e0a5cdc54186891fe259da108ca89042218743058a8a8c3b2a241088725038629741c487050e3629ec54187430c1a1c9453f88dd0e9a141c38c4617ae5629ea305c1c30eb20f8452e83d115121dc41c487950b5b0e34824421195062a1c0e18a5d0d12084453d871b15160f44a87857391e60e6e44f92b28423070c546851b06621c840e18a5d07121c14372927f0f0e2a143608727171e0cea055c0ab295e363a055c211015607963039708815702ac1cd951f0ae6038c0f2821103f601ec03c94b1198235ac30e80e91bb515ce055839b2b6612f407190d9004211040f2821100aa002422886fd0dd207a462092130a7a52cc9cd8bcf0c3a188c70293b71ae50e6e10880e32426002422886e90dfa14f490d958883cb16b41088177015600dc071800908a21bf433e866b0dd2182c301853d03ca475c09994db055a007c010825b219602ca0f2c211015616b430586070c0607946c48177006e038c8768e350ae60a7c1cd4573806e1bfc30c86e90ae64b441b191888ae7002422886e90dfa14f437885730cfa19ac15682570c2e35ec4e046178012114437486fd0a7a486c86582e08c17038c9de45ad8422038c9de80ab2b66038c86c801d2a3e084401b860709e6233c1cdcd6d01d237e2108c04f294907ce01b86190c2e3592055c0ab01da0e6c2d694b3179e)))) (q (q (ReplayFast.packedGroup 6 0x243c00b803b122d005e01d8037002e01b403783c907d600f438f8393062a0e9c8d488f724121fc41b8403d93de579c01b403b932a005a01bc017132a00f44d0806b006e00ec03883c3078e08a44b24071807a27f401e89a100e200644bf8267233642f442583fd0a0901c601e801912fe0bf44fc406b802e01ac01e95f507ae27f40e1871f16ba1c0464489ce80d70064185401780e224f400b83f7135a01ac4b0881313d90fde00b8071127a00f44a389b100d6259440989f080d70064035806f062200f44c58920802f00640388017127a00f44bf897912e225bc38986a92832254c4c583e113310e2e75b9029058e3fb20fcc6690f1101c60358071002e12f427d4017802e16b44fd893d0b5a00644c0803d128e280200bc019002e07e44bd4017933e005a0fcc93d1272005c01e801905fa25fc01cc5732759006e0d481bb1e45005e49e803d003201b4035806f0622006c4bf89f9002e0e2c1bf83f120161054ae189a0802f00f400d89f9003225fc035806f062224f40368039002e00ec06c895107ee07e4275839513fa26c41c4868d20223f3c7778eaf067206ac2ae41f9807a00644a8801700d603640378311127a01b401c803b13d607e40f38ee11d3e3e847c981bd066e3c8c4658f98803724f41e887130e960064035806f06221344036801b072a255458089790712376411a89e11fca0fc411684371312213c2848f4c92ab24f41e8871300324eb447988f7113e214c4aa897b071259fc21b897707ce598a4aac93d128f5c649d6493d807a00644c9896b131e2644b01898c92430f84ae0490b87ce46c201ec03d003201b40358037007601bc03895f50c9e0c441ca82291216258c4a9895512c20e2417e9012921700f403780710c9e0064035831127de00dc01d8fd31cca0a24810403d933a01b4038803d03860f744ee85a1128e01bc038864f00320c2c49e890f1216248417c8581206d251ea1289e8925b0fa4692464b8ece1a7c1ef44818902499a01ec9470032006c0378071046a256401e42cd84ce0b3201ec03d00de01b41ca807100de192a01ec01900de00f40368395133a01c43b189dd0b4224b44ed96dd12e627344c39673139100f6037806d072a267403883db134a1d8c4ee85a100792696037806d072a01c44d2864b8c96276c83449a580de006400d8235128e01c44acc6b90e72193c31e403d807200f429f801913b65b744b989c7130e204c4ac47178e2e4b8a199c333208e0ce478049478b5a251a4cec01900da01ac037807112220064035806f062226744cfc2fd127126764ce806f00e2193c81f499d8b5a1e444a34931878e5c722d6c9390b5a26749728930933b16b48b38b010b5a27bc344973f1201266e34483f90d6a32d48a19164932f0cd47764983838642da202c319080924b6037806d072a00e401e899f130624b44cb45ad803201b4035806f00e22442199c3330b5926663508037007600f4b2284ce931700640358037007601bc350827306220aba4c4c019003626ec4ec938713ed261618b890692bb134c9ba495b87ea0bfc84e962892af1cc41e496f28d931a9c36449418a5a415238ac0411c610dc64cd89c680330dc449e80190e0e5a2493e45c38e0e49f44768525a13658a200cc371127a1c1c00c895b0a4a170c932895c8b872584292c95b00320dc449e87590ee201b401e806f0f2a14942e186a1135a27b422a8393070a415a2e1c52500320dc4137893d006e00ec15794eb05ee0f0c4f6920911ee214c3be452584de00641b8893d0e0e00dc01d86a70d16149415794eb05ee0f0c142452592b600641b8893d0e0e1a84932895b06e2170c4d54371927a25041b8852512ae1c544c28b2f13120dc44b0498987121c3400c872507ea4fc24c2c989122d1c5600c8037007626344aa898504de1a841578b2f131e0bdc38a898292af14941b880192bea0f641ee826b12ad14961b88941003200dc01d89fd1362259413794630d420abc4fc82f70a4a264c1eb89f113421c561f793f88a4b00641b88965006e09bc4a089b10d4200ec15789f90d4e0bdca3183c3292d0dc600c871513fa0dc44e782830a4a268436c8cad1325149638a8525132a264a292c71513fa0dc44e7828300da01bc19683cf072a0f941c4870b00321d3401c803d1bfa410c77c852b0a4a5b2238ac931127a01bc0368715065a0e541078371007200ec01e83891fb23bac29689208e2b18341b88019131627344c887152bea0f641e1899f04ca279428387312185262e4c595f51331262e4c4898b133300643848725070a0fd49f8898e93171c2400c872507b20e141fa93f113392626135801892832504498893d12b61154037806d072601ac4c4828306260e1401b803b007a3f6473482872019262613695bf133a2cbc4b0495b86e2006439889cd138e1c241358997132a261c1c083f527e227221c8c2f1223e0baa1b8c39106e200643b8806f00e21e543278037007a239684584c11ce90e464728039007a14fc2bc893d00320e444ef89e112b6384c20783ef13310e4601c803d072214fc2bc871b0a8a1c042818f09127a262449848e5807200f41c8853f0af21c6c2a287010a063c2400c893d11ca26244f689d32895262600c8709131227642ef92c893131c2430680190e4a1d34ba692150bbe236c38f94131311239600c898b13bd) (q (ReplayFast.packedGroup 6 0x4504165462b950a11ac31591312aed0b4611685eb08de0b42405c3211016290c5438e059512580c541480b8dea202a6fac3e92d420fa41908df50dea0fd4b598a8c948b293452785b31489380e1ff83fd140937d61f4832107e628226f8c34321e1222e0bf888b217a4abc8504b6b85fe2daa600cc01128937be4fc913e9bdb0f6c8a34de98c12376e0bb810112d537662dd8a969baf070cb664dd58d7a4a4a26dc10f26390b4605e86b7231a0b4441a866509b5374e02380169ba31bb4380853c8137025404d82f09b9f132c9c98025295522160b288849b8f1194231851b097a315a6e2c2010e06143c6a84dbb81ee011c0bd896a9b6f040c25184fa829704540a54db5820e54e2630c19d18c122d645a8a2e9b673a5c7b081a31e290a060138021050124b64968abc9b63081411c4dad8cd61d9a6d5d2432e2e01f42804da19592177c56b4cefa72a36825abca1516972a040bf8ad6967f2cfc5a58b5719de17846834da98096094c03f4da1a4ea065a5f2c6ab0d521a945f24d9f89e213bc03f4c038cde19a4023804d09cd2d2e6cf8c031695367e2f397008bdf54842f385ef154936762ef85e3154533ae5718b53880229fa5a4c0d729052cfe59f85db0baa173c6754b3f967e2d4c2e48b48967f174c2e68b3e86eb1cc41ba4d999ce240a4143902928123b2a6cbd54d2aa2065a6cacf1d03463a6a6c9c2e524461a126c6c1c306420f643174d838646087a6bdd1691ea935ce113960e9ae307d47b24d6d827e274a6b4c2fd207d359e97588309acb070c1ec8c369ac30c641e2839e99534464b5b461b8e0614f4228800886a7186c654425786aa070c03c825706a60d7a468c3f3062e1d3c284813f11a220c497f43bb8652062c1dd4d5f821e064244ec70b27b51886384889d113e18843a1820b06fa0d721c0c3810e561d123bcc6a705fe1de446186ca9ab701ec9514d5784b2097c1b04c278d1a309a6aac69b227130d661a85409aa70fbc89d90b32619354624f844708c9353612d82570451118626584609a970244ac94d4981ca53a26a3c10b035e06125eec2ff05f22f726a2c1210a813506085855312c934fe20a92b09a7b09541ae4d3b892a138c8e149038b9a240c4604d398dc20e8269bc791280234d63348786849b0fac1264d3387921aac17e868b27c620fc47a83a70dae3202126c3c919a108de12682369a63128c2804d2f8c62434a1bbc74f06ed12d625a844e9a4b03f427d4d23893613ea689c3eb280d33960f681ef00fd156e11d823d00fa00ac24144d58e6611bc35785dd095e14242ad84d4802f005c8dd4c01802e3002660c0172d5922de00b88b6997b005cac64823802e208a65dc0172cb932d600b967a88fb005c23e4cb3802e432a656c0172b89322600b901a98bb005c9c64195802e0652610c01721912f5e00b93e496f3005c9434b5d802e4a1259cc017263d2cde00b922a965f005c99f4a01802e48a24ffc01722a927f600b9226889b005c22649fb802e46ca25cc017097127e600b91588aeb005c2ba49f7802e452a4f9c01721ed27c600b90fc805b005c016407f802e01fa4f7c15b1aa527b652182f9145122d65158a37146222d4501440b88162f5a396c6fd0e5a00224f5d2b31333266446d49e98eaa5bc24f3c2f32a2d100e2018c808ed353ec3b449e5802e12848d549e1a38a06ec0d48f3093bf1dc4b68400b848e002a3b9c1750ee527760758c2093b71d2c93949d98e0247c24eac70918b9187e3b8861e93a71cac65e49a58d122692415c6f9105525163ab894493a31a4465949cf82d63662224c677089122d635788b4939b178495f498f8e12263a092c155024924f607b893c87ef0c841fb403d838600f24e4c3d328a500de24b8036938f14548df49bd81ca51424ddc1c3254126e60e1901886bb070c1ae436383860d8a1afc1c306bd26de0e3945e936b070c72149b38ea257f24d8c1c3221926be0e190f2935b1c34b6449ab83864d7a4d4c6772e450a2e384828a934b1a9465a49a18e1250a24cfc74f2d391b7638686dc933b1a3c8fd49998e1a504a4cac70d1e99264e38490ea93231c24963498f8e4a4fc24c6c3f52bf5262e01a953e9313070ca0d498788864e5a12ec017094a09748e34981838a198a092c107024925fe14d95a692f725ec7de8fcb03823aaa4bdc97b210a06a4769497b835a06ac76649799f6e10ac824489383fa224a4bbc3e307ca0ec41b0c1c306c1161e8e5858692e7133c24d897181ee13fa4b7c08d2b0525ae00b9572814f15643fb400b850e029c00582128e3305d438c877292cb066c0a0496381ce2de222fc0e708bd25865838959953616ec56f495587a20f4c5124953887e123422d495182e649724a4c1ab03d524f627180da92731d5c190944e92431ca4354846f1163189c45884d4922f035c361841124a508ce00b86c30e7a11fc3218ccf1a2608cc25c9229028e15da487c5e90bde2cfa465c0eb2af120ae0ba85310ee5204e34487290afe32ea3f8c6a910551e2604a90b48e3f04046f145ad8a2606422b9c265078e599a2aec31707021c5a282c0250052065a1fbc1c307ae0d721b8c30b1f7a10a47d7430b886a2522038c0f7273d01be0e9924880db070c192836280d7056c0a0403d87b242da01dc0170092478a01bc565271600a424240198cd219e415940178032) (ReplayFast.packedGroup 6 0x28344ea8a1ca1c319bc96050d78cd25c1286ac70d2d85434620a81de9db34ea43ce4ed79db23b5a865ce6b1efe371c78050c98eaa05bc9e942a7892e121a14ac295054d431e0ba923aa18705bc2cf9479186942de98589290b3d42ce18086c12e294286300879c9d9714142314ea99d523f24aad8f6a8e93023ca9947479fe63b2a368c7470da21d22843d56903bd415e82b8429086a3eea82bd02708563e82827c6890e1250c490a4eef85fe3bba5c1c2ff070a2e0a821c66f2d3140861f8900a889f00b42ba844e9fb705bcab449979d963e8a199c333132e3f6a5cbc68b0d1e2e5a80dc68b27be40663898c80a00b2a146388c6309aa31da800c2552c6a0c327e7c29906193b8e25291049daf3f3c76b81591dc53fce2168435209d3f4e671962c9f1b191c7c64f959c6a3f4a7a4c15702c63d22001c4c100053b9e25085452a92268a007cf951f5a3e8c7738337001d3c8e7ce8fa1037e3c8a7c6c2f3232e167a7adc3b50e053c7e78f819b03423d6a78fcf1f034e3e32716c4a1134527764ee944c96ab530c5754b4d969a2d5270fc6e90e592d6e2848e2c969b2d6c2da8b4c9387387c4e14c538dda314a08fc11f13ed3fc621a8db29d0706ac74145bf85fa16fa706c3010d82490a4e1c9c31c1a3a540dd8f129e770b5c1864f159e2a068479d4fed833606940d38f869e9b3d1c0d08f169d0f55d439d83011d0d3b660ae8ed89d0f44642bb49dd9d0e3d340d58f3a8f6704248894007834e2772001c00700061eca71ac247049638d47ed4fe585fe0bf44fa47b3806a1ecc3df84c12a96003492d40038f7e000a7e9cfd31c6b0d9471a4fd384923f4a7ecc04b049e01fa7c2c27908260bd200dc01b1d0f3d3474349e193c23b347de81a31ea93c6e78d81a51f093f3e0af815d02aa3c92774ceab1cba020c7744fa7809601fa70fce0d1c3e06a40d28e829c3306cc70c4e5984aa096c1ad44b9897242fa6e4cdc91d3e039472c421984320d822e2c5a70b893e4e2ba8545023e202a7b0cf6d1d5606bc7984f4d8346069c75a4ed18bf640ea765d013085640a2748cecb1d22069c7684ed982c6055c76c4f39882e077a6d9cc611b65394e12a825b06c1006e00d81a31e71372607580e71ca526ce77b8f3d1cce37240418eb88d9f1cdc4d946cd8d9e19443664f3f8d161c1c1424f0fa0663bdc7ba8f3d2aae40f24b1ceb91f4a3bdc4b18f749e130bfc17e8b6e9dd339747748dc91e613c1635393250e625c6a4d1c9a30a013be6904870f23c93bbe17e8b749aaf070c6ab90e50c993b4e7818f4b1cda3b4c761443385ee10cc43b4eed9e963e040d78ec2886710cc2178fae9ca3132ca084715821606cca6042e393d219cc3c740ed85c61062007ce5b01da003a143c0e901da3942007cf951e5e396c1238287001e1c524f7c04113dd3bae17f8a349dc33d7c0d18ed49da7020c6e44ecb8356068c7ad4eb79e223a147af46198c321bfc10fc21f06c13abe0db808703093a5e07e85009d1f05bc0a64e8d8ba617245714e858b3e16842a4851b1cf7235c99081129ce3125c2b2816f0b3d39a60e986629c7b14dca724e3783860d243814e359c6a38dc1218ff29c6f404c71ac24504963fb2719d3c712a538c6965802c99ab04a466a4e2d8c1e27aa3d6ca290f5a29da713d32f14ba0f1c5124e1f9e323d940d18e989c1b38340da819f03623a12706c9c3033a066c7464c61988231840cd81a11d1d382e50a82d9143531067058c611881382e74a8f13037a3da2703ca0703ce29a26e4d66b0145346e29684c1151d1b8e9d486e298cb09ac582499d84da2a82371c6e3157e185c1368b008dc7267430b8a3923ea46a43718791002a2c02371c6170ea20c54a92834715e23c243068acf16022b7439b85090e121b8a588c38518c9267630b8a3915d22c04135872b160a0e148fa8fd118ca20f417c8a1b113e2954b5e8b11159d256e2e68ac69147228c30b820b16021eb49d48a3a8f5b09941e391f50f5a2672451c3450dda1dac30b88a30f220052451c95b0d3a228a4adc34527ed228e4ad872b0416228c54c838513262a5a4adc72b04162ba41c2899315c9228e395820b11460e144c985b315b9228e2d98ad88f6f0054584461786422a1c19087b714ee2a241c288a315021cac30b8a8b1bea1bd49d48a2712b60bfc34688e311b6239c453909b10a65824a11913d2d7629e452196df1519256e1908d1b15111ede1908a89070a185c5458df50dda1a749d490af144e0f0c17f84370f6e213a451c3211512185c54586f50dda2a1c4518a8d2b761e4453b86db224e289c53c86a91aaa1edc46348a386422a1c5448df5290a23fc3dbc89f1a3518ae1c2895a8c2f0c8430b832115060c8454487070c562a34398874b1bea1c0418a86ed0c1a1edc45188db24ee2a1a3dbc73121361edc46085a314fd20de2dd8a7e90171174016462b864218ac30e8a808c570c846fa862b14f22a245438707070a50145138a7f10163814521480b8dfe1bec9e78e068c57202c3b88759064218ac544973b150e29ec7028a43082e0c8438086f50dda20dc53e91770b12372241bc321141237d418a813f13a620dc4738d1baa1a2a0a315c80b06421bd43158a43082e346a703c5bb14ed18ae1908a8706420c8c93f8a85045a1cd415b823d0d6e37d434582fd200a18ac80084d32846))) (q (ReplayFast.packedGroup 6 0x43e4b9791270dca556493f8eef253e0b843b38ea90d3e3c7c5078a1d1432394ea1b8a029aaf12843d686bf001e49fc89389c521ce346eaa184e6986b0eb47774a4187320bf4787496389423b4a3d6c4a12aaa005c007857909f603dc93f80ed0b2a49fc4ea81931f9227722cad17f032510cea8081f0866746bc3c540178866003c5d9801721963fcc9b883331ddd10ce007801721964dc45d98ff324fe43e4a808597094213ec89395590dca1bd420a864b06c2082c170833b0db65afc17e87ad1cca13048164333802e003c93f90f92a02432c885817900fe39d4788849d1a36422a00bc017066610cc0078d3f0b2a449c4e285050942118a2cac00f094213ec94793391ddd10ce0078333002e34fc0e4878b0dca1bcc4e28c351d950cce007801724fe0ccc252912d1dc64ed4114835b001e34fc7139023240e2e0c8244333802e003c69f8bb30866449c37a955505b20ccc14cc29902f60d7a199d525071a16542788eef062209545208333240d16568aa8aea8867005c00795250a3655542e085f70b2613ec947933901ee10cc4b1429986be492c1b14017801e0a6489386e524fe27148738017241a1bcc61a9542802f003c14c927f224e271487386f30dca30d4aaa801702de46f40a64017a24e1bd437986e5186a556420a91ab1aae146c0cc81d9008e033c3968595002e394c1968f0f06063e447e68f8f1e210a6600791c31fb63a3caaa927f054e2ecc0cc8c53138a1e2c3c384151b9219a433c91bb03861d9c1f18299055e0d2c88e8ed709ee17dc7cb51bb801e3a3c8dd42999ca60a628e1c00f2aaa46cc7478e1f138a1e1c33491ab038643243b381d90b82164c8dfc0f709f546ae325871b07c13a3eaaa8e8f1fb6127427d80f721a23b2a7cbc2870c8a3e5c0f587f31daa39d484890970f8a46aa747c49d2aaa003c5d98463004a00a4a5e8e8ea37b00a423151bb938a1e2c3c384150cd244941f0464b8c960f828d9c4152e5246be3c686f525f546ae269956e9f1f0b64a3942858d160a126e4c1d524790a1e1438dc89e2b05740b18f0281db03b44ea49a99e42069c7c749738cee19e433484cf135225cc22e8063013e3172333cf150ccd2fe65fc8fb6932f0d2412c938e8a3310ac815444b8cf219a415789972a9d1026225851885a310241684f979f5e3e5c7985197943a283c1368a08a31b4ae451383d31515461650985b9141d371e73a8fcd1e22371c7c85141815a047c8785105840608d2878c6a1052e1a12861c15502be3d2a7c6cfa5085640526c8d0b7279e3e32161c2c31b210a1e0778286a1431a84158429987c60f8414c937106c13e6e73a8f111f9a315c7c84f9382ae058c7a54f6b8cd24b52799c37306da41421b4cf551e660da47a54f6185ba446a777c43310ee3e9421890149dd33f347c8819b1ebd3b9e29c85349da7356c2cf49e7833a3b324d9cef70a5a40ba076cf6101da3a740d18f208e5b1284280452f8d824a4a10fd185030903b60ce819b1d25034e4d98ed3086a3ba204bd6a307c5003e7cd80d3001e064c30085970c02003c87886bf0eaa387c85089e70966572c34e96e2801f087c06990f10d7e003c3aa90a10f221c6c17993bf0942279c2cf84b32b961a74032816f1c3e1a1494184cf08ba4bcc29783df012e4d5cb3c830101da59ba04bce1f218a025c13b8c5d1f2514be1d7827f04fa3e4a069c0d3043f14bc85040d39f361804250800f21e21cb406986bf0eaa387c85089e70b3e4efc25995cb0d3a01940bd84cf0d0a508422e83b307be065c62e8027043d034e069800f0e592dde7778b771dd6441490a8709249a1d7a396d51f1b1603f48c640d381a63daa297c7910b2d034e3008d2b0f3a1c6c8a090f10d7e003c3aa89e72b9612cc34e872d21863b9c34281d903b614bc1d582e50f02076402380d3023e1c0caca8684a31b110486c80211d1d0d9e50c8a11141e28341b38a1ca313074ca91409f896e027a747ce8f03b1461e35286a9155545c650e8a092c76280a6d8d0d31b620d827cdc6011a553cde50f8a1d193a2822791d01f1f36069c79b401b80363c8a8aec27f01b93126624835ea1fb255451e83cf14e538c617f8a02901727e4405844e9b0751a41dd8e309893360c1ad45c19892170456b4fc985fa0e627b5c6010b2d205e3aa939521fa205a08fc6ff0dfa047a797cf2f1f9206cc7b5515982ea4e12865c07d2195442e03480650b3943e6252864d219701e42ce400f8c02003a7f9c92926161672007c00f0b2d3c5678a81a703363dca7cac2a1240138d67ca8e3520253b461e88a8a9baf058c4c549978cd219e43398dd7055d003e300800e8a6b1c641a390c6801f34ac3aa90f10d7e0bcc0078e1f21f10a565d58a08801f34ac87891410d7e146c3aa8e1f13ce12cc35084a1099e1a142cf853508ba09d4138807900ca05ec0b7864f005a442c35f87551db20a541488ed10f02003c7f989969da31d549ca800f21962d5421a8ed0a2ab29a4b7d8a80948329ac5208a5d2bce29ca8a5c6bf27b13fc65b38ff1188143e63ce871b0d3e42bc048829721f202ca8a2c4b32bed4506302908ca00b2eac80283d114b944e604785aca23343d4a1f83e0a21b4e541d6970aa21757543ce51058e521c9c56650fd882a064287bc08f21e7043c0cb50f18c024dba875c5bb1415275650c8a171422) (q (ReplayFast.packedGroup 6 0x34ac2fb84eb01f607546e9956704765494325834d1f9a39d44728f911f2606221b3cfbf0982396a11dc23b172e0f8c8c68b77204508ee141823b071a0d346a6423b9f9a3d2473a94a31f2103ee85a90f303b10376007801701ba165c0ba972d01ba003c07d823b002e05d4219423b97663fca06ec01701ba003ca3780fb2aaa08ec93f82a526ce0d9a11dc23b21ee1a0a06ed555002e14dc007927f01f60a940ba85792aba1d243d68f6b0f0e1e3406e94d7096e43d494f920f27f6095465940dd8a6e1eb47b587870dea164c0ba81031fb22ecc18683110d42019c12a80dd0b2a043c0ec47499a56005a341cbb316c903ee00b817501f656c2298d4a12735113e3b5876d0dca34d207dc0fb002e003c93f86450a62113c9b3960506cf15e41b3453181f6113c6e58016889f03ec00b800f17665354a37955503b2434487b40fb802e03ec007927f0af2113c3228d2b2aaa13d4b02927f0a6248d41b34531a4fe12da227c44f002e03ecb02800f24fe15e432282af06cd12de75489d4889f003c00b817501f615e40f8927f271258146ab40fb801e03ec334878d033249fc22781d50c8a346a227c00f01f619a43c6841524fe113c322869d0d420f8c8c69078889f005ca379555055e076207dc017096e19cc00785390a621d542278683082a1e140e480fb0e0637c47774683802e14dc007946f1766555406e81de889f12dc33980170a6214e43aa86830f0a113c3818343218d1a0e00b8537001e51bc5d980dd03c112de0078bb3002e14dc93f87870dea12dc1c6933926e24adc096835100fa019c27d8595899e1a0c10489f8896f003c3c6844f882a03ec00795551ddd03ee00b800f176649fc15380fa81bb03dc15780dd096e133a157c4a1237d03ee29c87670a6e05d41f083e3025a0d5c157904304ea09c4227806900ce018c488891880db0404301914e802f003c07d806d02de165400b84a109d6167a036cbb32575005e00b8749001e03ecaaa889312ce05bc0a68021231251ac14d806d022e0a4c1df82830b2a451c013911524fe15e49a488769127479c95d8fdb2e0521de8028fdf1ff2412478388931f051d2607d92bb01f605bc00795b1002e165426589c50f16387c86481c30942167c275946d2aaa49fc2bc8415071a46ac80288768b2b03ec0b78017001e1284ad88d25224e56dca8d89c4854b1294896411b8356069c74940fb802e003c08d91270e92046c00791270de21afc250801701fa03ec93f8755023f4f44152411b801e005c08d811f01f649fc9b386450b291d2626584eb138a165a08fc017001e49fc07e84a1023e0a9c270877509c6439c85a89c5016613ac2cb411f801e005c07e80fb24fe1d54250811f224e1afc37893d126ae0a9685a80b2823f003c07d857924fe275208dc01701f205e40f880fb802e003c93f8579176634a4aaa86450476047c08d80fb061a0c4485b8ff3053e036c72c84eb200a41e208fc17b001e005caaa823b1a522ecc1c683930386432c9df84eb099653542a2874903b1046e00795551dde005c694811f0236003caaa823b24fe19145d982a528da165c6b4833a854b0f8c1f082a506c108ee5d984150476434208fd5551a52003c5d980170eaa076402394d5011a047c35f84b321e2547a488c91112665d044a14d9195422ac42dc8aa49a53005cab380172aaa03f44aed37d03b108eeaac94d481b71a7ca00401781b6005c95d40378ce64e847b5401781b605bc007814d004249fc01b8bb30332005c32284bd047613ac27a80dd12b908ee06d816f1a51036e06d95550476003c93f80170c8a15e46c885971fe6479c16e84eb24fe0d9a6c8c0db0476005c00787551c3e379472984eb1b21379600b800f24fe1914aaa823b0af2382c27583678b2a275206dc579001e005c93f86450476555470584eb054e13d427585f724fe38ecb97836701be488c06d917f23ce0b946f280250d3a3a44777436786ce27745b3843501d938ee4ea8e8f246a1652705d5550476003c93f86451c163f347af81a71921355e93f81f113aa03cc76a8f5f037a324211dd555001e2ecc0cc927f002e191425e823b216e4c2ca6b85f71dae13ac1538e3b12ba088c7e68e7503123e424aeced5192239d44ae9090847708ec6ab9555001e49fc00b86450bee2ecc93f84eb09ea229406e96d3004a12dc04a84151d1e5cbc7778e910d3a414a748c3e30d42414a747c51b1e1e0bfc7e68f5f1cea52fc7c8423b801e2ecc93f8645277e4dc411d8f5f20d20db48034d57801e49fc32281991a3740fc76a8fe51ce91656748965a81db3cc47e581bd1d55005e00b92bb001e49fc00b859501da449cab086e52aaa15e468d90cb1fe658b48bf819326fe3a3a68dd5590d7e449c37a86f11aae49fc25089c521ce346a6abc22305ba4d1c20c95272625346e35f8d1a81db355c007927f0b2a3fcc8bf80171ca655542bc819301d9394e7b091e72235355e2ca84f70f5b164c9474595802e4aec4b19555002e003c93f87550af21eb489395590d7e1bc42788d571482165487c972f2ab249fc777929f05c23aa45078a1d14321a7c7294595a4fe19142ca4a419b2643122cac4df09c613c42bc8a410b2a493a520c6bf2ab2290420c8e8f252645c4754cf1f1e5d3a3e7748f369483146c8bf8a409aaf1eb400789632aaa005c93f85791aae) (ReplayFast.packedGroup 6 0x1ba46d6409f813e027425080a5279a1cb427b806301ee07642b3810d0aca27f4a7285390a6a033e33a867f09cd029604f80cf0a6e3dac052879d11de146c25e81750a92362c219834509c6374c26880d7228a08fc4ea8c0d205e54548194433819e027404f80a50a6e362c2ab85390a1e07642b3835728f90b8e336867f099d029625087532abe14e429b946d0aae34a429a409f85c6033c04f858b2799027e171809f019e146c04e84bd2426066403a80e325e63e4473a8f11010a029408487bf0f761f543f49381030a057c2d3906485c7027404f80cf1c3e0b8c3aa873b2536449c477841509ee3dac8d5897327410b8e04e809f019e162c28782e309ee140407b81dd03b2159c2e08e1f0ea61c6c2a2870312b60ea465542e38a3606642bc84bd05c610cc2688b7701ae0dc417e83e70f122942219c2e30bae4862171cfa51cce3bdc62b8f74813f033c04e809e823b28ec1358a26813f162c287809f023a10cc28080f703b215942c9879b0a8a550c8a5411d89da484c08bc11709c61e6c39d951103ae547208bc1d90aca4d5c3cd409f9c3e162c28783c308960d1427f8ce309ee077403183e70c9e164c3cd879d0a8a27a43aa873b2d6607643c18765098a0c5408b85650d0a027c31d82611db2185c5f282252a760e7a069c2590411033e04e80cf1b161284b9281da819f0b8ca2b811d019e075c069411d813a362c08e42e3adaa0b8a225c4a10763040427f42e38762112c17143b18f3a0b8c0eb8345019e1e6c39d84e31a8e15dc28a90da85c7027408ecd5703b1027604e81d1038e0b8c0ea83711821034eac4872d0d3a138c8948766813b027408e858d01a6043c4d490f481a702749dd8b65013a04742c58e9705c6047428784b30a3e191407e949b096e2714270951d03a61d1c7e6409d823a0b8c04e87530e3651b43b386690cd619bc06984e7023a02741718287a8da13da069c50f0ac62c5429a8544813b04745b280d3013a17042769212813b14e428783b1021e077c1d681970976170429c87d9013a3dac2b184e681a704741718b650b161634287819901a607144e586451d6d034e08e82e316ca13440cc80d303a60dc464340d389a2146c0cc8ed701a60a1a5b2c11d0b160b8c5b2873b253649fc1d681d32a3a141424143b18092159c1d8809d0b812d965b28101023a162c27f4b6585c60aa62eb9238823b0b8c66c8b9726fa110415482972b121d4c5b2921b0ece051c08e86e528ae4e942708576972f33645cb81790b4201a403e8cbc972f2e5c6abc145163d2e5ea2b82e32b1206640ef83ad172d351e25085010d3a268a5cbc4d119b2321c250850109665b6c5a38f7107bd2dde5cb8b769a57074c5b6c3711f1a40aa2adc6330ab50b8e17181d508971e6c39d9511068b03dc8a742e3868a07240bc85930896573487a850f068e1e6c39d82e288970d142c981c9038a112c28785451d0e1e6a225d6d5068b0d140ba90f522b2070c1a3850f16da112c30a86452b0d2db65b682e30f3534a639d879a96db159c0ef45938ec61e721a2cb6d1c3e112c1a295750f35112e3cd879d0eaa1cec3c187630eca44321a2c4f709424f245b681df0ace0d1437386ed006e1e3c2c9434583be159c08a8ce316da143c97984a12792387c660879b0eaa5acc180878f13d244dc677844b068a37d47f08d991ff933063ab92da96db12845b6945687631d5c1d84b6d8b4233643cd879d1ab61cec3b1876526ae11e42328b6d13450ec61d88cc10e0530365b88c0d0b9a3c222ebcd290bae2acc2e68aa48baf172c2eb8ae29a532bbc55385e315ad2d1e17e8b469a37021c6a34c87a02a3e940b18287850e399c75c903d1f4a17ec8974c49a6ea3b52608d01520560dac79e4b97a8ea10d49ba8e6c96ef3aac9ba8e5c96db2f2490d8753272a2d96047844107b6065a5a3ca4f289229324eacfcb20ce40f4844908f01de375a4d4c08f17920f5c0cb46fb9bf237ec29a86ef01221be225bce1f096e1b9c10340d3850e0bfc069435786ae14d44dc866d0d025a1237cc6f10dde43c486c45958df61bfc29a42079c3e526c2ca85450df243c204fc6fb013e081a205d08520ce10a481e409d821e14dc2ab81970a6a027433684ce87fb102c4d483fd190d26a62058c1092b7550c58a90be922343744a548e594ee59cc52f4893a0ae4044826842d1f5517a64498d9d154a17a4563489395aa2b8c2ee8ab290ef288450e974d142d1eb689e91430d911e4e27595668f13295c2078a5a8f0b0bf417f8b6c860f0c24183807e864f287450396731411027e22e93a1064e0ca41d7809f00591d263a48aef1d1a2b523a4cda11d1a256a341c26b14fd0d6e1ad88a306bd005e12a80168b2b387c26684cb21b2151437c80908b271d8c3c944b7a1e22f22219c1012a2d0896344868f1469005e6248224801f005c0ba800f2b61047e08f8f6d1e6206cc7e5423b81ee493a08fc9a9033606847ae40fb8c8a08ea06ec2552c59003e007927f0c8a03ecaaa80dd002e14dc00791270de21afca37927f0eaa128469584eb09e2047c11d87891abd08ee75488e5141503eeaaa80dd002e003c89386f10d7e5564a37927f0eaa2ecc20a823b054a0c349a4892901f6137c7ca8b468477003c93f8645001e0374aac841517660664aaa80170a6e449c37286bf28de05d493f85790942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c272830d067f54743778f94854302341528199097a076494a8432819f0b7420f84e52a4e398a01bc08d09424f2ca4485610ace05bc2b280370ea60a843818119019e2762148c30d1e7642fa067c5610ea6159c38184b30aca033c34e8ccf061a0a441ee83db2a32362c67781dc85431c6c2d040cf8896027e18683db096e106a01bc08d02de012461084a1279612f4a4480372aea1e646c580cf0742168428d809f27823e6a067cd8b011a1284a4480372aea1e640b780490aca30849e584b309a212f40818199199e0c341508291053e033ca8c833e819f06546de8e2f1c2900de2b2808d09424f2ca4484b308960c3425b8421011a1284a4493cb09661594225830d096e259c2b381d709ce033c20d83a9006e562225bc75523c21e0c7ca444b85ba42fa1d0c56729ca14e4727853486e306dc75241bba42e0af41608eac835f06bc0dd81b1036a3a4a0ddce9d03763c820d7cecd1eaa06bc7c44357887e1234239430b8616146480a434590c611ca161c7d9188236540d38e82855306640fa41f38fe61fd43ee91c92a82050208dc10b0f71032e18a86171bea0e82046c08d01965c22076c11b01d903ee2c984de813f39c42c5851b0786152407d949b27923a5c26884bd013e026c0f9851f27a248ba0f9cb4d212e42447c895150b4e1f545a8411b8236593207dc50f28da1c6c07d8b150ac60dc42a2409b822a4c72046c09b1ce2023406584a102de168407d85c0811b032c04d8e7102de12842d0808d29364f242ed811789a212f428d85490895023625e80cb013639c40b784a10b4203ec2b38561011a07cc9e085db022d07cea3e853906ad045e28d93e71f3503eea36871b09ee0b0c396409b811a032c07d85c1022e12840ba85a10a6e023406581f503e6576c779819328c24a7c90784db021e00b41eb8f6b012a026c2ed897b0b7e40fa0f9c08d019607d415481f285c753c476a42a9a3c215e408f84df10ed07ce08b84a102ea168429b808d019607d49e48ce305c64d3c773873b0551045e08b80cb011a07d407d85c10bb618642c684a1096e064c0f983b309420d1407b84e5249e4584b308d2113e625da30cc1170bb60234065929f096d176e32292f319c6094c8b144b783ea143c2c684a1096e526c2a286e727a23f347708eb6896f07d425e851b1f35045e04680cb2b1203ee250875301f6045c0ba85a128da3b9c38d84f70e5a158c161c76701ee4eaa08bc4a103ea045c2c6946d0e5a01d407b864f03e7278475b4117894207d466c85010d3a045c779819308ca46545e48e2c81f71d4c25081f503e605d42d0946d1dce14dc74b873d253e03ea0f9c4a103ea07cc287858d28da1c6c396854500ea03dc231864f1de64cc475b41f383ea4a7c08bc11f022d032e25b86f10ce61e6c3c784b70c321e7490d879b011a07d494f85db121e1bc437e92371c3e16342c58659025a27dc0f995171d2e032c4fe41f3801211442ab81f3058635fc9ab46598de20f7ca3e813108265474161802100e118663cd86192aea515a30cc4b70f3a486c3cd808d03ea176c94f86590942168403c817502f61862487c6150c8a1764722465987be104c25085a102de2d1c33345db8c2a19147188df68bb3176455385e515ad17662e785d91549164e2c98aef0bce2b5a2c9c5cf0bb62b8a2c1ca1d144209ac50444b7811a12dc48789490c8a143c3cd85930b0611fc32c458399c64bca25bc9510b1a143c487808d03ea1e6c2c987550e7612dc2c18ea892a3243c0468949a8ae12842d0816f02f633640fa879b0b261e743aa873b2aea1afc3b2910d14823fc2487c08d121e143c2bc879b0b261d5439d89e90a6a314c2288a1d142e1cac4d0490f811a045a458c0e71291100e3538402905b30cc751482b849e45423ecc17d18c11f563488ef88f8705946a047798d1a1de2088c11112a11ee60ab89648f13178c487461f8e76187a298c0f90a61118624d84608e8f1bcc41546fb8d564f8a37cc19917f51abe1da89fe859f1c24167467f8e4e26c233ac6af116119b61f88bf08b2b1cf465d451f9b7a36940d08e4a89bf284c51085cd142912de6608192840f081c813429787da56d2103ceb31f39045e507809d942616c450a408d811a20b40468117013a03cc9de409f9f8654547e0409d811a045c04e809f068a143c07b872d1b76271c27284df0b1605ec0cc838d038615141038eb703a2371a04fce1f0a1e027a08bc08d013a143c9d1811729361ee42a24117811a02742878e1f013e045c2e0808d013a143c70f809f033212f4219858b052d10ce268833f989239d214bd33909fd045e287946d0e361d9c27b85450cd219bc58a84e6813f164c3cd89e9067e0e3204ed61b011b027c9dd8433052e027c08b809d01190dc63a980a50a69023629c858b0a1e03f474b84c72792133425b808d09ca138c37c86fb0aee075c1b844b78a7207642b3856528fa165406784e70ce649e214bc09f27760a5a225d0912a2a422a14bc1170866027c2c58e97013a4f24287949b0a8a1b9c2668e1f0896547c14b9518889712f40ec85650f8643ec3228f911f9a42448458f111e2a4eda219d58919b2484c21941178f3a027c9dd809d09424f2474b811708671284b92809f01fa112c04e843303b1112e0ba932b07ba31fa219c4a1279213940238e97098e1d4c8a0951e814b) (ReplayFast.packedGroup 6 0x2b9c30791a5148e293c5348417097511ee5758ae92c7628cc1c283e906361afc49787550e725b5c52782670d560bf4ae18d132c1e29a41e182272c26190caf8898908f62ce413a8cac8cab0c6c5768aeb193a1c1c1f4854d8caa2d142a6883113a51126564840308922ba43bb841515d619f4709863913951dde5748aa715ae1774257850915da1ddc5738aeb097e1c1c457915b0f4e16bc640817d13612d365758ad70e0e0832224caa715922ba4354844915ce1ccc5a68aeb097e44c445988c711c6464cb208b50969b2ba4576868b08922b9c5408aa715925bdc57584bf287a543a224cae91502100c2248417149e2d34575963b2ce62d4651993a914d12d365a38aec8893100c39c8aa715d21aa4540875115922b5c28484af169a2bac3948b51063658ec1c283e9146637549d4844914d20e34113870d1edd2d465748751149e099c17e967307d629a49d48a33061a379c6744b4dadfe100a5a3c3eb1a652cee386963294a3469436b915289771a7c7b893cf04de0f7425d95c921a653e2523c70d2829232646394229087142425788431191276618d83851a25271620a89d88eef1054b7f44b78a06351419e4403851e100c5778ac90e5e271457486a7096e0f6467b8a4f0e921ddc52389011466229c34788f888072b5c25b840306422bbc564872f14a228cc59d88ed21362f64708817d2c4e293a59dcaed13922baa528c403096e2714523cf352caa0f5c0e482da896f29a45778ac90e5e1d3425b83170e922b5c3bd850911fe241c57243a5874a16ba4ffc511254923c61bf88f093fb12cc60049f787b62cea4f9d0751e9e154c83b47f18d1a1fc21d2c7510749186e378861a86eb0c6cb998374938b27140078ae893b31e74aac49d587b60f644e5ca3314d2271e36e8ae4938b2bac2bc8aef15d21d24ba68ae493635b9c79a8c7a9353104452749a387b64ca24bdc3db05a525ce9048ae492cf421c0ee46ff8e021bfa4b2c98d06fe4f0a4add04d1ea60db47fd495185820b1c7f546c3a23e0322324c6490d863eea4a4c6ef1eca06fc78946418bf21902487c19d26e922ee8b693468dff2de41e046e9a6ca166a30dc6e90dfe1bf430d4877ac8e44aa341c6831ece3ee40d88f2a872b353411483510729111624d84448fb33f140cf907e8c931b0c32443bda7720ef413f880a893f127c6d447b9927a0094abe4797a03e3b1415f8ff68e5b1cb40cf8ec88e5b3e1c0d48e9a8d871b0c7f68f1d035a3c62377c1b303723ca2373cf6d1d5606d47de46c3833e066c7a946bb9a36505ca9546839ea23c6a33dc575254a00b2335c8ff113e24048f489af0e0249da19fd1cd26990a3e19f8aea802f0a3c00b465981fa1964ad94661947615fc5174659a5064e92324cf6903623cb2320d0350bfe3e822c0c6f30a7914662c0851887970f2c54346238c922b4230cc0fd26f901de03b8e468b1b15fc4d040d381a6193a2c0c5f90bf63ee22bdc58d0b0215ec5fb458d97da15fc5f443a195160e84583458b8e4a4f843a142db85b61ba433590af0dfa1bfc37b86f10c36562216dc2db0b161634598869d1676186461b8aeb025233540e18c2f0dba334a30ccbb517222e9227ec6a709fa16ba2edca630b62299a2dfcb152b8d163661482da8a6b12ac29a458b8f36147a28ccfbb0bfe41fa213c431084e53bc3a244e789ce14622b1c07b19bd09c6138802c85b70b6c3cc874920ed0b6e2b182db0b822bb41e983d114662b5c5778a6915921d245748f350a1245ec0be8ae5120223f4453915b0b5e129c257913f154e1b0c35d8a4f134a2b9a2b1c7970a3f147c8668fca85b7100c16d86228a8b1ea42d744e78bf217ec7d842db88060b6c27345199f6617fc83842db8806146416d45358c1a1a2445d42db95a61e5c16d851f8bf217ec7e342db8f2e2c2c39783ef0ef623fc44f82db0afe2bd47e38709148d139e3cb84e68a33100c2da8a7f0f2e0f24273d0750bfe3eda201d6f915da2a0457587490e0e2bbc1f7840315d113961e48a8089bf03dc33042d585aa2c22225c44b160112de1fa8aee84330c8c10c444b98ca2a1a219c0ad1015107e54d83a98b662b7a1d3c68315bd0e861358b0a867f2bbc171c26b15010b5616a8ac485b7315456f42d584da2a32152c72507de0c648ce90a2854300242468e3883d3105494d408d87d60e9a01bc03700121144335808d0942040c0f48d8b05420a9490d830d1346573cb5e92951b72368c72285fb16ad0a9604684a129122284150c08d094252249e580370cf60a84067879b26950a863cc9708813f16c45074037811a1284a4493cb096600dc34e809f2aea033c3cd84a12695027e3a9809f022f0b5416f8684819f191c7b8930a806f0a8404684a12912033caba8799006e4f2c259810307860b8c27184e505b60a9419f85a12a3a1bbc75884c9022d0cfe3238e4f1f290b8e9f384a1291255d43cc93cb09660bdc4f082e3054a2d347e686cd2dfa482a16dc73d22c6190416d831085c711fc35d84e6854302342509489019e00dc9e584b30542138c27280d726160c3419f85a08543362c0ef40cf811a12849e594890966033c3cc8781096e0c3497083e2819f362c04684a12912040c4159163006e13442a482a1019e0a9494f8f5f1f9a0b8c7c842a19b1602342509489020620ac8b18037279612ccac482a105ba)) (q (ReplayFast.packedGroup 6 0xd560048354998b00248b04cc18012508265ec009279d329600495aa937300244dc409180120242647c0092a310b5e00482d698e700249ca434180120d0209ac0090269317e004947697bf002493c4119801204625e7c00927a12cb60048f5893df00249d246af80121aba4f0c0092189275e0049110934f0024856468580121a12381c0090e05262e2088917226a5954aeb46c38d862b024c4c43f08e51a5e34586971531252600487550f023d6a468cd110bc2340a055c6e1015520b6a348c728e5b32942f68b2c8dfb04bca6b46f9a2d227821bcc729070a04fcba483788def0fcc4e946f193121c9c31346ef80121d5c4dc923a8d9f457c1cc46c384d629ea313c6a50c4d112630784488d670cc4561467386622b02320c51d1589186e1c28b008173434c80090b2804702e482c80750045185650383d1143d0b8e32482e312923fb478c40b7ae763382011d567016e02e417580230d850dc60d68948836b0dc40da81b9035a070474a41b586e21cb47b481b51d4d0dc630a861b06e23d9230dc1a103563a6230ac72d1f75161e1f78a088abf1a9c3598aac8aaf0a8c82c4551ae4e29ea27ec331158911d641689dd085e2d9a0cfc3e7033d11162ef84fc868b15e432042e383421bba152c3c50549013e355804e8543180c9f341e5898a11120c0c5490df103460b2858681871cdc46840ab8e66157a052c3ff0d9d013e1f591228013013c6c5800881130b8c57540098112013c37b861b2b12400ca45921b1762013c00484510ce618542ab93c9191211d4a8f94b3216902260f2804f809e32f46dc804f0112330428d8049015632f4026804b001211446c78e3902ae029425e85570aa2262a045c3450f450226027806500d2022470f85a119dd013ea5280d10012114405285570112022c250804f292252bc6d18ad70b4e3912027c04f0012387c96285a12d3e05bc6bc8d8f0a5a54b472240a5811252bc6dc8009014a353c260949f15290296ad9921b0b81022ea5786f70c3602246dc89d70cf902260448cbd01161804726408b8bee32f4026804b00920024228808b0aae154415080ab001200d471f8d8f13de38e2045c6f70c36030a044c5f70c2a022405287910c8a060430080091b7238fc722804f0922149c3788bcf011615246b581ab11091bc60048e3f0922013c72286f70c361bf4378856d1c72317c2a781991109022604486012e111ed608391dc811317dc00486f10dfa185432289a717be2f3c044808b0a9215c40b48d9f1b7238fc11f804f0922149c0b287b497bf269c37886fd0ada1bdc30d94e51b122f7a4e0d6c10f29269e30a86450bee002466a8db9138238fc6bc8e45191e38e44d3843f0a9e12f442e4c8f801212440278bcf011615246b581ab2a0d269e72286fd1c7e1bdc30d86f10ada38e42a78c8f198a16ec66540c38092013465e8d7d0186269a677cd7d197a01340248d5c99d301f485d4ce394660f1c5404195820612840ca4cdf943e0f2450447b5801200d471f8d6b007e1ed24f7c52713dd27064e0800899bb2afc57884551531336657a83c91505275e2ff8e3e9383149ca5a49a78012269c4e0845513ad33566bb94ec99a730dc8574cc1803e01940994cbd80d235625e2c66306c1025e1f180970642589c8ae436986d20dac5e24cbb89224152656c5750a811b9e0bd93bf0725067e37381a9033e3a7258ec221045106c61bf83851639069665681b1034a3d8a656cf25033e3c5a655d5db047132a67ff8f331ea931fea368c7e990f2c0466e840698af315c8344c7f8e36498a63dc037001d03fe07f82ba98e7360c0c6802c98cb1c94a0f874492bb559c4ae464b8c961daa630d0691e22315e19b8fe2978b0dcc7fa4b37899655ea362c6c503920634a3483b90dea2cba362c56f009a2cda270c4e10d892e2e5c58b75059a2f120ddc1bb20563fbc1638eb898ab134c9a64b37a7ea2cda629cc3d25552f6e07e8d4a966f15c461e8701166d0ff61fa83fd07e200545ed4c498eae5b8a620cd0707de31ca597c56f009a2cba61ec6e50dd615c261bc69f0d3a58825f4c37f17d130ae07b8c2a986718cc9c44c2fa5ce44741754137a2ee04da615c4e31801304692b911d224120aeadc882b04112fc61fa873123a250ba5f5d21b17e1050e5ea826d17d504de09c81372656050a606d46912f9300624a84fe97f732a429f4bf184e61a7c86b90e10d092fa61c28c2a97cb1b94b944bdd82e248ea5ecc59705b52ed634e89fc9763356cad04ba5a356549247cc6a911f12e5e325844e97231054a1d86f52d9d0e06386838089fb142427e4b7797ba2e4a5b4c2f9176129461c283f114a12d961c28b64948f291c1c28c3c96cb0fc421b4b5184c60dda59cc2a723721222523c389295124862ee8920939758ec4ec8b68938b0f7c8a349b184ca099c5b94989a4aa59fa470d45b2845150ea3793d30de6150a3bbc2fd0e831a343d6447b87d211ea32ac7070e81153635286290c4e089c23588e088f71c1c23d408d907e023225dc00f0c1111ee18d854d1939112618c90d48807100c564844908f62a0420a943b06022b5c37a8ae715d61d3c284860f09765b3c5748a330d4a464c4f588c714d244c4b5c8839149d12ee5648403089211ec4e28a8088f71cdc32a8ad70a122bac1c283e906361d443aa8ae92c7628cc90d869f08f6) (q (ReplayFast.packedGroup 6 0x355e3318f3c9a4f30d47d295cd1eea06cc81e4c5381263dd24bec5531685052e2fd903c81270c2c049817b0726031e12f903e812725f4185837d186a078c6fd90390bfe052c79e8c53207a18242a98a6908062d0c2b78ef708d6043c0b980931be2031c60d8aeb15ce2bb438386f115d1314e81c85ff186a078c693414ba07217fc4be830b186a078c6fd806f029640ac2a48c53038637d462f9033091e0344693c6091429034681c85ff186a078c0e886091d72039c0684c538c1229a20a5c14b0c12100a4bec32d071a0c2e185837f20290c2e18581e31dde4a7c18581e31dde0eb480a8163186a07540e98eb91e7a40f469387f30fea1f4c0928ef718a649fc5d981d31e7a0eb41b68fef12fa08f2629c7c508360adc4de90f71ccd30d661a8f3d034e40f261ac199207a06ac0d081ad1d723dd48158115248e02540f18c35031d2d060ab815d1e7a198c77b42a9855205ac0908f3d0af240f42fc85531572314c2018b409a73043c04784532caa065a693c5fb11612cce5998f44866b417c19a8f0c85f70bec37d4d1d8a6a1e4489386090de6469c0b884ef026200a463f4caf844e08b48b18d26973b0f3c4aa8a72970714a42c2481d8d6208b440e4b6382321ef225dd1e10975296e8da814e94a7125431d4a4d9bda35f24cfc4a10c021682445c1070a5a049a40ac04924391c5e08c81508daf143c38d89e8859b1cdc5748ae705fa0b32369c3cf243e205438b424da17a05fc1f68d39111502361e48267049a1b4c36b899f0119263635f961d0805234e53b963b1535194e3c88bb28ca3104c6bd93108a4705fc6b386f6896f0bfc514435386320f141f786a706fe26341a98bf110962e72206c38917050a96152857906320f1465788290e1a0e2425b8cb883fb26bca42413d881a1cc43a58713062e0f441bf8a4d14a649f4904875f0ca2194c89d8bf111fe241409e88291066234c429935d067a491485c824703fa084c29193772ba5294e206873111e623b447b88332136214c97f92ef034e42e2526c37f07a21c4ca4b84370ca24ffc4264a49878e2922525c1c91e6903861e48267233620f444f870728810266945809901c129260f39622948b2bec1368abc88931c9c2244a4394ae1cdc00a8a4294470fb40f38d708e6f295c5118a4b0e6e290c18d87cd149e1d44a06857f25ba295446e800f149a14242e48d1c9447288c3e6940b149d288e52b8a550f9a290c6ab963b0f3a288c5228a058a1e1cecae583dd18f658ac2cd49579486380c50287cd149e0e6420c81f503ce29340c98dad1ec91f36526942b1486295434583e914860c6ca068a4328560f243af88f306761f342a4820c8f9b20cc521942b281a292c3e68a490a0e294c4ab8a5a94a7290c3a8940d0c3e1ae49678a528f9b1f3452d873b22ee04ec4e98a568f9b290ca15940d12ad1dae3e689bc8c932bbc2d98ae28bdb17b43248b628a6b1c6c30087670d3e1dac2c48535001e2b745678b0114722bc4394870911d71834284874f078636e454383d911d629ba6dcc5092cf914d638d86010ece1a7c3b5946d0b1215e46eb8de51b720f6422585351bae37546f385df14fa372c5174de7946229fc3bc8a929bab5d3451a8a970ef22a0a29acb0115a228ec54d8af315be2a2413285349b7315e4300871b0ece1a7c2c48dd71bca363c6dc8add159e29bc2ef8dd49b731a9c6f78de72322177c47f974d1b71379e5178a651bce2b2a6f7ca3114ce2b646f3c20f209d37965848b05147e2bdc6e2c2ff1b89375e398873715a9375638692c89b970bfc34783ef0f59371e70997349b8b4854b0c88e29b7b19a43b2871d06c536e644f90a314d512161809575090936b60bf8a0484e309d41384da58a1e16248d3856c99cf166ca3d4cb199623b9473c81b71db532c66588e7f033a3b7a658c1ab034239da64fc4c9098a1a125a1c15b020e554c46b4b338aaa154c82d46958d2a2a32595d2dd15a1234612896608c93192446845ed8c9217b45a147898bc217ac65845ed8bda177c5a746498bce17b4673437187d22a32171c64906e20b8a396cb330e5a2ccc3c485df0bce2caa59ac1c32be52ca664f8b290bba2cd264fc5e10bca327a6d1c72b25f9368678496909b3b1d3c5808a9b15f60bf4255868d103536665438a8914a22a126cacabf1582294455e409981321a126c9c01514e1363e5808a3b1b1357a45384d838d1a1a6c51c4b6b85fa2daa6bfca292bd2297a28ecac50a3a2c226bec3db0ed126ae1ec95eb135535e69c289ba8ed357ac34f8273264e44043b48d7780ea0954ba349ab93564c5252ccafb15122abc3d58ad08eeb12543ba420d94b2292c521940d041a29326b5cafd14a22c0a6b4c0952979357650e8d5988f628424cec99d14f1355e524826d14852aae5288aaa9a9f2b4455a826d14f9352e28796b68e5b1e243964d0381be0ba46814d47847603b26a2c0f724692f6e20e8f88801300245ed4c49801231225eec00917b9150e00485429a83002491d48bb801222ea699c0091c6d19660048658802f002400b41178012045a148c009052129060048a409a5300249e948178012205a68dc0091e75344600490c69a0f00246f74d038012364a677c0091b89095e004825699c30024ac54945801225124f4c00913d11d1e00487468e33002438c477380121dca66ac0091d61) (ReplayFast.packedGroup 6 0x2b2227cca1515de0fec07d8f8688e30f6494643b38586198c658434f8dae0d1c955434987b21da4185c3d92bd61a7cb2a8f35241e1aba08cd29d26461cec08c42e996c6159c95d42e5869e1d7a163c40314290aa61a48d33194a354209ac10d026a05320c3c6e50b0105ee719812682970c4400640b5952629dc0bf8a0a802317bca908ae30bca2aca006c0111f4a003405a411b82f63a12008c00d186a00440a58a1481a31f3c9a640c78fe607aa03ec8ad023500360068fa500fa314a058cde10be901f681e800d1f4a0044ab1400da07a00346c59038801b034479e81990022154c03e8f75038e3ae400681711dee235c3ef87e323921f2c0588e67055221244d940b18332004404180e52ade1344a498562801b004403e800d1ee901f60688f3d0aa606640688f3d021601ac3ef87d30022301c42d8ef6801b301c0e4902b038e3ae40688f3d0aa615e40068ef7020e04040c3807f1f4e20547f782eb058e25d2006c07900ea00440fd800d1eea031c1be830b1f490036058814b05ca01f4265902f006a0ba475c80e71d9e031c0b1800d047e06640088403273a152424887f72072159479e42e9801a004461542e580fa12f4063837d0332399c04282e505d23e940b188cb03121efc3dd87e10fd22db40eb8f3d207a042ca5d85c903090b9603c807500220ecc75c8e6700fa12f400680750022243c2688c0080fb031c03a807d033200441728eb905d23e940b184f909a240f42fd833e876707ec7d242e5801a004469d40b185d23e92006c00d00ea01f40088500812716cc55b400da066031c1be800d01a2024c6958f74812703447d280c702c612f41be823f0126052c0688fa50332062473380b1076640ba058c045006a12349ce409381a23e940738eb903ae2db2006c4bd2066031c0cc8dfb1e7a05641748fa501263dd4085903d0bf6156470c8189014e003473380b109a20b921d9c0112935031e063901485d30044a4541879dee122c250849b092a40e481791572066058421f84d30a9e11c45e3886481a300440b595a0816b07d4008c0111e7a02d40a981872072058477b810d029a004479e80b5030e40e40b28fa502ce40540b08ef7021a39240c380111e7a02d481c8167202a03447ba903d0b4e058477b902b253651f41a681c5a59a33aa0c3c0b500223cf46fd86031f4a058c0ae90151dee043417480b50c063e940088f3d02ba3bdc08681530299034605a815300223cf406881c51f4903460c3854900223cf408a80b500ba37ec0b1815d1682034480a8ef705d3162409ac5670ac204d20c3c0111e7a36fc049c0931f4902d60c38fa518a60ecc2fb81871f4a30d481e82e9067e02d475c43b3830e3e9461a903d0b4e284a19fc0e7067e22c2174d03d0b4e061c7d28c3514260ba405ac0111e7a02d481c818703ae03dc0b7804916da25ac81f42e989a202d481c903d00223cf475c84d324e240ca0c3c0b50c0640e2060cd87018102d60088f3d016a3bdca3780111e7a02d477b89e3130215e469385491eea40f42d381690bee061c2c28491091e40fc817903329ca14cc29d856b088618b447782e9039a2b8c3778b5320550ba60088d56830f004479e89811eea40f4440866311321fa42a485a700223cf42fb8199039a061c2f983ef2055087e2518da8816b02d42bc80111e7a01246f4903e816b02d442d8f7513c600441048f3c816b15e43049015043e399c81f87d71002004479e816b01f20ba42518c891b5208fc12c8fef1faa010c19b94ff266640bc14184cb01690ba680a821f1cce004479e85290bee1f6c44488970fa21fa402c8b830a9236fc7ba81090bee40f42d385c5097a559c7578eb8843f14a42fb87db11121f4c3fa88970fae20043e080111e7a087c02c80eb01ca2e0c7d28eb90a92072c3dc903d0a9e40ca10fd03f0946004479e85f7043e3e940b58101191208246d4903d04b23dd47f785a71faa1714a7485c7066e540c26082890fa9087e61a81ea838b07148c54209822a071494e4011843e17dc0808603207a40e40ad8553041240bc293849105d21c5477b8f750d76477c008885d097a13049b18e66841340f430190390aa637ec3da844304123bdc29493911eea40fc739862d19822d0c0cc81bd127a3ae2104c7b5088604ec10491032afa1cf48bb947a841340f430190390aa6056c75c82091eea169c5bf42098f6a04040b88443009a180c6fd810f1c1e40fc6f48e7321d2127c3168cc1005a3174104835d0766065a424c4cb26c51ed681e86032072154c0ad81010bee40cc24782e91dee1aec3da95cd0e5a146c75c91df0b0a134c008968b11011ed681e8603207204ec2b7855325523dd2396c10f038e4c6a35dc1991bc50ba62a985290f69087e7d28c350c12024c10f42af888655f210fcf7502163e9481e85a7055e399c0038085043d0abe7ba903d0b4e3e9409d8dfb055e1aec27582e5169e003c39642e583b60764a6a82e505d227ba35dcfa51eea40f425085f70b4e34942688849014e1aec81984e31d712126085815701ce3ae446790330ab2386400680b0855f40f40ab85f71bf6152408d935926d61f7c3f38eb901021fac42481870be217cc26883ef297a40ac17282e913de0aba693c51b0a9240e4293902f1a4e539479e903d0c1215bcae68b371eea399c5ddc5a7010a2eea693c1991a4e)))) (q (q (ReplayFast.packedGroup 6 0x2e2c20a8fe88c3f187c357c04f0d7e1a7425984eb15d62a2417f961d128a1054568830d14ae2b7c1f885c9204d187e34786bf009e1a743aa84b30d0a1a9413082ff0ffe466a2fad0e7099d171e2d984b68b1b191483042d98f0a3bac394858c809f013c04882d92d7a2c045818a8708f62b3a16cc04f05b22c0a16ec6b10be90b66048804f150e013c16c80e116010b6652a804f85b2013c2e38bb30f3a13ac9f9896085b3171c0278b470e6d02de6b58b06809f013c16c927f17662c1c357861f05b9013e583879d009e187c2e387510e5602dc16e84170602153468f8cfd1a1a5104284831b26a1187e3448af485bb02dc395838519161f3205bc70915e9013e2e386bf0ee223bcb5e88a10c3e0b7427586bb19360cb418c83c5016e58fc027850f1a265adc607846b0e1a1bc235dc7710d7e23bcb5e88a10c3e0b742758c9b016e32dc28796b708d62c5429e870503863144b1f86f1189902de05b8cd717de1cac1c2870919150b762c8858f0b120b7405b8bef14a2336a357cc051a3219ec68b404f809e302465b8bee809f480c4ec8caf107e207c02745c78b8e17dc64946978e6a0bf441c881d2262195c464467b907221e44d245f58e6a08b48db45c78122171c34585f5150a19ec20b96d70e461534544467b8cf61e748f084028cf702442fa8d990f9917d604885c70ee21ce493f96b30f3a5cec2fa8cb71c0a08322facbd118d6580c63345c781222a2a2cac5c918e91536352854d2262231c3634091882a5564a1d86f50d7e0c04b0e85950cf61e742e38cc525220b8434b896107861c1ca8788f511e622cc44f92dd0af202448d385f5041a51f4b8345c7882a55643ce867b0b2a0e5c4aa83e522e613ac2e3467b8b2a105435f83012c3a2b843a78a7315c22b4c57e8b5b160d19461988d948beb181caac45ef8b762a622e3ca4311b225842f7950f11ee214c5b24595882a55643ce85c709e259544c5830d0b2a290c18083970bde19141f890288bdf27b42dd8da08b8f1054aac84eb0f39165620a955906022c1c2ca84ed0f3a35ac4c5942a8b2b2b843a784152caa28f41808afd153a12ac34d866d073244d4b1789168b27238446f45818d1a325cb2045638d1602322a2c4af079205fc12683ed11da23ec64088410daa1512299c56f187a143c621827a89f33ebc7c081a120cd12e639d8d3688f3198c688857087670e347d5434f9b1e2c22193c32714350d267de89e71f110b768b192f500ee36a2064c4f7093613fca4480c90cf507e60fc8766856716cc54c428793f624cc49f890d122a1b7449d409190724acc536408981120b1c5648403050e2a041f6809114d233fc418883b16ae4c32048c28701221b6c5198089058e2a04564813f063647d441e88330dee2baa143c28715de02242018ac9058e02441f9813f0ca20acc0448403012235f4519828715de1cdc17c82cd861a0032159c09105650a1e0488287152a0acea36867c850f2b5c0488089080607d42558aeb15920b1c2f0840324f63f2c47e915b28b2066c1c294448113024433e871b011228541438aef07f61d9c34f8ae515d228cc17f93f915d50a1e33e809123c20a1a044c091011207a493f88ef2d7a2a043349711059902265778aeb0e4a02440948ab928da2a5438d8aef01120fd49818a3305664be42088ae90eee290a159caeb070a0fd40448a69071a5ba44d49050834b37ac8b192f50646498207ac0d7082225b4a34882d08f212e2048c79b034a03d433e95cb15d22bac0488a81131a13da048c4032d7a290c16e8753072e59cc53488a3064a0c8c4ec8a5119c62b9c34f86b90b2a024413a82b285bb1b5c33e41a581ea100c0d283d907b629a41bf82dd15de5af420a8a43061a2efc19ec38d20410b760d283d914d20f6c51995e915d1069654081a514660f7c13280f508061d8c1e18ae9006e0b7457786a728650b761a7867c834b2a0407a8403275229a4574879b2d7a290c5aa95c281eb285456b867d0e361e6c57480f518f6069429985e10f022b2428791ff25550696575879b142a19f457480f5069229a41c4870d18f60f0c0fa871b05ba2b5c3a983b3062a1bd48ba81210cc6275c19e9241104a20a40d2824d109e2a0421b83db05fe28ca1d9caeb0f36285457480f5069229a416e8ad709f22d5c1ed83b289f319f436b8ac915d22bac27c83db162e0c345b88f7289f314243948a690e1a2a041ef83ed063259ccb348a4f28b21b04253929286930f741ec8a332c762a0207acae9142a19f407a8b57069103d63cd8ae903ea19f457582dd125e2d74b25895714a22b9c39c89b9071a03d21a4c71b15020fb454082d315ca28cc94b82ff1d150b760c98a1515d619f438d879b15d20d244ea82dc8767271c519434995ae14cc2f089490a1e2b2216eca150cfa572c54a879b15d21c6c57595db032624bc16e8a330d3e0d24357838d16aa0fcc82642dd95ae12ac0c9817d05ba16bca2c8503159227a4572832109f10b76447889f2a1a2b9207ac0f5142a2bac33e90992baa19a42b181210cc60ecc5748a3305ba0bfc333456386b62b945748a3309f31b7453442dd85ba22ea07ac4f9142a2d5c4d180f50a6645e4186889281eb28540da84f916ae2bac577859307f6224c82680f5071221dc1ec8a6889f3285427c85331ed23e1c2158f7c8a672b5c2ec85e12aea) (q (ReplayFast.packedGroup 6 0x252c025892b07be245c48e85e3031e24ea1efc04712120c4c032806303f60f2c4a58a4307f2019c49d831105fa181c81543cb8296250c99a8653126e24fc5218a5112750c4e02396531211063e49f86a700c601a403280670296250c31c89130e1a0e242c54047808e01240cc840707be270a0a5c06500c6007c00e80470092019c1e5894b1276052c484840903e20fecba288fd0f4e4eb448a841d1386063cb2a890d06260bfc00d441d8796052c20e814b241e24ec20483cb1296052c48483fb2e8a23f43d393ad122a018c03281f1008e01240338f35121a0c4c17f8db28813052c48483cb1296179c495414b879624ec3ac840914861e540a5440989ba05f42048919125624ec1e5894b00ca018c026804b003e011c03389170822247417585b5095e0c4c49785b9088a595449289270262369226ec3cb129624ec02380492c520fd447e89050f4e214c9d689150812246479a8711121a0b640ec83d303c610ea204c3cb12962744499440780ca018c0f843df8332483a1e5c93b127e4cd449b83cb14a2290a1e5c93f0e0e4cd449b95e3121a1a9402580470d8209bcb9882f505ee104c79f83c912310e0602580470d823e1400f801d008e01241c0818f058624220a5c06300ce0adc17e814a8703019403180470092019c0348d9703b10d068d3853f162a15b2140ca43142e286c9728a1c834b1e4493f419b908a3d340d3819b1ef9050e1c2837f14e1033e2bf85c90a120e0470489988007000c0278b01034a050c06781e187be1cac51c8add150e1b8c578874f063647d436b860d0e1220f45b08ace819f0694067804f0d3a000c4fe83d90c3629bc52a8a39062e1b4c5784143834a033c027869d0966000c35f84eb028658741ec8c49190e165c1c6861b1ef62b742d3905e8287000c5808385034a0f0c39581e12aea5af41f3814309d210dc427884d113e20ec44e920318d1078602780cf09da000c14096d70e720782140c597190e2c042038385061a13a480793bd06890696067804f2b961afc0018b01034a5af4b0e84e90af628e20d2c0cf009e0694ae586bf09661d5434e868500062c04643859707960c0439c8417082a0c3414084e9070a1024807838d06821b8c1aa43cb809e033cae581a50b2e000c6438b01080e0f2c83881e1061a40746d085c904090f2e067804f0d7e1a7400190af0dca070c18783ca834b1e448a340cf809e139c06783c3034a1e4422741a58006139c0678b01070a0c340d284dd0a020c0420a854d078e28e22a6cb0118de31e42bf859520221b9c81a45018006139c580838509ba140420a854d0af73f44543454d96e62e246418bc28a03013c00184e7061a069426e8b01070a140452a86e7204114065678a55011215fc1f8902489cf013c329919909cd033e0018501019e0c0420a8a86819f000c56e80cf153114061f484dd00062c044d883852cc9069626e80030d7e1d548f095752d7a1cecb0e83e716020e144ef81a513621404b3241a5809e478400189df2aea0f9c35f961d2d7a13743aa8bd518ea2e2462d8c6904c61d3c255869b0e361b5c287881b034a2a12280c3851fa20f145b98ba71702320c5e181c317be143c0d244dd8006137493f8bb316ee3684067c4ab0e9e033a26ec04f05ee000c3c884e709b913a6580814305f22e241368ba689cf105c06b8ce91c1913765bb8bbf0b663682148c2f9147108165b48bf4819f2be45218a391b0619b2001c04f00064784b5e957507ce1afcb0e80cf14860a449c39163044e081485886d713be28b216cc2fd14850a461488a4284ef1e440444077945e2b44b1d8a7c8007013c067827724fe1e4416c807700050d161a290350bf63e7a001c04f019e09dc93f879105b24ce407e810101c601d46ad8301082e0c3420a8739001e1afc3aa863d0c76495c882823509ba18dc01382050eca16fc0a68b351c6a139c0948bbf16aa3e8c807900d1cc23d2465d800289cf389c27342d98a0234c45294277819e013c35f8277082e035c32991991b5509de02780cf04ee1e4400782d91762100c28c82fb87e2290a16cca43082a0f9c16c869715f509de007804f0eb21afc3c6844f07ce10541e182fb080650ac6cc826713b209da17dc5f71762147a148cd9905220b666cc963b14a228da148c26704ef367456f41e189d212cc20b80d7176a4b0c28281dd03c2522c64440cf809e187c37295bb0e761a7427684b30eaa1d9c3c08277019e346c189948b12cd09de02786bf0d3a1d54259868505f61cac30f873b0e721b94add86af001e1aec14887670f020b641c28a4301ae09dc17594710b190b66b9b857f174615ec663868f0a990a46372869d0966061c4ff845121ce4b0c322829105b240ec2fc90368d771b94add873b08051abe02784ed05f6187c15b830d0e76003c37295bb070a0bf41f8800d0f02402c813902508064ef42fe8f9c8c3f0bec39586bf009e0c3c89395112dae1e441f386af070a58ec521861f202e0f0c47195cb113a29ea357d51107ce013cb6b86bf061e0bec521861f0786572c513826d2c2d187e17e8385086e21442fac8a70d990bee51d85f52dae1abc34791f5107e0bec52b45f58bea1ce457d45f58bea28ec1e386ae8beb013c35f84ed0d3a1d5425986852506189430f86bb16ea5af406b85f5217d1aee31282b705fa0fc4116830d1a16) (ReplayFast.packedGroup 6 0x1b64611465d986218546344335866a41c22a8c63b151e197404e40a596d60b3204ecac1158a298c386809d15721e44add9147156e1b941e18abb0c1a1b7451683db14f659cc39b96b323da012c0528ab4813b298c560809d0e6e1aac17e867e813b2b0453187530d8219b41fd8cbd252615445508ab7094e1aa42e5867f05ee1aa436083890736213c43996b509b2027405d841725cd19fea698aba8cdb2b045318a2d0dba2aea32eca8f275228b4560869d28aa58ec53d463b951e1b0c32e8ac10d3a515431d8a628cd7263c55d463b8e1a0e2439286a70c760894a0e465d95820bfc516863b8d3a09cc1ed8abb07ea4bda31bc0f71481186e20a965483030e140c046158e4a0fbc1e28319284e236cb2045bf87da29222cbcda105991636b2a91a28b171a2c38384bf08de22bc89886f10f4e231c640842f2d2d0c2e0e196550db610541854587822a00b2207c589081e2b1456085790b0e29ec2c68abd0b2e47b43c8858a8b2f2afc3e682fd2ce6298c2ca8ac30f221b6c16645958d4a0f2479f458d834a162e64e8ac28b0f16242078ac50af2573c3e68abf158236541c281a50da22b0cb8988e2881f16241fa8ac10af22afc2078aba8b0719e433880f713c10a060b784448193286c0258a1f019223b484d809d2c522882025ca1b013a28841408a07009657a4501404b8502281c04e8a210d3e286c50e804b2baa42bc50786ed142e0cbc36c948514120c9e1f396ce8097027451087250502281c1ed8a090b0e1b640258a0e85030a049d48a028503160c505858b013a288450d82ff0ef228241ec8a1d143602745108a1705020c9c9fc458b813a288437186170d4e24c22c1c09d2dea160a193c3e7247d0326064809d14421d6450b870f241249f41e1861519be280c3ab86a104e60c9c50684b3128a43ec50d8a4313362862193c327142d11261398f351306136ca314327acaa0f9c3ab83210d220274510832714324614a278a110e5e45244d78a1c864f0c8404e8a2122ca19fc50e418f838619aa04ec0e1013a287c1e9861519be112450140e181c2280c50d8a1d064e027450f80e114061a6450d82ff143a543c47a88a72d2e286439c88f710a62d949708a4281c3027450f80e1031e112619083d72d8e285c5218a1b2c06287219dccc1102d063e50e809d143e281c389818f013a287c6408a1a831f281c04e8a1f0e265a22070ca0901c2290c19d818f143a027450f8a070e26282419d919707d21cac23d8c9d168a28442bc88310a1e15c409d92fc8677027450f873b1ab9063e50e87550386063c3818a13013a287c2dc8a0f0a1e35620c7ca130d82027450f8755064a0c8c875818f16590386504809d143e038450e42cf85fa003204fc09f192103268758a12813f032450891e1141a027c50a85cb1425027e8f0873b013e143c93f91770b12198c5fd40c9943649fc50c809d143e284c2ee8a0d0d7e2874383963308f616ec501858b1411027e50780c9013b286c04e858d0d3e280c50b809f0e72287450c87092c65027e04e833b1a6e283a04ec09d141e285450e82cf0afe284436b873b0af2027c2b8866322e90b3e167873908922862167ca15059e4ea42248a1906020f9c50e8a0703621b4447188dd114e20ec2ca8a0b0d9a1a3417e86c7148619749708d611411165650a809d141e0e340d882cf140a28440078a130b92417a224c09d141e285450e82cf0b2a238c4538c27141628145088e132752284c2848a09140e1d3c2244595870a1b422c6d4010676283a167ca1d14060b3c193d63b14110b3e04f8a1d072e0b3c50381c30c2e5ae48728a4314a22862167ca1d0dba285a04fc2cf1426027c50e8a1314860bf42878a11001e15fc2e49035061a384c9d48326859f284c3a78a1d0de6140c970919714121cac18d850f142215fc1678a168b173314505433b867603260648a1e86771dc4198851b143a069450c8a51232e45fc19d40c98b72284a00ec01d019103d600e80f484e300741384195803a06522bdc01d1bb515d600e8cac8a9b007467243bd803a0ef2280c01d0dfd13b600e9720886700742194307803a0c1a274c01d1015139e00e8d0689bb00746cf444d803a369a222c01d13c908ce00e8232883b0074883425d803a0972204c01d1add101e00e882287f7007465a43df803a32ca1e5c01d18b90e0600e8c2086bf00745eb4313803a2de2152c01d14010a1600e844c831f00744fc414b803a15d2016c01d005901fe00e807e80d30e14568406797be2b5c2dc8ccc80cb15fc81a4063a7be543a026c71906bd012e38d82a4809358fca6585b9148d011e1e4870705fa0a1200fc2bf0019007603280630296250c02381f103f6007400f80490f222442024c0630296250c034804928da449460184fa8093011c02680491b1615bc493892500ce01a449f864f0afa425200ec01d008e018c03281f10096105c208891080970194031804703f6052c4a18a4300961e4449f893b12964b94499404b8296250ca929147009624aa023c01d07ce24ec49f8385031e290c5288937266a011a0c7c93f070a24ec00e83e70702011e4a5898f1265007e00e814b12860194031806700d2105420883db07b2252c521890d12265ba449f401d808e0194031801f003a0c4c0f8819728b9012e48d85b71249011e02389090626019403181fb0796))) (q (ReplayFast.packedGroup 6 0x2ac434684bd0b5215441858a610b86104c52194230736231a2e1c771232a00f427b45518aa228ac6aa88c7113e543455445a99bfe16a455845519bfe2ac43538ab3230e1ce435585c30d9e00f42a845c39bfe2ac43538ab30b5329e44ce963b1456036c2a8caa70b662a92286d6bd0191142e2e48aa489fb1c94b1488ff113e590215cc09314550a2634782ff0d921494461412f81122bb2049c68f05fe1c941fa87ac807b1e4427e8b05012628fc17f8ef1007a1e441c28b088127371c584403d96122c14ba783971c260ae430b8a3f28aa36341ec8639186e0f9c57b89930126082c144803d06ba2cd409794d704be399215cca751c260ae457b45018f620852255c52902250f760b5969a86f7395c72a81a31cb90d3e567807780ee188c2804077869e2b3c3118ad51a9e036c03b434f8c462b545678ac900ee0f741bd8acf0c462b5403b83dd0a5e353c007834f095613140c3434f95922b3c3118ad500ee0f746a7834f0a5e1c6c0078755275246d4262843d9a8214fa1bdc755197a0d3a1bbcacf0a162b2421e8ad506ee0dec0fe88a7145e1a3c47c443d959e1adc2868a2f2326229c21e450d856e0f72285cacf056e142c56a879105fa2b44006830d0db62994b398a7d26062f94526450b959e2b449728aca88cf1afc66243dd94861dc456884370a1629941ee830b08ce2a44ae58d4e88cf1a34233450b85fa1aaca698aca8a032b4421bcad515a61404479889f086d140634593ad2a1e29941e183c914fa185cb638acb2c06290a21ec43d15a112ae1a78ac888cf290c17e86fb087b238c21bd50d15950ebe0bf8a2280d301a456983af145e2b443c884132d7246c45328b3b159901a61d78a2f05fe1a3c56889c90e0e23d44539697159a170c56a87392d6603240349686875f2b441d78ad3086e2b540fe8a6507a2453221bc4132caa00e453243af95a20f6caea8069156a0ebc56a8331082623a21d7c3f5131e2b2a0fec62315961a24b2a83e707ae0c843b88ad11bae07f21bbca6507320ddc5694399ac5250e447e437b920258a21bbc377069f0d3c54843778ee217dc56385b117c22ad21a7c5b3158d0cf6af5822085732c1458486dd147d0ace42585be85570fa41bf96a48517178464a4287958a16dc54f41f783ee1c5a134c2690e361a74a6742698a3600745d08d8d0e3614d43a9826917ba05c409891bd030d09a628d801d04c714d45d086e8845713ac58a41f7a576198c8d340bb8286066a052c649153d0076011809d003a5a5405284152baa2c141cc82fd061a363451f8a7506fe0f3c15540a58ede007600e8add160a105428083d907b628e45378b010e1a1cac05286692c3a2bc44758ace814b2c041ec8a6f0e360dfc1ed8a390ea6500404480a515f2390457840a58d7243941d78685050e0aca00ec3d907b6007420a841114ea28fc1cc831706fe1b4c57b401d814a02ec00e83d907b6595c1a740bb87b20e641ed82d9061a0e341f88143201502961ec83db144a28fc1bf801d07320c3416c833c803b0f6c38d850100062ffc360865312da31ec00e853c813b363404e83c307b60294131841104d228c4512822b07ea1cc4b1482f711fe44d44198a2b23e6178c257822705d602ec0fb4269814a36341ed83c30ee218ac1a74263814a0f6c6c6839907860b6411582630c5629c2131c7712dd20d3a115c6a7292e2892052cd8d15ba0f6c51c8a6f0e9a0fd41bf80a514aa10441c68e011ef216a42d388c111fe2654580409d9b1a0664b4a809d07ea008c52a95cb0e364264aea862f0d0e0c5435a874d0e62459c48088ff120a20cc429837b04c62edc5c0895f172628d41bf91f325fe12ac3068985045622f428585090a1a0ae4134843d0f421f7ca5d4263a2ce240435a8263014a30ec6238c250c1a0dda052c73111e10276b4a8a4307f25a546c680232b96575416c8d7f0e621d02011cabf0516008c05283db0ee21a7c169942d0dda5b3c20a809d08cd029655d8023086e0294145869f07b60b4ca1686ed2d9e119c20887cd158a4b94560446784e64404af58d77044110de4fb802285174ea4011c0231575029625e8550804718ec0118ac481270bfc145820b06ba0df421b961910a1008e0498ab90f221bc40528bb30826457c98891b10dca0e34a6586452b76008c7798e6b151e119c2609054814b1e4405246f18f224be420a89aa8127024c2a846ef8966251231dc6a70d122adc31d87250e121bbca0e86c9118e5324310c3d906421882377c63b05ee2dac17f97570bce178c5879135173518ee344860d175218ec2558d8907b21bbc2f38b3d19ee2fb41fa873121551bbe25582ff0d4e1a24306874f0dde2fb413190a910411bbe344960b07ce1cc43d646e7a7ba5c32370cb152a1249ba36ac6d50b6629fa36aca8103c220dc976437987e604fc37b86e106f107865d981e10d991b462a4857f03ce3f1c95d8f308d8742547af8553212d078654486c303c21ca453d8211150615f43b3869f150e371451341e1974a54941ee83c315120e140258a8303c2289c1f9950d05fe2e62366c83715151b0e8f68a7c8d77581495d8151029e14fc014807b08c51abeb5e850f0b121cec34dd1ff0681030e642838518e22c9460f838d0e1a382406142cd85fe0b3234cca711aa62a2233fc535265504dea3e813686bf02b41af466d98b2) (q (ReplayFast.packedGroup 6 0x184c306805f091e3874221862d1c4639cc00b8dc102a60cdc3fe93790fea146c45881e519aa358a00bc4430c5a50442628016800b15e40b285491a5a22044318e25070200142478e1d088618b4a08953d193d0016308860f000a11cc0758e1d1a86110c728416582d204ae1c08e24800b38840288d75006214a45c191dd1106221c00287d323060e1c0954161833a0322063c6130c2205340a7810503321e7c063415f90ce054a0adc1992182146c442403b8936040c01d400b8ffa47243068b372af6350c25e800a82b3124406841538c26183419b821481a31844306852b08b501763028e2880b703bc6ef824f08890156308860d08b6254c2458e1d0c0615949e2405180a236bc0ab8d8502ba35d408681631bfa0594710805d02a634b4308860f0c1a51bc09a938b0a92146c29b8e1d2a26386a028c05d00b618443068051041236140aa81591aea37f4ae682c70a36201443082d080a3015402e86111b3601446fe816702be05647108d751b0a198ca378e230332072c2a485651ac63874029c4d301a101466cd815b1aea0e340aa8d8502c23884084805500a6014402d8d2d0c261844306832d03860ba40cc81cd0396385c6b180870f421e943e388030fca54bc10a82b71b9a495c6e0415b80ba34b4308860f05ca21940ad8d8528de51f42a481c3068611cc62f8e1c82b7014c028805d00b6054c30986110c1a056c0858e2106560b2c3fd88050f3e218404380851ac6350c0799567097a116470d8537093a1c8403f432baa8e38a2172c05d00b6184430687fd10b20b2ca3e949d1b0a146c168c15b08b6388429b8e1a8597184c306832d06a204ba163c6130c1a383c45f832d025f08546e040cba09a06f475d40899fa22c02033c12f01122ba434582c515020a3c0338a430196013c553808d15ad032e16282e501920b2c0338a43058a2a041d191a911ee25cc0974067825e0cac03388ed12e5019e14782d12d7a0b2c39d8755058e022409790bd0196019a195c2c505cb139409742d1825e2b241628b4d15010b2e1628b56851f0b1414742c7858a2a041638a4314d20c64097871301122f8c574868b07d60b92163c2c501122f8c5348a8115d204bc16582c7203223b485e83ed16964c32165c12f14d21c4c162808917c62a04b9e8aee858f2854b5e82c6858b2ba4044812f15d61c1c3ce8385059628cc1628a69128e4eb41cc8a4311e62bbc44f84132cfe46c457342cb870a04bc3838ae9051258cca028aef12162b9a162c2c514862bac1c28ae92caa0f9c2098ae5131e2bba162caeb15d204bcb018ae485731d540e1965506763cd2055c6a90e0e1a2caff86c681430ae40508047058a02ac2dd842315bd0b165858ae1160e1c94b9c8901114e2df457a40ab808e2c2438382b90d1a57fcb3b4047897a011c05085c080d30b4409f85eb08de02aa023c32b0a36028415c804700d22c1c39382cb08d611bc569840f1a9501a603481990572028419580470a3612f4162838f15a21cec207850f0d350e3e25485eb0e6611bc33a42c58ee21a3439382cb2cee11ac23788c7113e19542bc8d4b086d01a606482b901420cac02386250bee146c0348a43016e1a343079671118622e443888c50f4e231c44f913105fa03243b884a90d521d2c4ed93ad071e135c39387070c4e12fc31485bb283a195423682c502ce13642c285f31132220226bca891476186c5384069857202841958047095212f4b5996bd0e4601a41a7846f05971a3431388792ced01a6b5e806905962c1c4908ae08597162c4b04047808e0b2c57e85bb15b50b2e39c86b906024b8418783e71486032405e84a90d520bf4b3888c3103221c4165926d09ad011e25484bd0d9a011c39b86c10a4a1ce4b5986af01920d3c2f587f1106a21f444888f5051616941e485808b4b0de45834581a14e2b7a292cafb27e62bf2023c6a90a4a2bec0238afc8a4b0c041f382fd04ce1d4425486a90d1a2e7c37d88c5107e0e3c3068cd90dbd130e3048c391f690ea63b886728657028425e82e081430ae42d280a1065616041d44455ad7a1cda1d4c3a915b21d642d9812e87531e44a92862e865702842d283a90f222b7ca9285b7158102862d282b906562c240508ac12baa1542050caf30c1a2c243a684a90d521a3422a85250986028414496291476240434f88a7117a1b2c13096ae8aa30a2451d45258a4a21ba195c5a505720cac2de86a90aa21c6cb1489012bde18aa2a8c5510b860b4c14483ef27fa28d22e1c1c30e36170a2dec03d2a4a188a195c2b90b4a1d640978c290b7a1aa45628abb2eaa0caa2d2c5a50e3618ec56085b715bd18ee2d2871b057218be2c0862b957616dc56c462395ee410456245c387de4ff455d86d914d5169625e81e109ed0ea63ac83a9025d078615c86a903c2170c01e87670d3e2bcc51d860d0b4a2a241ec91f714e116962d2883f23e9170e354868d0b8516a63fc81ea83c30ae4354868d03c216a42e1d3dd2c5116a601e87670d3e58ec51a858196fa0b36463889f2a19078615c8551007a1d9c34f8581151a289c0f082cc8b0300f43b3869f07b21604b0482cd118e227ca86917f15ed16063b3869f144a1cac2c04551851258a448088a716fa2a0c4bd8a3489fb05f400e430b94620a2457142b9955e0c2c55982b9061637fc5588ab3275213f4530430b9bfe) (ReplayFast.packedGroup 6 0x350c220897f0506084c6e0405390ae005c6d7803f10b2220c029851b0002361402885ff0b0a01562a98e2280a74e146cd403f8fba00046c287c31c45005e01a8045002e146c0298e210a5635d40b89385298e00fc6cd405382f2011400b851b0942566a022c0011b0a12447108e2502f2040410f857b0087373401dc36d1bf9005e43087db0002361400b81131ae9005e42b87dd006a00046c2804100a234b4309861102e2005c082810f0f3e366c04380851ac6350c0798bcf0332073c0a08e231c2e15641b583730aa638746fe8dcd1c42094445b4017806a05c442f880310c24e6c098803b1c4200fc6cd80431a86011402e8016808b215c3e288610002361402080510332071c0e48d631c2e03944de8061058208fc2228dde80870cb4309860d01f2114c9b18283042e370410e821b116e10ca01fc32d10ae217c40180011b0a010469686130c221834085879f010e02146b18d432a3e2f3c14181cf042e385c6e0836b06a237f201dce2310b2220c0008d8500a2154c0028584802f00046c2804100a20aec07f80e31bbe018412582471bfa0d446e040058bee301a000cd2d0c26184430680011c36001400b8d75021a51bc01f8e1d271615ac2b48e21092200ec22d885f10061254a338c89065a34cc11f812e8077005c6ba810d0076001201fc005002e35d4a378549021a000470d860f0c1a0d5c432885912a600ee28d939a802f00141048d9b0002386c01a86130c22042400b81cb1ac600fc043879f10ae0564710852d00a9005e002816b0002386c028860f2646152400b886511060d5c70e85651c42124429585850bee474a00bc0050412366c08480011c3600d430986110c1a21640ac8e210aca3874022848d0f4211640438085097a358c4b78d42800b388c00285fb1b5d001600280431b36074c70b8e23007635d4a3780530a92005c70e403b800a010c6cd8e2303a2358c0008e1b007638842488daf00a2034442c87f51161010e0008e1b007638842488daf008635d429580d1278e54d2021c0011c3600ec7108491000a1844307860d28de15240218d6303ae385c0298e1d1312219442c80b18a4e116a029cdaf00a603bc0b28dde80a751bc2a480011c3600ec7108491000a36bc696815b0386317c1a1842b1bf9010ea3785491c46000470d803b1c42124400281991b5e00d40288d2d0c261844306803f01ce056c19681c300a638742b5856918be34cc1a18dc11bfa0924280403b9c4605bc01d95691b3636bca378d75029a041401480050332000470d805100863874938849709a20cfc6b181d701ae385c1dd848507f9010e028860d0a5a05ea01dc005033236bc0008e1b0c22183c30685490aca388c70e848d1312219442a88590f92226c22c84bd002e366c0188d6326f6134426f80338c0238a2018c0e718a9005e0008e1b091a183c4c48855113600140cc8daf03a2074c6b18e1709a602c2002cdaf000a00c47104005800a198c6ba80011c360144248852b01a2216443088830fb61614a9a854922d2366a002c0051c4217f471140058cc635d42fb80011c360144306816f09421ef495d8565020a3874908817a800300146ef849b0002388400b8daf1912082411f8d9b006606640e681cb1c2e358c16080e9010e02fc3e48809007637341298e248067180c24d92b51911005e0008e21002e00c69e08d9b0256388a00bc0170bf6388a00bc0011c42005c71e8d74802f066400b8e1d008a00146ef80ef000238840b78051006207ac3f98863100e00cc28d8e2300860534ab480c70052366c23080851a85010e0b786110c1e152423984771c4a017c269803b1ac637341298dd2806701440cc81eb0fea1f4c3f9886302de184430791132a6a04146cd814d03a215247118d6309a611da00bc0051bbe03bc0008e2102de126c9c58565130e0414086814f0b3e146c6ba81990bee444a000c49b000a377c00b8daf00860004019816d004104ae0d080c881171844307848f011500ce6d7807f231603dc6cd81611ac5000671280171b5e00146ef8d2d025600046e680d91c3a00cc0b3824b048e37f46e0816d03fe26d46978cef1a5100ce696860f006200cc49a815f1aea3704318802b0552390a0b3c04501de0144308860f0f46218c239854f1c45057e0178e511a850366221862d1ce60362000c243000104ae0cc80051bbe005c6d780ef00a234b402f848f1c3a110c3168e731c4617f406c8dcd0b5200ea06cc80f0c66080c91286848077184c307803a808700146ef80171b5e389412f8020807708bc15e82bf1c2e075c6b14021886a37f2000c19901de01440008d6303ae10b470b40018086184c30782bf045e201c40487a30f92000405f4017893600146ef816b1912040400b929d0cc600846fe844d1c4900866ba80210c1e18347128259043e37046e6833704820adc15f80d91ac5005e1048d9b047e05ac0028ddf0c26183c0e681cb1c2e358c07482c10fca1f24404822f1b9a127c7124005800a36bc0b5812a800b005c6fe800528de35d401d8e2105023f6c11f82551b36057c6e0403b802e37f4002946f1aea14a401d8dc12ba238920a9c1d122d100ee124815326ee568a002c0171bfa00ec71085ff000900ee0b7812a802f096c01d400582ca35d42a4800502ce38941c08145002d059e0288b82802f0df46ba80511a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa4030cf071f06042483b852d0b4e41b40c28081010a4e4c73740578332017c78384d100863edc02b8ec703a23e0c02e87b280bf134483b810d0cc60144a72805b00be100c2b280571d8e075c0e8906b25363e0c26f85a7077a310202fd4e500b61624a37405d9c5603bc07580e7204639bc763956729aa131c26682d680b7010c304805380ce01460218fb7008b17ec83b404380860114603404380a2016c0218f071f0641d483b85f900a5016e0228101139d0116022805102fa41dc2d385f7008641d40298f070cc651f40e6906b2536071202cc1c304f5014e2d381210a52216c55b87db0016225c25e85c480a34c8c6df8f83008641d483b819903963b1c043946f1f063c1c084885b0b4e0b22021c60302d60144021814723a5010e2508c8902d605240e6971f20d64124021825d20f101460b5814d257636fc7c180511cde021408290770332072c0e683bb1d8e03940294057a0ee1344269927120dd014e033834f0ba21724060405181f205ac0fd404584123e0a021c4290019010698c8e2b05260a8c6478db720f100fe76395672a3e1a842638293191e0b5ca6a403b891e1244837844320d900d621f848d08ad00ce30383b0805f1cec8bb4021a9ca51f429d834718be51ba00bc4cb2acd002e28783408003000401780351b5e00cc0fa4001802e388402280011b0a002c6ba8107004217dc01980171c4201140058d75000236140288e23037a06cc2948d631b36015c04a893d1c3900ce00b8e21008a00046c2800b1aea041c0cc806b0fbe1f4c255402f800236140058d75020e005c7108045004301ac3ef80011b0a002c6ba87d3002e12ac7104017802e386c24d803b1ac600840198970804300ec6b180f7007e38740108d43000236140058d75020e00bc00b8e1b0936010430986110c1e1344711855908ee2194435886d0f4220343f3808511ae36d46cd8199037e36bc11d8e1702f20adc173807f112a373201dc0011b0a00bc0058d75020e00846a1803f1c3a388c07284d3007500fe0108d43000236140058d75020e00bc00b8e1b0082184c30884431c4600fcab685490086358c04181bd2381010e02980171c36110c0108d431c4600fcab685490002361407b9399097a010c0cc81b31a8a366a029c0211a86388c01f80eb00da36ba021c00b1aea00046c2805111ae07cc3ef8007239236bcabc854b1b3500ee020803a807f00046c2800b1aea041c017804109a2138c6b180e50077020c0de803a8043005c70d849b09963a5c01f80171c36008428d80fd0996002c6ba80011b0a180c6d78e230ab254b470e80e72732138c6b1403f8042146c0058d750002361401f86031b5e00d473d403f802e526c70d4021802e386c2308025002e4e4c70d400b802e386c005853702ea00fa005ce210042002c6a140218086011400b8e1b000236142658b370a62186470e8daf1b36123c03e80208017010c0058dc100b2010c0058dc1002e386c0008d851a5a37f471295310056111c4cb89b50e0634bc029405986a25272005c0171c36126c00582470492377c6fe810309d9002e00585f91c45002e71280171c3600046c2800b1bfa01646d7810102e2127c0294059808a00bc00b8e1b0002361402080511a5a03ac0458e1d06da03646e6400b8086011401780171c36126c0008d85008201440b9857b08120e046d780e31bbe00d404581eb1c3a002c3fa4043808a005c70d80011b0a014428d80591a86010c6d780350bfe03ac02b81eb1c3a07cc2218e25097a5042021c0171c3600046c2810102e238942bd849f0085016600b8dcf1c35015e2479481004100be00b8e1b005e373c6a140558e7a1672022c00100aa361201dc6130c2244ca010c6110c1e155423940178c22183400b80211c4212440584021802e184430684a1004236bc0bc86030076484422d403b807600860008d85004235d408380170c22183401a80450bee14b4acf805908b500d600080351b0901160108d75094200046c28045023637f2022c0211aea005c0008d850c1a14b44a98e7b1c3a0db42a48e2521de3732010ce2502ea00843068611002e116c28d803f933e38a2010c05f091a3874010803b808a36ba010c0011b0a008401ac1a71c4500860ba83811bbe00d46b18dbb004100d60ba83811bbe12940008d8500ae184c30780fd1a8630cc6e682bf0ed608ba00bc0011b0a215c43087c50fb6005c6d78035091612442468e211c4a387401d8ddf007e35d402d80f701fa358c6a181a3137a55bc15b82bf09a2156c6e6405b800236140ba8057881236a4021405386da373201fc0011b0a0494196837f056a37f201dc0351c4a124471088610fb600046c28051070205d44458d74806b005c6d780011b0a00fc71080531aea05d401a80ef00b6377c6e68195007500d60298d75006a218401f8e2100023614020805100c2015c6ef824b0486091c6fe8dcd1c4a37044f883512685015e0008d8500820144430803500c208fc01f8e2100a635d40ba844480a721843ed80011b0a0144445403f802e36bc43087db0002361401f8d75020e14acae9403f8c1e00046c2885710c6017470e803510c2005c6d7803f1b36217c401804100a2014c03981731bfa389402b8061049209141258dc11b9a377c0ff863311aa0dac70b405d8aaa0d5a02bc6130c1a015c07780eb1bbe) (q (ReplayFast.packedGroup 6 0x4ea40e1807d00c2306c0f0808b23da003c042408b811601fc60d93a907b20b54b148289120228ec51a96811459022e60d96db03861d9c334866f0ce201849d4807d00fe078429a809107b2021404540918386035c6678609092a2c548dc854d04f6061caee82312a6e4db4177408b8192064c14b8bdb01920c2c34a817f0512289a042c07f2752070c03e806118360f6425d865323da49fc029834f0c8a1b0a03fd3a9038601f40308c1b07b21d4c5438add00fe112c32991ed013e064c0fb940f069d01fe56e96db153216dc55f406198360f64b6d93a900c201c4225828f0b660c2a030c0612db64ea4033807d082e07d4042873b00fd02160e18d350ecd01f6186806d001901c654d8a991452024c54f406d94860b64148406198364ea4b6d83d903861d9c036828f00fa112c03080370a3e0a3a030c44b051e01c403084f7233200345a482d880ff258c28f407da752522cb3696db00da306c1ec844b001a171c1854071a91659b484692a70896003499682ff0cc101b60e187670cd21e32030c0c903ce0a5c7de405f9a1e5a3455b405d8bca151202dc785040901661f8869680af04ec59940418e620102018c1a1006101561418b9c80a71d5408c40518eae2faa022c6810b05010e5c88090808310041ba403f82e60e5201dc369195100965378a7114ea4fe4535401781e6072cb1b40118022005c83a85f920ed004600b9075000a3c1c0128529002e41d40088f4f000a3c1c0838e2b23ba39ec248848f00760664836907920de39cc31680d91ff20dcc1b6906b209218dc2bd8bf8804b005c00889f2802f010c7638017004a00fc7db80410bee00447a780051e0e041c0aa87af03d6146c3f987dd11ae152483b85592b3e41bc836957b09d649aa021c017004a00fc7db80410bee00447a780051e0e041c0aa907703d6567c3f9906d0fba235c2a48559055e41ba00bc017007f180c012403583ce019a012c0251f6e01140334025854205e425080111e9e001478381991d09005e7db80111e9e069c83b400795a616d45634005800e05c4ad08025000e005c7c18e0f000a004430189f301920724835834f1a7e33dc52183f915a9009600380171f06004439696e4802f00447a78017036641da00bc0111e9e042c0038101002e370c0088f4f20ea27cc0354017802e41d46c58006802f1f7c3f580251d8e005c83684910a4e00d40088f4f0bee1c5483b403590b21fac01f8e6f2ace30ac25e803520dd00fe0088f4f021600fa00bc0111e9e042c00b8e6f007f02140c285a720ed00963f1800702e2014c0088f4f0f96001c080817125a63fe410f9078800b001c012803f000a383c02c95cc800b0094836803f20ea12440088f4f1f0641dc00285270e2900160028006807f00fc2c48c07000d00fe250800702e2566a012c007004a180c00380250a6e12740b885a0804b0094008856f20ee41d42a480071e9e5384737803f1f065734299847f16bd0096008856f0926110c01293691cdd0096008907720ea15247a780251f0600fe0d98bba804b001c008856f2b9a08ac29940079f6e41dc2fd8067007e00447a78fb70082001c2a4858922b21fdc7c140079f6e010401f80111e9e41dc0d38157008601440038029021e55f4ab68f831d8e134419f4007a0ee00fc7db80410086014429b906d0a7205d40088f4f034e04c4003957d2ada3b1c26884eb09e200944ae80c8804b5674737400780223d3c7db9077034e055c01280551cde001c26080c90fea06248e48f832b22065c7638cf700e1015601280fd016613ac03f8b3880a300fc29b906d0e8e3edc020907700223d3c83785590fee3e0c087946100aa186425a808f0796014202ac0111e9e3edc0d381571cde001c26081f280a3023c07e8bc90c3200b43508271181a20ac940404382ea00447a78fb71c5604cc8ac877300523e0c02180a720dd010e24b80552cf100fe30480668023016c0288057007e00440218fb720ee05bc03092bb28de3f6c0a68f071f0604140ae833f22263b1c07781d7204641ac0ca897880af010c7db90770bf6146c01f805720ea05bc02e8599094a41e202ec0431f6e010402b907500c2146c02e805e80c300fc0218fb720ee06640d095231f05017e02b9075007e010c7db81eb0fe61fa4a378fdb00c1015e02185790c1204a201fd07700863edc01f90750bfa017c033403f80863edc715806d00ae03bc07580e7204600fc737406d80fa15842b380431f6e38ac0b1815d20923c1c29c81110e05015e0218fb720ee17ec02f854900da05bc02b407d82de017c58f406d80863edc83b8a1503424f047c1405f808618240218fb7008217dc2c4805f2782010c7db808b20ed017e0b7854900ae01760b780431f6e38ac0b1815d209204d4783404181de03ac073805d204639bc76384eb0081015e0cc801100863edc83b81eb0fe61f1444c85f10b4e3e0c0e981d120d63b1c06282c100a741e41c090228023010c7db907709a2017c783815d00a617dc03e805d00b61594008906f0332015c26981eb1d8e1fcc0e8806c802301f426890770aca41bc2698ec701be47b4008407d80a6010c304804300fa3edc83b9523011704ac7c1407d89a241dc03e81d11d8e134c8378495090e01fe93f85e880fb066402985f700863edc02f8f0702ba13447c1810900ba07ac88987f300db) (ReplayFast.packedGroup 6 0x7d207cc07511a1023e6c580bb04e60efc37682d304e603e404781cd0d8a073c20880bb1e6a10541df86ed000a1d5c37a89a706524ee408886a109ce031452182ad223a043408985e909d61d22089c6ed0e0215043cb833507a22b0c294837f1dfd044613980bb1e6a0efc37680050eae1bd44d3917505c104360bb90de81f309cc05d83bf0dea001407c81f102f2497c3ab86ed1e6a269c9dc942d22ea0884af686a105c102ee00280f9011e072458984db137609cc05d909e81fb2ca455b40ef83622fa42f28a46811f001407c82730eae4ca4670909f185e304452181bb25221c043768005265203bc04794f30a81023e00293290eae338407c8273213e30bcb2a808f26c64a441948a4328d2139c60886ed041203f435c810d2b5e27046ca410da9164e3a07ec6f501f2181c9dd93bd165e1d244ad879712a23ad42178ebe8177497c19e40518a7e1444a554005845209cc00286f5077e0ee407e80510f2a02ec12c86450c9e4bcc39e810d03922e8205dc0fd00a202ec0884005817603f4114805121ae046408d8365093219143ca81130009046e1148119017603f413990a100a2435c3ca800502361264322811282370c843ab81210f2a013408d85c0824333dc92b411b8e3e182208cc22921ae02ec4dd83650932191407e805102231e540898010821b182416d40bb9a9a4a9c13990a101fa35340288795017503f613990a121c2435c07e8415007e1bd439d87810e720efc08691730221044e006842f20d104464db81f517420a84779961f09850436139803f21ae03f43c090a11dde353405dd371072618246ad403fa1ae03f4139822901760efc20a803f1cd249248c589bb00f257ac58e403fa1ae1e1c028879d0c0e435c07e8273045202ec1df841522e600fc11d8475019100fe86b805101fa09cc20a8229214202ec1df8ef31a9a4dc49a2803f08c62c9a05dc415076a0ca4190938f040201e40a4925f0176032207ed639252103be69c8e0e81d719b464c40cb81963d02074c1b503ba0322063ca3901de03ac51586a9146a031c2288efb1475031e51580e9147a031c51d40e980ce03a451f871b2b9631ec51d827b102628ba075c0ef01b228d407580c1147903ae0748a3f0006032435f84b301de019c075875501b21c6c34e95cb03ea1a1463d8a3b03ce03f4513810b832603fe0bf8f6881fb0c4c4a2853d1486114487140ef81de13ac51540ef81fa28bc0748a3f09a203ac06c80ff116a1ce40774107a2be01f2077c0e901de28fa07fc225146a28ec3848c910f2228f42c58a370e721ae418096b3061e0f9c5218a27231a334207ec0e9147e1cec077cd37147a02ac51d40eb81d228fc06c80ef00ce03ac51a40ef8b92173c2e58a2f019228ac39d861e81d703a451f80d909d628ac2f285dd019228bcb5e84b9148628f4b018a3a81d3036407485e30b9a28ac275806681d328e411286a70dce28ea071c28915e103665188add15be0394571875501b22b8434e946d04ee038c56387290afe2b6440989a1154a114425986bf0cb2133a071c69d2802572c63d86d727620d1c06286dd15b1036656e8adf1462036407182ff1e7d036656e8adf0e0e03945718a310d561a943548a4315b62a9439c800301924b8406c40e595ba0a2451840e387860f4cae58ae081b30f3453f40d180060322063c0ab145502be2868a42815b070c4ff86a103864a04056827504e204b42ba40ad8d424a0415682b1043a02b4057814b080d0316538808d94ce00dc53a8725011a2984b9c88ff113e543453540bf8b66019a012c03714ea0fe453782fd0049023601b8a7514de023452e80bf14e60a24512869f04e60f6c4bd8a6b14e21bb419392f6817f02fc0628066817f023452e85f7017e29bc01b8a75051227dc512408d9b2600de5388a6f00b200dc13b8a7300ce0234062ca670b7613ac52f408d80b200dc13b8a730156298201bc037001e29942bf808d014f050c1c6905e811b00dc53285c914cd01665388a67011a032402c8a5d07fe0c6c01b8a65027e14242f0852280b329bc3b88058811b29bc5d9927f148629b45288a70806f29bc01b927f14da23bc351866923da290c17e808d14e644945318a7114d61c9c6ee408d94de00dc8f68a43018e299c53087710d16023402c8a5c806f1cec3b8803700ce09dc09b833114e629bc531840f0a7e29ac22880a7018a1f5201bc5f70f3a29bc01b96bd14860bf406380a114be29843548a67095e172c3a785f70b62298c502830d144a37ccb284037818e29bc0508a5f14ce17dc39d87550b6a29cc2d88a630e36143cae5803708f24ec2063c0d114ce031c52f85bb14e503460638a5f14ce47842d98276818f29bc53391e12aea1cec3aa84b3018e09dc3c8869d01a2289430f809105fe03240fa8e070b9e3e82068d1e1018e29bc3c88277140a176a063ca6714e613ac06040c597562972060c5b500cd02fe53985b514cd016653a805924fe29b202cca7500b202ce8bf8a42814f029c5388a4301630b343449422814f1a2453a8a71082609e4360950d11c622cc45380a714da18a46619696814f29d420983008127190caf0863c8123045c186407f8e3601843a98d4100fe126c0c3408b80c2549413491aa810b098c0fa407f80c204c409c80290a2631fa030cc1b07b25b6c9d4807f00c2234c514406180fe))) (q (ReplayFast.packedGroup 6 0x3834022405f8286070c1be87550e7605145ef89e9270a0a9410c83df05c101263c88013007e181c00d8143009e0774b2a92cd01ee025a01fc0130c0e00fc02482e30191012600d8143002600fc30380750092025411d832100360df4066815c80931afc180804904f2017a03ac0130602024491e918f246a09e436082ed00ea32aa048c0130602024413c86c100bf0bd402f95db187d0246303803f00260126b2a814c807f181c00d8013007e462c05b916900f201cc91a95cf06220124b2a80c900da0242024c0ef20ad00fe331801b00261e443aa803f07821bb4380832105d21504024403fa2f2181c009803e81730e14557401b8c0e006a02fc6c122410116036838b0419006e0748013008a02e43c8801b03322d9c05b80c703323bcc5b38115060205248b487bd00f64c2c24180911a96017a063d5cf22d102deaba9168803703a40098301008a02e400d8791016e0adc13c86c1224245cc063929507ca0a0c73589f51d8102de00980450172006c3c880c903be031409d8a43060202dc52180f9128e2c0207cc7130e961cac18b83f1128e41347008da315ba168c96c40e9808a004c074404581f2004c0a98159008a037c35f8c4482b3004c0a9830101f2006c3c887550ee2076c0ac946f287e290c37686f50e0234a40b785410ca1056607c815300260c0439d961d0cf20f043808159114a15b20acc7710662103a0a9c79101f2025411d804f297903e6ae7917902a6004c13c86c1060245cc1e192e122f20254ae780b900361e44b6080f902b203dc0878057198e33246658c2d0d4a406a02bc0571e8a3d1c2a78f42821f1d548d38187021e327c691804f032103e68b983c325c21c8c00983012b9e1e442bc800f1602057c07c8cf91a023f9c67940f981f22be20afcc4f0e0e1d1446e87a72412311a07cc60f01f21d3c28489ac81f3343c7f38d08818f128c89692310c9902e600d838c8123081c04881c1035a3a7a048ceb503523e8200dc0b90192004c18080c701720244190801b012a03e40aecd5f06c103e6b2a839d2672493c13c86c105da576c07c82388037031c05c80910642004c00d92491789006eb2a8b6702ba595400d415d84f21b041ce82f0829b032400dc30d0035031e009809101720334063401b80da006a063d655029a19e43c7873b22d208ec06380c8829b5954186910f06960324036900b202206b47cc40cd8026595413c86c11a4102e600996550602053413c86c10172053497095cf0d8209e43c8804f06421d54300815f06c251bc79c80cd02ba061c64f8d2282bb1e44027815c82bf18048b992e1069a469c3c8815d8ee23644055c3310f221dc4359867301562afa0a6c0910f22004c190965503860534b0e811313d219a433b85151792414c170414d802605740ef80910602062cb2a815f046e0c340a6807b00f21934521806d0715057e009815d03be02440c583212caa1e440a6946f02da25dc1b1415d8f22013c6b480918642004c3c88b17078209fc048804f297a0772048c01306420f0458b803f819201140da4013882a1e043c187910c0e004c0648415082608ec1d683b7082a104c3aa8161007e49248c589bb2616050c048800502b900fe1d6841508261d540638163071a00fc0e18c7302bd058e5b389bb028505861da83ad076e105420987550cc6043c04880c702be00fc0028b6712524c2c947814301a613720afd5db09cd031e186806d13b902464f786188027104c1f387910ee2290c00986b30ce60cc43838abf070a45bc8fe8a2d1e6a0312009c4150192181c3c087910a36004c04884eb0016258406383850335031e20a80c908264d2401f806d0ccd002e331800a812303243c88579081e003c5678b0116062b743838055a5ba21fc4e640138a361054064860708261e043c187910eaa004c2bc840f001e2b3c580878916062b74394813f0e0e1ab48c0401381be0554331800b0a7e132422e8c9f098a0eac139827d04fe0c4c048806d018e00b44dc80550025057603690fd2011017e5218d911dea0bf402f400b80161aea01fc413071a4ce49a483d71e6a4df401f4155858605520adc67f0c1205c403f94c682b312549c1415583b203220a3d1590531050603d93451af104e60638a2c826f2a4c0508adc826b17341d341338ba2142a06ec4251f61035628f867c81a7096c69e406f8ee20c843ab81c3275218e46c683d928aa01841db95af0cd21a1c303860100e204d4779842101ba0bdc037835b06ba043c734910905de03dc91a80d509de00b406988ab026501be3b8807106fa01bc9a293392bca13ec09982ef22122ff2099c3e70ee2233c17380d50ade18fc39f8f050e062c042d68133025d03763b88061275218e46c683d90c0e515434381c32b5e01c409a8731019218041f380dd073a01bc9a289dd2bca233c2b7903b0f5a17b206ed3a90c7236341ec80610c0e10840e195af19a60edc190835b06ba043c73480dd06ba442477994ab019201c479189dd01ee48d406a84ef005a034c809843106cd04d61f38cf7148604d43988c0a826b229c521806d0d6a1b2c5788a3915ba18345a841338e161c943a188e323d2229c8be932515e104be3358abe825b2a0c4c78a8682570f8c008412987ea0dc2092c2eb024306ec521411b833e0d2208cd3ed24b1044e28789e88223198c955410d84d2) (q (ReplayFast.packedGroup 6 0x2a62037c00123b21b94275946d0d3a12f405c801500c201642fb875300de0694b9686090f161914207808d1a0601c2046c19902860e347808f7f1f5a048c7354071a6620322037c4f50dca1e1c30486770d8205bc829950502a9005603780710e36147404680710e36024c01185b7012e005454d4097811a01c438d8093004616dc03780c5012e2a5c54c832f2c51025e046809300e21c6c011806f018a00042758ded016e025c51586dd1559025e39285070e9e5ce44c288fe802b00046f68014812701c4108806f00e21c6c28e809315821854062409380020234037807101261a7c3b683c30e36147438280c50632141c1f787311971024e0378001011a01c438d89c5012e16dc04b82870186089404940c39602316c36c8c2481270a1c07580c7012501c606180010ece1a7c8ec808d019a008c2db8070819b01bc000864a818f0fbc07593fd14e2500c5ca4093982a024c5c24097951e2b1404b80c7182e31ac63386dd170d031e1f78779146a4ff45d440c38002476429a80b900a301442a040b9800201bc0ad408b8002383c04540b781c628d201ec0012a4a46ac01e810c816b039457140ab8286360204bc65d16010236571808595b22b740468ade80df0004030403d9c1e0212000c001007900562a88b008003000458080150aa1012e0698b348083028454d401580024ea45388b01002a57543a696290e622b7c5798ac1062e23fc2838906802b00049d48a7116021a9c00585f707860f6cb1481430e6204a434c8a8915be0c5ca4b890100820d4c4b2840528662fc417b830310ea089c06481571486117c13086650fee0c142ef84d9155d0006000804b00de575400a874d15e22afc56e860d0a0e27aa025c001275200545374001802a000451c40158096002c00a404b80de012c169821127520e3416987050dda1bac37295d50d3e1a9ca1682732d9e53141f392f7290a23fc1c28039113e15e409788a91b022b2c673856c811b0e141fa898e8097000451a808d07ea012a046c06f000228d41128725038656bc1fa948527f2240447f818f096e47a43109675170d01be037876528aa4ea4000811c80df002c00a8763000201bc543897b147101be3b1800100de25ec0a183f5131e28d2037c00100de004c5bd406f87ea0e244c78a8280974fe4206898e80030a2404b800107860f640378725011a012c578855d104a426cb128adc80df0314b748a4300de20a42ae8af080df0fd4392884f11fe1df489d82f7226a157a000c09700de0a241c683f50156000432280b507120f3c82340b5988e312c1c2933681571c243868c4680030a2400080ab2dd2290a055c72519462f32000c28900020e3404b82830e4a1d4c13c86bd01561b94376871b0ec21c741dc83bf0d0a10440be84a7004602d458d8c3b2c4a179c283888c816b0e14392874d079e0c5c7eb8521041e23fc5ac8d090bce5d2a000c60d00020f3c62340ab8512025cad780ab00462a642db8adc81570a2404b95af001614d485786710cd21d3405580b51ba214f413d83b90a0610442f6930711fe265453740b5962a1b84118864281571bd439e83b9082217b4bad40978512002c22540938d4e2f0492840919826359201ac035019101e656f8389078a0fb403381e708720e6c4274075a13a1dea014c79500161e72013c14f02a201e40148027046a024a031cba124be193200cc6c125be0062022cb8d0a52011202fd18d0255016e7a08fa9034e4132022c5271e1500e61fa838518c900de10493c10c1100be02d800c80274ea4062400b8f22002c0098b0327e62c02009c00b0122004c3c8875500be00dc01c93f3008a070c03181f700ea56941a7802f15c101d666f80e0808b002c01b93f3070a1e44009809100720e345d583e1208a064c7bb95a523a900e601c93f315c100e61f493f30072290c0588af48073013c55884172d7a5acc180834f0dca2ce401c8afc806f024400580130f222c1c01b804f155e0fa456f80451486105cb5e96b306020d3c3728b3915f600e62ee907a806f1e440058b07079200dc3828c8111da42f456f83c907d24af40bf80c8806f004c048800b00be1d5403181f715be2b44064817f005d002e04880130f22002c543805f15120e143958a8b0e0e1a2c54196030232290c22881872d65002e009800b151100be09f80748017004c54380c9002629fc048805f0016070c0318013069e024402f800b038600bc3aa806303ee004c09f80750b76178405a84eb14f22a0c2c5950d150a236c35c8739105e21a41bc402f80264bb2005c0130f22002c383870d183d002e048805f00261e4401b8097001600bc0558039183216ec60a40ab98ee030c2f08c70812f2c9458c8b21128e1b5452140378122004c3c884eb006e2c9414a8c8111e6227ca868b22806f017c3958385006e31dc63185e5018600bc3318c7d0a7e1a242288118806f025c46e87a7275a00da04bd50d00723072048c7710662004c53d83a90ee21e449f986b280f70c8caf8821b06ba094459a40758bc2064c78e4063822200ba02fc589001d01263488af0808b2c042b18aae807f2b7456f82fd0b29006e34580628027004c00d803f0092050cb2a86070f22063402780b90642011486887710c0235a407b82790d824b8408780aa808b050c180837d03a2017cab4946f00f601e4323864d1b62) (ReplayFast.packedGroup 6 0x19c03a8a4305f2016420a807880b3000403381f5019200d42ea805880eb104c03a40799fa229fa03ac41714fe2c44064406580ea05f40328079161200240628d8d083501e603a8065161205f400480c500f211c434a407988225cd2032c00100ce17242a4875300f201fc3c08065082e07d4064803502fe084438b89be80cb0004033854900260c3403680650112003c81a80850cc2078c4a74089811228e2042c001068a019a032c549150e0194544407f80f20004033801300fa105c0fa80c902fe04fc3688a8880f3000403385c900fd0166009805880cb003c032407580ea000403385c9010a01e420b800100ce172404285490026290c20c8003011615fc186806d26de40d2045ca8910862aba042c00100ff004c20a841303ea00d402cc30d00b101d600080670b6216cc2e48a9f158a572c03f8a8d075a0074086807480ff000403385b3153e16c456295cb0786004c51f85090b924a5c132883f0a8e229c32d9193160901e600081f5032601d601a8f6880a342147e5842d0019004e9d4800100ce004c028406f8002019c028c0c50012107a009c0510012004a028d3a90002019c97480750e3601bc58480511602003c4bd8a8900f2290c297871b00021d4c26291b5030e10f203cc0c50286570a03ac06f16121d4c2338cbd1512290c9d480c515e62c04344859280df0004033877100dd01469d480c500120004033841f2752031402880090002019c037cadf0b622f84560405180a201d49d480c5001201bc18a96bd148603145448b01078a050c6894051a75201d40c98001018a0024064806700a207d456f8a890b9e03fa03ac06f0dda25ea037c00127520314004806f0dae4ba40334071882a4a42037c001275203140048adf00ce01bc2d88ac080df000403380c500122b7c3cd85b328da2a6a02bc5b100cd0116000879a807b09941e387510d520bfc8c9868f118a233441d88112d1e214c94b839f051a12a425684b108760c7c18e96a9119500562b991eb0b7d002602b806f0012010c20a800100ce00545528aad008a2a8c099803c808b5af41808aab1485010e0218002807b000403385b10002015c03390a511ba456c284857f0e9e002400e817d28b2197c4d6401580de000402b8067001210541c4832d071a01c402290a50ba223748ad8015065a00f2038c00100ce5af41808a4300e2172c56d8a5115b901c652183f120990116268806f0002019c0048acf158e0ddc05085b114862a441fd81390dba2b2a00ac4af0b6213f4a2c4009808a0cb400a834f0afe0024543806f001e029c2e48a7e802b00241968057150e01141c4806f0e1a5af452182fd0d56005453c8d99062e1cac1f8941d22c6195c6b94015ad7a290c26880150042182a004c071008a0e5c00490a5069d002600488dd107647d2038c389001256f402b845500dd0026000800900cd008628786d70e7600043a995cb18f6352c2b893b100423742004c26d078a01bc02b870d0ea601c434f8075214a2374473883b104e214c46f8a430d8209bc00482aa80eb0e2418c839700de015c0cc870d069e5af452183eb235a237c73d883d1066274a038c003027228a40238a3880df0cb402b80010286019c03787250e1a590446d909b1c22290c03a80790bae1d24646807080f301bc392964111b6426cba54075825204d49834071846603d489a8adb07860bdc1fa85cd00e901be1968641000202940008be080af000403380c903ce0e2402b405980da3e8202bc32d019200040fa83b30b9e00f2028c001006901160008066807b00f453f80850002019c0288001148e2b8c02b803503ea0112028ca4700a22b8c02bc41506022b6456f8adb1c8247e45188a4307b645ca028c0c90002291c2ea805107b62b8c56385d92bd60fcc18b9173270e290c8d28ada80a301445de8bad146a2ee4ae78bb701622dba028cad915be1b7456e4045871a291c7d5403d95be0fa401e861515c500f60008079071203240338add2ce6290cb5e8417001e2b1c2bf904b291a4202015d0630a523c0a00ac04101422392000c06f002a000401e91d90dca449c028806128da531c8a383c30e0a01640d2878b09e613d4a6686451a0a1dd402b80c900e200ac232804501fa0232038c051002a0004030806f007a4764372878b09ea533427981a5224e34143ba805724be3bf4322946d298e0164a7d8c6080af050c20a838d00ae0d3a037c60300a100f6028860300a20004030803d298e01bc77e8ba108d201c4055802280e3014400a806f174200040308b9702021b9489384fa80df01440008061007a531c00a8bb302860e3452181a5089e0f0c9448d81004624b453d403d80a2000403080150a6a2e9401e808b234e5ca2028c01500021d4c028806f224a036c334865880df024c000806100a251b40ad91d90dca00540d287870c8a1b0452181431b2a0e3478084cb12810146000801500a201bc34e91d9228e51b437287870f1619dc1d6850520a501be00080710002018400a85352a4a1c6c5d28d1d075a30e40fc807f234d014605c806f012e14d438d8050812f01bc049c00100e301c4304408d956e2a840118a7b156a2b040bf8509095e0c6439483a480e300540d280012512018403884bb071a050c66e864520a901c60008015011a47b42078a432e8604dc1678070811b30e4ad840718b6e)))) (q (q (ReplayFast.packedGroup 6 0xdc01d40938df2046a02dc025005e002c37a80d9016e1ce409092f104790096017800b004a003402d838d2caa01b202dc02f001600948d9873916da071c52181bb2e1e00bc00591b316da07bc1ee800700b602e4361405b805e002c39c91b316da071c0dd90d30dea0d847408c5701890096017800b1a7e1ce437a830d1f9e290c494930b225a5954012809329ae3182021c11b264606ba017c2c500b61d2c00387390e7602d42bf80b1005e105402181332caa0e340a180c5019e417c56d8aa5054e2f4a017c007016a15fc39d81f5019200bc95d8035137d02d605a805a816302c402d40b58b6a2b7a058c0b5012d016e00387390e76012c0398057001e15fc017804300de1354028402f8e761b9406485d5027e424c7ab878100a645a43ec8f8a800f001c068873b005e2ebc2018a1504e62bac37a80b1070a0fcc3c0965507820e340fa916900b502c600380d115d61cec1c2802f175e1ce450a83f30b1a104c5f980b119d90346005917f01a102c652880b119e10346521873b0e72034439d8739159a1cec5288ace81b3002caac40b7816e48f41e0402f85061cec0178413003a479a003c73b000d00be00e802e81a333ec5fb8b010cf633d200ac0150386011c57b869116121c1c395838528820464471845123d257e41058ca707ee1bf45f3401595ee2c2454f87b7151a185c13989391e6a0f5c57f83850d26082c1fb801522024ce42ab909e80d308b43588068819b007430440c7967e3f2a061c01d1e9502fe52596548173180ca7140b784f24a2a05ac067011616d406c40ab80020f4402f40a785120182000c0011755029600083a0813b00046b5409780021702049c00122310246000877e811b0004586408b80025622044c00125590216000920a80ff00043ce407580021e62039c001160d01be0008ae080c3000451e405f80022a2a02cc0011585015e0008afc80a30004558404f80022a72025c0011605011e0008b0a808b000457a404180020f8201ec03d0c06002c93f91e10e762e840208d0500e6145c94e404197425334682403d8c06002c93f91e10e7607346504029888a1822011c00b24fd0086000963e803b00040144015809608a2003c001000d004e000805e801300040274003800203141f0801117563b42000c00100ce002400180130b6216cc03c40098006004c518400380260144004802314f6015c5628ab7003a2ad40008067157e248c48f80450192000cb5e8aa1007a290a004c041002a01bc0628009003a2c040108ad080830054062800900ae2c2200ac057002a010434e94552e9d010600a805715c600042d58066802b0004033801d00b2000403380130dae0c543718617078e005401080c900065af402389cb0081015e02b80c500120a245804059869e2b1c1ec95cb0b662a4202bc77100021e6c03040518002015c028403d87d600f2028cadf00120144b58402f861a00ba022c3c70b9e0112028c51b000202440624045849a0aca019c109240a049a00ec08500660f9c02c801d00a20004b6c840a803b0074042807f00ea00ca00ec08500fe0164019800100ce004c5808adf1476142434782ff0112000c5579631095e23148ad85b10b5e05f400e8044811300040fa80351f41021600080670a92004c3a481330baa034203fc00100120314033857f00b200cc2a480850d3a1d943cd80890c8a022c0078add00fe2a62045d037084a41ca044c0010f361d943348df50386004c3a9873921ca36f438e871906aa022404b85112006000c2404085810a022c8cf8032811702140008009018a019c2bf80330a92022c1ec808d012e024c000806707d2182a049c013000615240198001001203141ec808d0386019c2bf80931672166ca37834d070a3d1204bc00103ea00d47e240938a221bcc2a48033011a0004033857f0026000c24496b300b200cc0098a4300da0fac8188a8508de29e2046c00f07d22a1a045c009274e0312044d649085a0372042c085006501660198059010b0f9c17d812900ea00248d080c480eb0fd458440598a92004c000864700b2167c88b830d00660f9c03380752d7201142bf8085000603240c9814f0d05021600080131fa501d60008013061a00cc062800915be011403f8a9b0d3a1bbc7e9406587ea2c1202cc0132b5101161f48a88806700cc02280130169011601980131462016400080670a922b7400782ff15be15fc04290248067016400080670a92004c032804500fe00cc5808009018a01d41798639150e128427f80030192064c1d7407580020194022854900b201fc0198b0100ce17242bf907e806700040338013001e01d433082ff011217fc7ce81f52006000c01940898026000432391170a3101d600080670026021481282ff00e9021600080130c8e445c7dc803500063f4a022c04500c901fe00080be80cb016400080670b92421202cc00100ce01942d9801300b201d62d8807880b3019400080670b62000402c877100ce01942d9828915321a7459883c30e5e174c3bd807511fa20ec03f8085075a0272042c6650512466c543407f80b21dc4000806700ca240c3d485b305122a6434e8b31078601d439785d30ef623f441d945902fa00745438265233501e609c8a2880eb01643b8800100ce174c01a81f5008a3f2a032c0590026039202cc06515c62b7c0098a310002) (q (ReplayFast.packedGroup 6 0x449a009c1ab067d000e025803b007e2c1456e804b0182004c0cc801b000e1d5c01a8069001600540368acf020e2ab40218a430d4204fc35c8027017a000a01fc01315ba179c0258af1007e1c3c00495de8027004c556805509d601b2009c0c9003a015400980570001006e0298abe8027014c55f84d115ba012c0098b050abe2b3c8c8800911fa1e9c9048af08027012c00d81e316022c14032801280af001cb94405595ba03040254053ad1a012a027c1f501d901369d984f727924282024c4d109a649c482e40458c1217f4033403d9f5e419c27c81ab00790106a7480a31f02020c01ec2231d8500e61118004806b002c007402f800e1054044402d888a147a011c03d0049006e2c48608803302548b54015804a002c2c4802e802700249a9400f800e449a004c01b00020f441e983c90786031430b8061001e0074016800915c6001c0348071224e02cc02680c92c0e2a940c08ac68013006c00783d1000203141e980610792185c1e1801315ee37643508008802716ec016800f003a0f4c030800100261a8400a40138b7600b4007801d0002004c00aca9f0166580c036401387860f4c03083d10002031403d85b9005a006c007875b0792185c0048ac5002a2b5400c8a4319ee004c064857900a9006600780230059002679a81c30eae001c038804d137231cc15c8ef3260a44e40048103003100b6007801d07a2000406283d300c225645848af30d42001c0598b01057219ec35c8afa801f00041e880c507a60184b2a83e7005a00d43b8800107a203141e980612caa003c21083c32bd60f9c2dd85b9007201040098a97132201b2020d65507ce2aec4c88abe8027595479a8757002500e6af596551e6a1d5c4ac8013158100d6398800107a203141e980612caa003c06483e70eb6006c2bc802d0b72589420788ff10f6227c4e68b2a805b2b6456f899115b9003e3ad83d300c20f4400080c500360f0c67b80bf14861ad40668579001e00e456f400f8786000400d83d1018a0f4c03080bf019a15e43988cf71486384448088a70eb61d742dc840f001e177cbaf9423084e2c02011d6031609006e04b80010786006c011802d00ea010402281f5006a03ec7e54045acaa3cd467b81c9031a062c03d84e7008a13a431a84e0808b01d4190814701a9010601680752caa3cd44dc80410392063403d814b054a2f62020c9b903ea00d4063850f011500b6190807108ce007406481f5006a17647e5402380020f4c16285b51461006e1e880c480271a8422480ad043a045c1848285080d003e0fe8ace80131a84940835f0059000e04c8e928003016c01d80730036000c0288001001601bc004834f23da49fc04e8a42801312bc01283e700120324145888f10660c6c6b640098016009420b8048800300ec001800900de019c01d80510b9601cc062838900360004020838d2089002603380130076000c028805b0eaa01cc00d8009069e1cec029806f0b96003c2bc973700b2143c5ef831506460c940448d4b0ae211ac09d89d3106a21d401180c92d7a074c0eb8a430d6e0b74a218057009e0d6423e40238332079c0fa810a801f01cc3958045197e012a004c03b00e6019c02287090c1a15fc00d806f0a125b12001c0030192002402d400380b600ec0cc805d0016008c00191e10096070c007834e80bb06640fa803b010a019c00d806f0332173c085405b80760292029c3eb07da02ba024d27f14861eac02b403f8d16012201dc03b007e006c02d801d2e6a47b423d834e801f003c25d806300a61b0a02dc03b04d6006a01dc01b079200ec5848b012c5223f43d3920915e500ee01f803b00ce002c8f6834f1766032409f801b1602016c01184bb2646018c7af405b96022abc02e8ade807f00fc1a7803b00ce016c00580251486017c00d403f811a00ec033805b0016146c47786b91486006c52285b9007d023601d806700b6002c012808d069e00f42078608811b00ec033805b00160094521801b0a92017e20c800924fe11ec52c405b80361edc521805b003500ee00d85b500762b7a009c01d002500ee1c2803a80b70f2413386b52865006e0498a79011a019c02f8a871512016c354801a81270234033805f14fe16ec2758a76811b187402f405b879229e41c2805b025204b4046405b8126031430b83c3003a01341a7858b24fe2a12026c0250eaa070c089873b00b6095c9b8804c81270cb40554061946201842dc85bb00f101de20a802480d3104c012403b993a1c1c1e483e9168a21342ff8438804b002c8f3800b25361e2c01291b101b200ec1a78aad150e290c3d58af8808703245568af9159e01a4521403b80164a6c00791b101b21d5401d878b0c121b9401281ed148601dc6cc8a5907d24214841854f0aa615f483e8f551b2a49ac2a1403b8076002c94d80d90332037c8d8809300864bc487f823d0249010e005929b01b2066406f81930085006600c90d680db2b742f7804a80b7002c017c03d0c11001e017800b004a001c30484150e764aec20980c91a8e047a003c0250826001c1d68415005e002c87f800d017601b2003c007004a1054017803b8016027a003c025082a1cec9918413005e002c003813f1e423d740db85e11d26165c0798f3521da291c7a54025805e002c8bf805b004a0e3499c965506dd009639c805b219e00bc012800b0666) (ReplayFast.packedGroup 5 0x324007800528fa0e340a18b671c1e0074776400d801e0014a3e838d0286008c1cb8199001a00440e481710262041400e8f811d863d2c04381830fda1f846c590630aa601aa008c00d0046006c007800528fa0e340a181d900225184066400d801e008c00d8005071a050c14181d5039e004400e85f728fa3e047a58faf297e39b43c980f0800b0f9c007838d0286008c062800d003610445218005039e000c00e801f0d563ebc010870d18ca15e40224005801a008c002800f071a050c1cb8283004a009c0ec8029002600747c040138bee008c007838d028600743048faf00923c540094029801e0e340a1801d1d85009e0cc81cd0052009c73e8ec31d1218144be8ebc80533c5c76e8f810c0a25f47bd40278c0e021c7818f4b0212060c3f687e111ae15242a9955520c5009600d8199072e019c03a8f811e063b0c084808703061fbc3e587c11a9239b401281cd2006522c20e90c3005600ca012cec31f0207647d785fd0062418c738905c801b0324002800f018a0f9c1c681430046001c006801d008e000c27c81e3275d00362f3813d00dd001600281d5002900160078091071a050c0118005003607240e98ed7001a004603380750bf63eba006c4111486008c00780c5071a050c14185f7003a3ebc7818ec300220ce407388b11fba1fd492b91c91fea0afc006829b008239b2002c005003a0092002c0c9001e02441c6814303ea2d9c04d800500fe00f2012c0c9001e0e340a18023002a00dc76181bd1e95008e00e800f071a050c8334021873201ca00fcb092dda011a00ac3ad0eae2f3c01c400f803a0f5c00780bf002a25a4b2f8171137500561eb808f001f0f5c190800f01a609cc8878f3500f62cd414e8015261600b40148066802b088c3ab841105be03247798cc10b0e03b2007c3d7000609cc8878f350eae003400282d9082203245e7809b01d9002e00e81430b19002617f8009241217d447a4007803a45fc521801d0036003c0058015056e0324003878b003e07d452d811e803f45a46e4804e8017000c00a82b7000e1d5c1cb80570016037c0118021065a070c4dc83210e2e01f4050828307ae3cd403d801118e631b498281912272020401288470f8202a41bd8e5f1caa43fc00f402580120f52010c023000e002c15b805701be0e3401280211d8602f40284025804a0f9c001814323fa0312011c0570191005615b800723c207a4013802500460054064802f023e3724076402f8ac200dc4dc838d028613e2013c2b700ce07a48f080070eae0e5c03e8273004e185c5ef83d71e6a05040264027819207d40a1838d171d006e03b802e802b008c304400b8016))) (q (ReplayFast.packedGroup 3 0xe34006801700220bec06b8014801b003c002838d0286003400c801f85f6007482840198046002c00d8005001e0e34b8380158bae17a400e80138c12163c2c8830716d90036011800b0036003c002838d028609cc3ab81c707821bb437a870117ba004417d80d70bae17a499e91770aee1814207947b1299002e002800f004600340058143071a03240df80c2801b09cc011800f02860e34002800d0192005c00881b9035a00647b14011801e0014005400d8192003400880131e4e3aea009c1c1035a3a82008c2091a2a4a72006c0cb038206fc7444005801e0e340a1800528fa00340648011179600540cd4011801a) (q (ReplayFast.packedGroup 2 0x6c007800503320e340a1875705060adc4b6801d1d8627d47368011002a004c2eb4015870632f4184937c802706642f48549002607b40988f0304123d2c73d8603005500460078143000a003400e838d0016066415b82831d8627d4736827326522ffc14f839105d6094c834400d8046002c00d8005001e) (ReplayFast.packedGroup 1 0xc0058001000e001418585bb001a28fc0048af6801b0a242dc8078800b0014000400b8002001c02380a7000b00140078143071a007c00680230016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38448 : (runProg 6 (evenMask 217) (s38448,get4 s38448 0) p38448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h27 h32 h46 h52 h64 h78 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38448 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7617 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u27 Z1566 27),(R Z5291 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2497 104),Z6497,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨Z175,Z3725,(R Z7789 u52 52),Z175⟩,⟨Z1070,(R (R Z4819 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1813,(R Z5582 u120 120),Z1813,Z1813⟩,⟨(R u117 Z2750 117),(R Z6900 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3884,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u32 Z1200 32),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5812 u120 120),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u121 Z2944 121),(R Z7126 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4250,Z618,Z618⟩,⟨(R u27 Z1398 27),(R Z5084 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2254,Z6185,Z2254,Z2254⟩,⟨Z3244,(R Z7352 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7650 u52 52),(R u65 Z28 65)⟩,⟨(R Z914 u114 114),(R (R Z4750 u14 14) u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5339,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2582 u52 52),Z6549,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z228,Z3763,Z228,Z228⟩,⟨Z1117,(R (R Z4849 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5713 u120 120),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2789 117),Z6935,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,(R (R Z4010 u14 14) u78 78),Z440,Z440⟩,⟨(R u121 Z1268 121),Z4967,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R (R Z5860 u114 114) u124 124),Z2140,Z2140⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7187 u64 64),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z709,Z4414,Z709,Z709⟩,⟨Z1470,Z5146,Z1470,Z1470⟩,⟨(R Z2294 u124 124),(R Z6282 u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3319,(R Z7431 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3595,Z7688,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4768 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1666 1),(R Z5396 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z6685 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z303,Z3823,Z303,Z303⟩,⟨Z1137,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1137,Z1137⟩,⟨(R u46 Z1942 46),(R Z5748 u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2847 117),(R Z6990 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,(R (R Z4042 u14 14) u78 78),Z515,Z515⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨(R Z2185 u110 110),Z5986,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3073 u52 52) u64 64),Z7239,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z725,Z4556,Z725,Z725⟩,⟨Z1499,(R Z5182 u114 114),Z1499,Z1499⟩,⟨(R u46 Z2362 46),Z6361,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3376,(R Z7467 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R Z7725 u52 52),(R u4 Z158 4)⟩,⟨Z1023,(R (R Z4788 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1760,(R Z5534 u109 109),Z1760,Z1760⟩,⟨(R u53 Z2732 53),Z6818,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,⟨Z1165,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1165,Z1165⟩,⟨(R u104 Z2009 104),(R Z5786 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 Z2928 57),Z7070,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4174 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R Z5052 u120 120),Z1338,Z1338⟩,⟨Z2219,Z6058,Z2219,Z2219⟩,⟨Z3195,Z7295,Z3195,Z3195⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4634 u109 109) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5260 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2414,Z6454,Z2414,Z2414⟩,⟨Z3425,(R Z7537 u52 52),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7633,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4737 u14 14) u78 78),Z859,Z859⟩,⟨(R u27 Z1570 27),Z5305,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6521 u111 111),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u1 Z192 1),Z3732,(R (R Z7816 u64 64) u111 111),(R u1 Z192 1)⟩,⟨Z1093,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1817,Z5586,Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z6906,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3976 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1211,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R Z7144 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4278,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1407 32),(R Z5111 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2269,Z6206,Z2269,Z2269⟩,⟨Z3259,(R Z7369 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z7658 u52 52),(R u65 Z32 65)⟩,⟨(R u27 Z926 27),(R (R Z4756 u14 14) u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u32 Z1611 32),(R Z5369 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2635 u52 52),(R Z6565 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z253 u14 14),Z3780,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1122,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1122,Z1122⟩,⟨(R u53 Z1874 53),(R Z5721 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),(R Z6944 u52 52),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z464,(R (R (R Z4018 u14 14) u78 78) u109 109),Z464,Z464⟩,⟨(R u121 Z1280 121),Z5002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),(R Z5867 u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3002 57),Z7193,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z713,(R Z4482 u109 109),Z713,Z713⟩,⟨Z1474,(R Z5154 u124 124),Z1474,Z1474⟩,⟨(R u46 Z2302 46),Z6298,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3337,Z7435,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,(R Z7696 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4774 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R Z5407 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2715 u114 114) u120 120),(R (R Z6706 u64 64) u111 111),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z310,Z3829,Z310,Z310⟩,⟨Z1148,(R (R Z4869 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u104 Z1962 104),(R Z5757 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7006 u111 111),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4047 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1322,Z5028,Z1322,Z1322⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z7246 u52 52),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨Z734,(R Z4574 u120 120),Z734,Z734⟩,⟨(R u32 Z1504 32),(R Z5190 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2402,Z6402,Z2402,Z2402⟩,⟨Z3385,(R (R Z7486 u52 52) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R (R Z7732 u52 52) u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1039 53),(R (R Z4792 u14 14) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1764 u114 114),(R Z5547 u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2737 117),Z6831,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1175,Z1175⟩,⟨(R u104 Z2057 104),(R Z5794 u109 109),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2932 121),(R Z7081 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4188,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1346 27),Z5061,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2230,(R Z6090 u111 111),Z2230,Z2230⟩,⟨Z3206,(R Z7304 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u32 Z778 32),(R Z4662 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5268,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2418,Z6458,Z2418,Z2418⟩,⟨Z3441,Z7569,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,(R Z7640 u111 111),(R u1 Z16 1)⟩,⟨Z885,(R (R Z4742 u14 14) u78 78),Z885,Z885⟩,⟨Z1593,(R Z5311 u124 124),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3738,(R (R Z7832 u52 52) u64 64),(R u65 Z207 65)⟩,⟨Z1104,(R (R Z4840 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1833 4),(R Z5672 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z6915 u52 52),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3984 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z4919,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),(R (R Z5834 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2952 57),(R (R Z7172 u52 52) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4302 u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5131,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2275,Z6234,Z2275,Z2275⟩,⟨Z3293,(R (R Z7397 u52 52) u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z7668,(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R (R (R Z4760 u14 14) u78 78) u109 109),Z950,Z950⟩,⟨(R u32 Z1618 32),(R Z5378 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2648,(R Z6622 u52 52),Z2648,Z2648⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1126,(R (R Z4857 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u53 Z1887 53),(R (R Z5728 u109 109) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),Z6972,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1294,Z5010,Z1294,Z1294⟩,⟨Z2166,Z5954,Z2166,Z2166⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7201 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z717,Z4506,Z717,Z717⟩,⟨Z1479,(R Z5161 u120 120),Z1479,Z1479⟩,⟨(R u46 Z2349 46),Z6310,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3352,Z7448,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3617,(R Z7704 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,(R Z5415 u124 124),Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z6716,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z321,Z3835,Z321,Z321⟩,⟨Z1154,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1154,Z1154⟩,⟨Z1977,(R Z5766 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R (R Z7034 u52 52) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4114,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1328,(R Z5034 u109 109),Z1328,Z1328⟩,⟨Z2195,(R Z6026 u64 64),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7260,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z742,Z4586,Z742,Z742⟩,⟨(R u32 Z1513 32),Z5225,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2406,Z6414,Z2406,Z2406⟩,⟨Z3412,Z7502,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3680,(R Z7760 u111 111),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R Z6854 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1179,Z1179⟩,⟨(R u104 Z2065 104),(R Z5802 u114 114),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u121 Z2936 121),Z7108,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4210,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1353 27),Z5066,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2238 u111 111),Z6122,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,Z7333,Z3211,Z3211⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4686 u114 114),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5277 u109 109),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2423,Z6474,Z2423,Z2423⟩,⟨Z3460,Z7579,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7644,(R u65 Z21 65)⟩,⟨Z892,(R (R Z4746 u14 14) u78 78),Z892,Z892⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5332 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6534,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3750,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1113,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1113,Z1113⟩,⟨(R u68 Z1854 68),(R (R Z5695 u114 114) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z6923,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3996 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z4938,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u109 109),Z5845,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2956 57),Z7179,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,(R Z4390 u109 109),Z705,Z705⟩,⟨Z1453,Z5137,Z1453,Z1453⟩,⟨Z2290,Z6250,Z2290,Z2290⟩,⟨(R (R Z3314 u96 96) u120 120),Z7423,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,(R Z7681 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5391 u109 109) u114 114),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2659,(R Z6646 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R Z280 u78 78),Z3801,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1130,(R (R Z4861 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 Z1909 117),Z5737,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R Z6981 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4034 u14 14) u78 78) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1305,Z5014,Z1305,Z1305⟩,⟨Z2178,Z5970,Z2178,Z2178⟩,⟨(R u121 Z3036 121),Z7229,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z721,(R Z4530 u114 114),Z721,Z721⟩,⟨Z1495,(R (R Z5169 u109 109) u124 124),Z1495,Z1495⟩,⟨(R u46 Z2354 46),(R Z6342 u52 52),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3359,Z7456,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7713,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R (R Z4782 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1735,(R Z5526 u114 114),Z1735,Z1735⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,⟨Z1160,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1160,Z1160⟩,⟨(R Z2001 u40 40),(R Z5779 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2920 57),Z7042,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4150,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,(R (R Z5043 u114 114) u120 120),Z1334,Z1334⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨Z3158,(R Z7286 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z753 u111 111),(R Z4606 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1533,Z5233,Z1533,Z1533⟩,⟨Z2410,Z6449,Z2410,Z2410⟩,⟨Z3418,Z7514,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3716,(R (R Z7768 u52 52) u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R Z4815 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1802,(R Z5568 u120 120),Z1802,Z1802⟩,⟨(R u117 Z2745 117),Z6886,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1184 32),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z2078 104),(R Z5807 u120 120),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2940 121),Z7118,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4238 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1366 27),Z5072,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2242,(R Z6162 u52 52),Z2242,Z2242⟩,⟨(R Z3233 u64 64),Z7344,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z809 u96 96),(R Z4714 u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1562 32),Z5283,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2455 46),(R Z6490 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3472,(R Z7596 u64 64),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7626 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R Z4733 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1567,(R Z5294 u120 120),Z1567,Z1567⟩,⟨(R u104 Z2498 104),Z6498,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u1 Z176 1),Z3726,(R Z7790 u64 64),(R u1 Z176 1)⟩,⟨Z1076,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1076,Z1076⟩,⟨Z1814,(R Z5583 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2751 117),Z6901,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3885,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u32 Z1202 32),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,(R Z5813 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R Z7127 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4258,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5085 u124 124),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2258,Z6186,Z2258,Z2258⟩,⟨Z3246,(R Z7361 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7651 u64 64),(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R (R Z4751 u14 14) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u32 Z1607 32),(R Z5357 u114 114),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2585,(R Z6557 u111 111),Z2585,Z2585⟩⟩,⟨⟨(R Z249 u14 14),Z3775,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1118,(R (R Z4850 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5715,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2806,Z6936,Z2806,Z2806⟩⟩,⟨⟨Z456,(R (R Z4011 u14 14) u78 78),Z456,Z456⟩,⟨(R u121 Z1270 121),(R Z4973 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2143 46),(R (R Z5861 u114 114) u124 124),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2999,Z7190,Z2999,Z2999⟩⟩,⟨⟨Z710,Z4418,Z710,Z710⟩,⟨Z1471,Z5148,Z1471,Z1471⟩,⟨(R u46 Z2296 46),(R Z6286 u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3323,(R Z7432 u52 52),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3596,Z7689,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4770 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),(R Z5399 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6686 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z304,Z3826,Z304,Z304⟩,⟨Z1139,(R (R Z4866 u14 14) u78 78),Z1139,Z1139⟩,⟨(R Z1947 u40 40),(R Z5750 u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2848 117),(R Z6991 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z523,(R (R Z4044 u14 14) u78 78),Z523,Z523⟩,⟨Z1317,(R Z5025 u120 120),Z1317,Z1317⟩,⟨Z2186,Z5989,Z2186,Z2186⟩,⟨(R (R Z3074 u52 52) u64 64),Z7241,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z729,(R Z4558 u109 109),Z729,Z729⟩,⟨Z1500,(R Z5183 u120 120),Z1500,Z1500⟩,⟨(R u46 Z2365 46),Z6362,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3378,(R Z7473 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7726 u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R (R Z4789 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1761 u114 114),Z5540,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2734 53),Z6819,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1166,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1166,Z1166⟩,⟨(R u104 Z2010 104),(R Z5787 u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2929 57),Z7071,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4178 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R Z5053 u120 120),Z1339,Z1339⟩,⟨Z2223,Z6061,Z2223,Z2223⟩,⟨Z3197,Z7296,Z3197,Z3197⟩⟩,⟨⟨Z758,(R (R Z4636 u109 109) u120 120),Z758,Z758⟩,⟨(R (R Z1550 u78 78) u96 96),Z5261,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2415,Z6455,Z2415,Z2415⟩,⟨Z3427,(R (R Z7566 u52 52) u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,Z7634,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4739 u14 14) u78 78),Z864,Z864⟩,⟨(R u27 Z1571 27),(R Z5308 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2507,(R Z6522 u111 111),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z193 1),Z3733,(R (R Z7817 u52 52) u64 64),(R u1 Z193 1)⟩,⟨Z1098,(R (R Z4824 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1818,(R Z5655 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z6907,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3978 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R (R Z4903 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2100 57),(R (R Z5827 u109 109) u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2949 57),(R Z7150 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z637,(R Z4282 u109 109),Z637,Z637⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5112 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2270,Z6214,Z2270,Z2270⟩,⟨(R Z3260 u111 111),(R Z7389 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R Z7659 u64 64),(R u65 Z33 65)⟩,⟨(R u27 Z928 27),(R (R Z4757 u14 14) u78 78),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u32 Z1612 32),(R Z5370 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R Z6568 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R Z254 u14 14),Z3783,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1123,(R (R Z4854 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z5723,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),(R Z6945 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4020 u14 14) u78 78) u109 109),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1282 u91 91),Z5003,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2151,Z5903,Z2151,Z2151⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7197,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z714,(R Z4490 u114 114),Z714,Z714⟩,⟨Z1475,Z5156,Z1475,Z1475⟩,⟨(R u46 Z2304 46),Z6302,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3339,(R Z7441 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3614,Z7700,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4775 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),(R Z5408 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z6708 u64 64) u111 111),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z311,Z3830,Z311,Z311⟩,⟨Z1150,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1150,Z1150⟩,⟨(R u104 Z1963 104),Z5759,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7007 u52 52),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4048 u14 14) u78 78),Z541,Z541⟩,⟨Z1325,(R Z5029 u109 109),Z1325,Z1325⟩,⟨Z2190,Z6010,Z2190,Z2190⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z736,(R Z4576 u120 120),Z736,Z736⟩,⟨Z1505,(R Z5191 u124 124),Z1505,Z1505⟩,⟨Z2403,Z6406,Z2403,Z2403⟩,⟨Z3386,(R (R Z7487 u64 64) u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,(R Z7740 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1765,(R Z5548 u124 124),Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z6837 u52 52),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1176,Z1176⟩,⟨(R u104 Z2058 104),(R Z5795 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2933 121),Z7084,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4190,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1347 27),Z5063,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2235,(R Z6094 u52 52),Z2235,Z2235⟩,⟨(R Z3207 u110 110),(R Z7305 u52 52),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z780 u14 14),Z4666,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u32 Z1555 32),(R Z5273 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2419,Z6459,Z2419,Z2419⟩,⟨Z3443,(R Z7575 u111 111),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,(R Z7641 u52 52),(R u1 Z17 1)⟩,⟨Z887,(R (R (R Z4743 u14 14) u78 78) u109 109),Z887,Z887⟩,⟨Z1594,Z5312,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6531 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R (R Z7847 u64 64) u111 111),(R u65 Z208 65)⟩,⟨Z1105,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1105,Z1105⟩,⟨(R u68 Z1848 68),Z5678,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z6916 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3986 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z4920,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5835 u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2953 57),Z7173,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4306,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5134 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2279,Z6238,Z2279,Z2279⟩,⟨(R (R Z3311 u120 120) u124 124),Z7399,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R Z7672 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R (R Z4761 u14 14) u78 78),Z956,Z956⟩,⟨(R u32 Z1620 32),Z5381,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2649,(R Z6626 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1127,(R (R Z4858 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u117 Z1900 117),(R Z5730 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),Z6973,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1299,Z5011,Z1299,Z1299⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨(R u57 Z3013 57),(R Z7226 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z718,Z4510,Z718,Z718⟩,⟨Z1481,(R Z5162 u124 124),Z1481,Z1481⟩,⟨(R u46 Z2350 46),Z6322,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3353,(R Z7450 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3619,Z7707,(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),(R (R Z4779 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1724,(R Z5416 u124 124),Z1724,Z1724⟩,⟨(R u53 Z2722 53),Z6719,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z322,Z3837,Z322,Z322⟩,⟨Z1155,(R (R Z4874 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1995,(R Z5768 u114 114),Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,⟨Z1329,(R Z5035 u109 109),Z1329,Z1329⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7262 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z743,(R Z4590 u109 109),Z743,Z743⟩,⟨(R u32 Z1515 32),(R Z5227 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2407,Z6422,Z2407,Z2407⟩,⟨Z3413,(R Z7510 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3683,(R Z7761 u52 52),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z4797 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R Z5559 u109 109),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1180,Z1180⟩,⟨(R u104 Z2067 104),(R (R Z5803 u114 114) u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2937 121),Z7109,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4214,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1358 27),(R Z5069 u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨Z3230,(R Z7340 u111 111),Z3230,Z3230⟩⟩,⟨⟨(R Z806 u78 78),(R Z4690 u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u32 (R u27 Z1559 27) 32),Z5278,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2424,(R Z6481 u111 111),Z2424,Z2424⟩,⟨Z3469,(R Z7586 u52 52),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7645,(R u65 Z22 65)⟩,⟨Z895,(R (R (R Z4747 u14 14) u78 78) u120 120),Z895,Z895⟩,⟨(R (R Z1601 u91 91) u96 96),Z5333,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2579,Z6537,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z218 65),Z3753,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1114,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1114,Z1114⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5696 u114 114),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2763 53),(R Z6929 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4004 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4948 u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2136,(R Z5848 u120 120),Z2136,Z2136⟩,⟨(R u121 Z2978 121),Z7183,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z706,(R Z4398 u114 114),Z706,Z706⟩,⟨Z1459,Z5138,Z1459,Z1459⟩,⟨(R Z2291 u124 124),Z6253,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7424,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,(R (R Z7685 u52 52) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5393 u109 109) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2660,(R Z6677 u111 111),Z2660,Z2660⟩⟩,⟨⟨Z281,Z3803,Z281,Z281⟩,⟨Z1132,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1132,Z1132⟩,⟨(R u117 Z1913 117),(R (R Z5739 u114 114) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z6983,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R (R Z4036 u14 14) u78 78) u120 120),Z493,Z493⟩,⟨Z1310,(R Z5017 u120 120),Z1310,Z1310⟩,⟨Z2182,Z5974,Z2182,Z2182⟩,⟨(R u121 Z3037 121),(R Z7235 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z722,(R Z4538 u120 120),Z722,Z722⟩,⟨Z1496,(R Z5170 u109 109),Z1496,Z1496⟩,⟨(R u46 Z2356 46),(R Z6346 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3372,(R Z7458 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R Z7715 u111 111),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R (R Z4783 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1736,(R Z5528 u120 120),Z1736,Z1736⟩,⟨(R u53 Z2728 53),(R Z6791 u52 52),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,Z3858,Z329,Z329⟩,⟨Z1161,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1161,Z1161⟩,⟨Z2003,Z5781,Z2003,Z2003⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4158 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R Z5045 u114 114),Z1335,Z1335⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨(R u46 Z3177 46),(R (R Z7290 u52 52) u111 111),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4610 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1535,Z5234,Z1535,Z1535⟩,⟨Z2411,Z6450,Z2411,Z2411⟩,⟨Z3420,(R Z7520 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3719,(R Z7779 u111 111),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R (R Z4816 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1803,Z5570,Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z6889,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1186,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1186,Z1186⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5808 u124 124),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u121 Z2941 121),Z7120,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4242 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1367 27),Z5074,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2243,(R Z6166 u64 64),Z2243,Z2243⟩,⟨(R Z3234 u64 64),Z7348,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4718 u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1563 32),(R Z5287 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2458 46),(R Z6492 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3488,(R Z7602 u111 111),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R (R Z7631 u64 64) u111 111),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R Z4734 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1568,Z5296,Z1568,Z1568⟩,⟨Z2499,Z6506,Z2499,Z2499⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R (R Z7795 u64 64) u111 111),(R u1 Z180 1)⟩,⟨Z1081,(R (R Z4821 u14 14) u78 78),Z1081,Z1081⟩,⟨Z1815,(R Z5584 u124 124),Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z6902,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨Z1205,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R Z5821 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R Z7135 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R Z621 u14 14),Z4266,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z5103,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2264,Z6193,Z2264,Z2264⟩,⟨Z3255,Z7365,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7655,(R u65 Z30 65)⟩,⟨(R Z916 u114 114),(R (R Z4752 u14 14) u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u32 Z1608 32),(R Z5359 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2613,(R Z6561 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R Z250 u14 14),Z3776,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1119,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R Z5717 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z6937,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4012 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z4977,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,(R Z5864 u120 120),Z2145,Z2145⟩,⟨(R u57 Z3000 57),Z7191,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z711,Z4478,Z711,Z711⟩,⟨Z1472,Z5150,Z1472,Z1472⟩,⟨(R u46 Z2297 46),(R Z6292 u64 64),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3325,(R Z7433 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3601,(R Z7694 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4772 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),Z5401,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z6702 u52 52) u111 111),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z306,Z3827,Z306,Z306⟩,⟨Z1141,(R (R Z4867 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u104 Z1951 104),(R Z5753 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2857 u120 120),(R Z6998 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z526,(R (R Z4045 u14 14) u78 78),Z526,Z526⟩,⟨Z1319,(R Z5026 u124 124),Z1319,Z1319⟩,⟨(R Z2187 u110 110),Z5994,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3075 u64 64),Z7243,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z732,Z4562,Z732,Z732⟩,⟨(R u32 Z1501 32),(R Z5184 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6374,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3382,(R Z7480 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,(R (R Z7730 u52 52) u111 111),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R (R Z4790 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1762 u114 114),(R Z5543 u109 109),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2735 53),(R Z6827 u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3863,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1169,Z1169⟩,⟨(R u104 Z2013 104),(R Z5789 u109 109),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2930 121),(R Z7079 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4182,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R Z5055 u124 124),Z1340,Z1340⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨Z3199,Z7298,Z3199,Z3199⟩⟩,⟨⟨(R u32 Z766 32),(R (R Z4638 u109 109) u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5263,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2416,Z6456,Z2416,Z2416⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7635,(R u1 Z14 1)⟩,⟨Z873,(R (R Z4740 u14 14) u78 78),Z873,Z873⟩,⟨(R u27 Z1572 27),(R Z5309 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6526 u52 52),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3735,(R Z7826 u64 64),(R u65 Z202 65)⟩,⟨Z1100,(R (R Z4825 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1822 4),Z5661,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z6908,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3980 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z4904,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),(R Z5830 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2950 57),(R Z7164 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z639,(R Z4290 u114 114),Z639,Z639⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5114,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2272,(R Z6222 u111 111),Z2272,Z2272⟩,⟨(R Z3261 u111 111),(R (R Z7395 u52 52) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R Z7665 u52 52),(R u65 Z34 65)⟩,⟨(R u27 Z935 27),(R (R Z4758 u14 14) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u32 Z1614 32),Z5373,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R Z6594 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z264,Z3784,Z264,Z264⟩,⟨Z1124,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1124,Z1124⟩,⟨(R u53 Z1883 53),Z5724,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z476,(R (R Z4022 u14 14) u78 78),Z476,Z476⟩,⟨Z1288,(R Z5004 u109 109),Z1288,Z1288⟩,⟨(R u46 Z2154 46),Z5914,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3010 57),(R Z7199 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z715,(R Z4498 u120 120),Z715,Z715⟩,⟨Z1476,(R Z5157 u109 109),Z1476,Z1476⟩,⟨Z2310,Z6306,Z2310,Z2310⟩,⟨Z3341,(R Z7442 u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3615,(R Z7702 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1703 65),Z5410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z6710 u52 52) u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z315,Z3832,Z315,Z315⟩,⟨Z1151,(R (R Z4871 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u104 Z1966 104),(R Z5761 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2884 u40 40) u52 52) u64 64),(R Z7008 u64 64),(R (R (R Z2884 u40 40) u52 52) u64 64),(R (R (R Z2884 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4082,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1326,(R (R Z5030 u109 109) u114 114),Z1326,Z1326⟩,⟨Z2193,(R Z6018 u111 111),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7254 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z737,(R Z4578 u124 124),Z737,Z737⟩,⟨Z1509,(R Z5204 u120 120),Z1509,Z1509⟩,⟨Z2404,Z6409,Z2404,Z2404⟩,⟨Z3388,(R (R Z7488 u52 52) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R Z7747 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R Z4794 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1771,(R Z5551 u109 109),Z1771,Z1771⟩,⟨(R u117 Z2739 117),(R Z6838 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R (R Z4887 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u104 Z2060 104),(R Z5798 u120 120),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u121 Z2934 121),(R Z7093 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4198,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1349 27),Z5064,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2236 u111 111),(R Z6098 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3208 u110 110),(R Z7306 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z791,(R (R Z4678 u114 114) u120 120),Z791,Z791⟩,⟨(R u32 Z1556 32),(R Z5274 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2420,Z6462,Z2420,Z2420⟩,⟨Z3445,(R Z7576 u52 52),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7642 u64 64),(R u1 Z18 1)⟩,⟨Z888,(R (R Z4744 u14 14) u78 78),Z888,Z888⟩,⟨Z1595,Z5328,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6532 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R (R Z7848 u52 52) u64 64),(R u65 Z212 65)⟩,⟨Z1107,(R (R Z4842 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5682 u109 109),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2760 53),Z6917,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3988 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z4935,Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5837 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z7176,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4310,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5135 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2281,Z6242,Z2281,Z2281⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7409 u52 52),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,(R Z7679 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),(R (R (R Z4762 u14 14) u78 78) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1623 32),(R Z5386 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2656,Z6634,Z2656,Z2656⟩⟩,⟨⟨Z277,Z3791,Z277,Z277⟩,⟨Z1128,(R (R Z4859 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R Z5731 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z6979 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z490,(R (R Z4029 u14 14) u78 78),Z490,Z490⟩,⟨Z1300,Z5012,Z1300,Z1300⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7227,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z719,Z4518,Z719,Z719⟩,⟨Z1485,(R Z5165 u109 109),Z1485,Z1485⟩,⟨(R u46 Z2351 46),Z6330,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3355,(R Z7451 u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R Z7710 u52 52),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1729,Z5417,Z1729,Z1729⟩,⟨(R u53 Z2723 53),(R Z6730 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z323,Z3839,Z323,Z323⟩,⟨Z1157,(R (R Z4875 u14 14) u78 78),Z1157,Z1157⟩,⟨(R Z1998 u40 40),(R Z5770 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2917 57),(R (R Z7036 u52 52) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4126,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,(R Z5036 u114 114),Z1330,Z1330⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7264 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z745,(R Z4598 u114 114),Z745,Z745⟩,⟨(R Z1525 u14 14),(R Z5231 u120 120),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2408,(R Z6438 u111 111),Z2408,Z2408⟩,⟨Z3415,(R Z7511 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,(R Z7762 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R (R Z4798 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,(R (R Z5562 u109 109) u120 120),Z1790,Z1790⟩,⟨(R u117 Z2743 117),(R (R Z6883 u52 52) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1181,Z1181⟩,⟨(R u104 Z2071 104),(R (R Z5804 u114 114) u124 124),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2938 121),(R Z7115 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1363 27),(R Z5070 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2240 u111 111),Z6129,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3231,(R Z7342 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4692 u114 114),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5281 u120 120),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2426,(R Z6482 u111 111),Z2426,Z2426⟩,⟨Z3470,(R Z7587 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7647,(R u65 Z24 65)⟩,⟨Z901,(R (R (R Z4748 u14 14) u78 78) u124 124),Z901,Z901⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5334 u114 114),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2580,Z6541,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1115,(R (R Z4847 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u68 Z1859 68),Z5700,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),(R Z6931 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4008 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z4949 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2137 46),(R (R Z5853 u114 114) u120 120),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2979 121),(R Z7185 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,(R Z4406 u120 120),Z707,Z707⟩,⟨Z1464,(R Z5140 u109 109),Z1464,Z1464⟩,⟨(R Z2292 u124 124),Z6254,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7425,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4766 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5394 u109 109) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2661,(R Z6678 u111 111),Z2661,Z2661⟩⟩,⟨⟨Z301,Z3806,Z301,Z301⟩,⟨Z1134,(R (R Z4863 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1924,(R Z5743 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2845 117),Z6987,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u27 Z505 27),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u27 Z505 27),(R u27 Z505 27)⟩,⟨Z1311,(R Z5018 u124 124),Z1311,Z1311⟩,⟨(R Z2183 u110 110),Z5978,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3039 121),(R Z7237 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z723,Z4550,Z723,Z723⟩,⟨Z1497,(R Z5171 u109 109),Z1497,Z1497⟩,⟨(R u46 Z2359 46),(R Z6348 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3373,(R Z7460 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3637,(R Z7717 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R (R Z4785 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1743,Z5530,Z1743,Z1743⟩,⟨(R u53 Z2729 53),(R Z6792 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨Z1163,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1163,Z1163⟩,⟨(R u104 Z2004 104),(R (R Z5783 u120 120) u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2922 57),Z7057,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4166 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R Z5046 u114 114),Z1336,Z1336⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨(R u46 Z3178 46),(R (R Z7291 u64 64) u111 111),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z755 u111 111),Z4618,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1544,(R Z5254 u120 120),Z1544,Z1544⟩,⟨Z2412,Z6451,Z2412,Z2412⟩,⟨Z3422,(R Z7521 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3721,(R Z7781 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1805,(R Z5575 u114 114),Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6890,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3882,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u32 Z1191 32),(R (R Z4896 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5809,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u121 Z2942 121),Z7123,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4244 u124 124),Z599,Z599⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨Z2245,Z6170,Z2245,Z2245⟩,⟨(R Z3235 u64 64),(R Z7350 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4722 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u27 Z1564 27),(R (R Z5288 u109 109) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2461,Z6493,Z2461,Z2461⟩,⟨Z3489,(R Z7603 u52 52),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R (R Z7632 u52 52) u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4735 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1569,(R Z5302 u114 114),Z1569,Z1569⟩,⟨(R u104 Z2500 104),Z6514,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R Z7810 u52 52),(R u1 Z186 1)⟩,⟨Z1088,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1088,Z1088⟩,⟨Z1816,(R Z5585 u124 124),Z1816,Z1816⟩,⟨Z2753,Z6905,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3974 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1209,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R Z5822 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7136 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z622 u14 14),Z4274,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1405 32),Z5105,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2267,Z6194,Z2267,Z2267⟩,⟨(R Z3258 u111 111),(R Z7367 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7657 u111 111),(R u65 Z31 65)⟩,⟨Z917,(R (R Z4754 u14 14) u78 78),Z917,Z917⟩,⟨(R u32 Z1609 32),(R Z5365 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2634 u52 52),(R Z6562 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z251,Z3778,Z251,Z251⟩,⟨Z1120,(R (R Z4852 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1871,Z5718,Z1871,Z1871⟩,⟨(R u53 Z2808 53),(R Z6943 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4016 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1279 121),Z4992,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),(R Z5866 u124 124),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3001 57),Z7192,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z712,Z4480,Z712,Z712⟩,⟨Z1473,(R Z5153 u120 120),Z1473,Z1473⟩,⟨(R u46 Z2299 46),Z6294,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3331,Z7434,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3602,(R Z7695 u52 52),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4773 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),(R (R Z5404 u114 114) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z6705 u64 64) u111 111),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z307,Z3828,Z307,Z307⟩,⟨Z1146,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1146,Z1146⟩,⟨(R u104 Z1954 104),Z5756,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2880 u40 40) u52 52) u64 64),(R Z7000 u64 64),(R (R (R Z2880 u40 40) u52 52) u64 64),(R (R (R Z2880 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4046 u14 14) u78 78),Z532,Z532⟩,⟨Z1320,Z5027,Z1320,Z1320⟩,⟨(R Z2188 u110 110),Z5998,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3077 u52 52) u64 64),(R Z7245 u111 111),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨Z733,(R Z4566 u114 114),Z733,Z733⟩,⟨(R u32 Z1502 32),(R Z5188 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z6394 u52 52),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3384,(R Z7482 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,(R (R Z7731 u64 64) u111 111),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1763 u114 114),(R Z5545 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2736 53),(R Z6828 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3864,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,(R (R Z4884 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z2029 u111 111),(R (R Z5792 u109 109) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2931 121),(R Z7080 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4186,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1343 27),Z5056,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2225,Z6066,Z2225,Z2225⟩,⟨(R Z3205 u110 110),Z7302,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4646 u109 109),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2417,Z6457,Z2417,Z2417⟩,⟨Z3430,Z7568,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,Z7638,(R u1 Z15 1)⟩,⟨Z882,(R (R Z4741 u14 14) u78 78),Z882,Z882⟩,⟨Z1573,(R Z5310 u124 124),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6529 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3737,(R (R Z7831 u64 64) u111 111),(R u65 Z206 65)⟩,⟨Z1103,(R (R Z4839 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1827 4),Z5663,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R Z6914 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3982 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z4911,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2112 121),(R (R Z5833 u109 109) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2951 57),(R Z7165 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4298 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5130 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2273,(R Z6226 u52 52),Z2273,Z2273⟩,⟨(R Z3263 u111 111),(R (R Z7396 u64 64) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3572,(R Z7666 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R (R Z4759 u14 14) u78 78),Z940,Z940⟩,⟨(R u32 Z1617 32),Z5375,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2647,(R Z6600 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z270,Z3786,Z270,Z270⟩,⟨Z1125,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1125,Z1125⟩,⟨(R u53 Z1885 53),(R Z5725 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z6971,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z482,(R (R Z4024 u14 14) u78 78),Z482,Z482⟩,⟨Z1290,Z5005,Z1290,Z1290⟩,⟨Z2164,(R Z5947 u52 52),Z2164,Z2164⟩,⟨(R u57 Z3011 57),(R Z7200 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z716,(R Z4502 u124 124),Z716,Z716⟩,⟨Z1478,Z5158,Z1478,Z1478⟩,⟨Z2321,Z6309,Z2321,Z2321⟩,⟨Z3351,(R Z7443 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3616,(R Z7703 u52 52),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R (R Z4777 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1706,(R Z5413 u120 120),Z1706,Z1706⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z6712 u52 52) u64 64),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z316,Z3833,Z316,Z316⟩,⟨Z1153,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1153,Z1153⟩,⟨(R Z1975 u110 110),(R (R Z5764 u109 109) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2885 u40 40) u52 52) u64 64),(R Z7021 u64 64),(R (R (R Z2885 u40 40) u52 52) u64 64),(R (R (R Z2885 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4110 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1327,(R (R Z5032 u109 109) u120 120),Z1327,Z1327⟩,⟨Z2194,(R Z6022 u52 52),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z739,Z4582,Z739,Z739⟩,⟨(R u32 Z1511 32),Z5207,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2405,Z6410,Z2405,Z2405⟩,⟨Z3390,Z7501,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,(R Z7753 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1782,(R Z5555 u120 120),Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z6847 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,(R (R Z4888 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u104 Z2061 104),Z5801,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2935 121),Z7107,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4206,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1352 27),(R Z5065 u109 109),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2237 u111 111),Z6110,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3209 u110 110),Z7332,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z793,(R (R Z4682 u114 114) u124 124),Z793,Z793⟩,⟨(R u32 Z1557 32),Z5275,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2421,Z6466,Z2421,Z2421⟩,⟨Z3446,(R Z7577 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7643,(R u65 Z20 65)⟩,⟨Z889,(R (R (R Z4745 u14 14) u78 78) u114 114),Z889,Z889⟩,⟨Z1599,Z5330,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6533,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3749,(R (R (R Z7852 u52 52) u64 64) u111 111),(R u65 Z213 65)⟩,⟨Z1110,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1110,Z1110⟩,⟨(R u68 Z1853 68),(R Z5686 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z6920,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3994 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4936,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2125 121),(R Z5841 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z7177,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4382,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨(R Z2289 u124 124),Z6246,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7422 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,(R Z7680 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R (R Z4763 u14 14) u78 78),Z966,Z966⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5390 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2658,(R Z6642 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3792,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1129,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1129,Z1129⟩,⟨(R u117 Z1907 117),(R Z5734 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),(R Z6980 u52 52),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4032 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1302,(R Z5013 u109 109),Z1302,Z1302⟩,⟨Z2177,Z5966,Z2177,Z2177⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7228,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z720,(R Z4522 u109 109),Z720,Z720⟩,⟨Z1487,(R (R Z5168 u109 109) u120 120),Z1487,Z1487⟩,⟨(R u46 Z2353 46),(R Z6338 u111 111),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3357,(R Z7452 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R Z7711 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1734,(R Z5524 u109 109),Z1734,Z1734⟩,⟨(R u53 Z2725 53),(R Z6763 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z327,Z3841,Z327,Z327⟩,⟨Z1158,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1158,Z1158⟩,⟨(R Z2000 u40 40),(R Z5777 u114 114),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2918 57),Z7038,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4134,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,Z5041,Z1331,Z1331⟩,⟨Z2200,Z6038,Z2200,Z2200⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7284 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z748,(R Z4600 u114 114),Z748,Z748⟩,⟨Z1531,(R Z5232 u124 124),Z1531,Z1531⟩,⟨Z2409,(R Z6442 u52 52),Z2409,Z2409⟩,⟨Z3417,Z7512,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3686,(R (R Z7767 u64 64) u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R Z4814 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1791,(R Z5564 u109 109),Z1791,Z1791⟩,⟨(R u117 Z2744 117),Z6885,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3879,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1182,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1182,Z1182⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5805 u114 114),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u121 Z2939 121),(R Z7117 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4234,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1364 27),Z5071,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2241 u111 111),Z6150,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3232 u64 64),Z7343,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4694 u120 120),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1561 32),(R Z5282 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2454,(R Z6486 u52 52),Z2454,Z2454⟩,⟨Z3471,(R Z7594 u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7649 u111 111),(R u65 Z25 65)⟩,⟨(R Z913 u114 114),(R (R Z4749 u14 14) u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1603 u96 96),Z5338,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2581 u52 52),Z6542,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z225,Z3757,Z225,Z225⟩,⟨Z1116,(R (R Z4848 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1860 68),Z5708,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2788 117),Z6934,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z436,(R (R Z4009 u14 14) u78 78),Z436,Z436⟩,⟨(R u57 Z1254 57),Z4951,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2138,(R Z5855 u114 114),Z2138,Z2138⟩,⟨(R u121 Z2982 121),(R Z7186 u52 52),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z708,(R Z4410 u124 124),Z708,Z708⟩,⟨Z1469,(R Z5144 u120 120),Z1469,Z1469⟩,⟨(R Z2293 u124 124),Z6266,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3594,(R (R Z7687 u52 52) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R Z4767 u14 14) u78 78),Z970,Z970⟩,⟨(R u1 Z1663 1),(R Z5395 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z6682 u52 52),Z2662,Z2662⟩⟩,⟨⟨Z302,Z3809,Z302,Z302⟩,⟨Z1135,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1135,Z1135⟩,⟨(R u46 Z1933 46),Z5745,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2846 117),(R Z6989 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u27 Z512 27),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1315,(R Z5021 u109 109),Z1315,Z1315⟩,⟨(R Z2184 u110 110),Z5982,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7238,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z724,Z4554,Z724,Z724⟩,⟨Z1498,(R Z5174 u120 120),Z1498,Z1498⟩,⟨(R u46 Z2360 46),Z6358,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3375,(R Z7466 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,(R Z7724 u111 111),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R (R Z4787 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1749,Z5532,Z1749,Z1749⟩,⟨(R u53 Z2731 53),(R Z6817 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1164,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1164,Z1164⟩,⟨(R u104 Z2007 104),(R Z5784 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2927 57),(R Z7065 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4173 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,Z5049,Z1337,Z1337⟩,⟨Z2215,Z6054,Z2215,Z2215⟩,⟨(R Z3180 u64 64),(R (R Z7292 u52 52) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4626 u109 109) u114 114),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5256,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2413,Z6453,Z2413,Z2413⟩,⟨Z3424,(R Z7530 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3722,(R Z7788 u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1808,(R Z5576 u114 114),Z1808,Z1808⟩,⟨(R u117 Z2749 117),(R Z6898 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1197 32),(R (R Z4897 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z5811 u120 120) u124 124),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u121 Z2943 121),(R Z7125 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z615,Z4246,Z615,Z615⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5080 u109 109),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2248,Z6174,Z2248,Z2248⟩,⟨Z3237,(R Z7351 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z840 65),(R Z4726 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u27 Z1565 27),(R Z5290 u109 109),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u46 Z2467 46),Z6494,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3491,(R Z7604 u64 64),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38448 ok38448)
