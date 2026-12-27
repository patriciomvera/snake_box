import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37550 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 7969840204539308245024) (lf 90117)) (node (lf 99517413499043) (lf 119857371365406) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 1022407285298987028) (lf 117111747322053) (lf 117111747322053)) (node (lf 893003) (lf 936831195394785294) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 3383707) (lf 1044949473900167206) (lf 1646761)) (node (lf 33538393350157) (lf 1135002771930923054) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 1022425978070679588) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 120956211380244) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 14765654078) (lf 1812111379)) (node (lf 12148170915) (lf 14630469686) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 14898978878) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884832075838) (lf 120956345597974) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 85232590831888008332066826) (lf 139646432886812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 14362116182) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766869) (lf 1044912086343434252) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457325) (lf 96761184387098) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1044949473497514016) (lf 1204359)) (node (lf 783718705347707014) (lf 810742496161595436) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 963880284776317062) (lf 1022408384944848918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 7969714093854136991758) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 229383) (lf 122057602351152) (lf 42334217805837)) (node (lf 103915460010125) (lf 11677728814) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 124808529756198) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859795) (lf 738671706910261268) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 138547391594596) (lf 1044953874765250648) (lf 117110136283283)) (node (lf 103915996995733) (lf 9298122885732774887482) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881943) (lf 14899871843) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 936839992024809494) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454287) (lf 963886874261880860) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685058221) (lf 16912449636) (lf 12685058221) (lf 12685058221)) (node (lf 23623114840) (lf 999889286625263628) (lf 23623114840) (lf 23623114840)) (node (lf 3408183) (lf 13959151642) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3211625) (lf 936852087592419364) (lf 1105927)) (node (lf 11342766245) (lf 112161729380396) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 124806381305882) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 7969786151448175050766) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863553039) (lf 95666571755566) (lf 122058139222072) (lf 43433863553039)) (node (lf 34637770743823) (lf 9371783757939645825076) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839151171) (lf 124809335144496) (lf 5839151171) (lf 5839151171)) (node (lf 8523800663) (lf 990893083023835156) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 1134993975837704220) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 116561923440716) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 666609712409772044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 122055857520662) (lf 3244303) (lf 3244303))) (node (node (lf 122056529404054) (lf 16912449564) (lf 122056529404054) (lf 122056529404054)) (node (lf 11732696719070832541742) (lf 1022420478901846028) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892455) (lf 990893082486964236) (lf 1892455) (lf 1892455)) (node (lf 3195197) (lf 6125057710773940551712) (lf 3195197) (lf 3195197)))) (node (node (node (lf 598041) (lf 3391859) (lf 6936768496512700645414) (lf 598041)) (node (lf 3959775267) (lf 9372080991117006307372) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 1022420480244023328) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 120960238862350) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 981886982274367546) (lf 1044938474622795836) (lf 3288473615)) (node (lf 1071952929991475342) (lf 139650057355316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237843) (lf 1022424880169648188) (lf 121510599237843) (lf 121510599237843)) (node (lf 2072701) (lf 972891878654148628) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 954862082686615580) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399019) (lf 786510) (lf 34638710399019) (lf 34638710399019)) (node (lf 1794139) (lf 6124994649384040972300) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 114359946969114) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 98966650126366) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1022413881966198798) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1044957168736731148) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 6789194540624220913696) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 114359947214880) (lf 155655)) (node (lf 810740302977712260) (lf 1134993975838244894) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 954875284410613892) (lf 1022420479438716948) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909355) (lf 720654007852548110) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 3506559) (lf 990893084902883376) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 837765194913890350) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1022435873675477028) (lf 121510062301325) (lf 121510062301325)) (node (lf 111830139851395718072385586) (lf 6125039689778361270292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 14362402902) (lf 14899970110) (lf 14161191059)) (node (lf 837768498751226002) (lf 819254) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002017000365523092) (lf 1022435875822960708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114718431) (lf 6789122477532624715798) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143888236557) (lf 12482723868) (lf 18143888236557) (lf 18143888236557)) (node (lf 33538661785629) (lf 14630518874) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297944788) (lf 6936696424625011425292) (lf 138553297944788) (lf 138553297944788)) (node (lf 3440943) (lf 122057602236442) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3473761) (lf 8560036937906308562980) (lf 1335443)) (node (lf 1035923583015338118) (lf 98967589650476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1022420479572934678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056363) (lf 936838891976294414) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017453136398098436) (lf 837756401035460638) (lf 122059750768688) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 126455514972206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1504262753983447054) (lf 1044959919260631078) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 15436144742) (lf 122060556402776) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 12483035194) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 122060287008856) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 6936804516513626652694) (lf 3211529) (lf 3211529))) (node (node (lf 34636831121423) (lf 1144030862041055260) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135011022429913260) (lf 139654889193596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 990883186882166796) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 127550328651802) (lf 3178809) (lf 3178809)))) (node (node (node (lf 581639) (lf 3391851) (lf 114360215650340) (lf 581639)) (node (lf 11879653541) (lf 116559775957036) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 15234220058) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 846754799432466446) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370651179753903570950) (lf 11678031918) (lf 120960239206456) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 12080234548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 846777891659677752) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 936852086518677524) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664902) (lf 837764092583575580) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 13690994764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 6493920523659648335884) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227925) (lf 120960238927894) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 774706000950558750) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 124808529543180) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563297027211302) (lf 990895281510252556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162431) (lf 738678303980027936) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1253511) (lf 3252619) (lf 6936804525309719674918) (lf 1253511)) (node (lf 12550774955) (lf 7896017207143898185774) (lf 12550774955) (lf 12550774955)) (node (lf 981896882577490058) (lf 1022435873407041568) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 139654017630382) (lf 5903633724897170210836) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9731956877) (lf 12483338298) (lf 999907981544439868) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 102261024309302) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785941) (lf 972880880249536572) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711436586065690684) (lf 990910675210141716) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563877015) (lf 1035926877187244060) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 17046683726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547386998810) (lf 7969669056758351577100) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3244321) (lf 1044923081459761178) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 963857187447685150) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 124804099719182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274537) (lf 6124985643284297842702) (lf 7047274537) (lf 7047274537)) (node (lf 3375437) (lf 7969786161343779700768) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 1044923081460006944) (lf 286731)) (node (lf 30239724216359) (lf 138549069316126) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 124808529608724) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 78069486534670) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 8926117916) (lf 7305757426680649449520) (lf 9597722763)) (node (lf 103915460059301) (lf 112161863598126) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1022413883576811558) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 720657308400746516) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1044949475913433156) (lf 1220629)) (node (lf 31339638464533) (lf 112162668904506) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 124808530018374) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 990879889018322966) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 981896874993221660) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658617006051033448476) (lf 126458467762266) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 122610245099679) (lf 990879888347234316) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 120958627545114) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3424613) (lf 990888686051000356) (lf 106501)) (node (lf 3825541159) (lf 11543167020) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 124808529625110) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 7305658328797149446158) (lf 893029) (lf 893029))) (node (node (lf 774698310208405636) (lf 10604306462) (lf 1044957171152650288) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 9372080992216517935150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 1130506872374657072) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564565) (lf 6936768486617095995412) (lf 7852564565) (lf 7852564565))) (node (node (lf 47832447049751) (lf 17046741118) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 1144016568390025274) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 15235530972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 846759197478977558) (lf 3326217) (lf 3326217))) (node (node (lf 34636696838159) (lf 1135026961187029020) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576082975) (lf 1022399588180606988) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 936845488911941644) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 14765654042) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3375473) (lf 990899681167441956) (lf 1630343)) (node (lf 15637815465) (lf 119858310889516) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 124809065988122) (lf 5302231115) (lf 5302231115)) (node (lf 1040495) (lf 8560136005003482988558) (lf 1040495) (lf 1040495))) (node (node (lf 6420178585566483398790) (lf 12080701492) (lf 122060556140600) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 117659824472116) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1022425979412856888) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 8560136008302017871892) (lf 1024123) (lf 1024123))) (node (node (lf 2214797335) (lf 1144008871808172060) (lf 2214797335) (lf 2214797335)) (node (lf 31339772813353) (lf 138552156323916) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764553) (lf 7231790286609372577804) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 1044956069896192022) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 783713200205316126) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548449) (lf 124809469067276) (lf 1548449) (lf 1548449)) (node (lf 135805324288167) (lf 120955674804236) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 6789149504627947126816) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3375485) (lf 936852087726637094) (lf 1253509)) (node (lf 11745452171) (lf 9297969756748374245422) (lf 11745452171) (lf 11745452171)) (node (lf 1495254455082893324) (lf 1044959918857977888) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657385143260479536) (lf 720657306387431444) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10805715085) (lf 13691297868) (lf 1044949475376562236) (lf 10805715085)) (node (lf 797232803100295312) (lf 1144016568389681206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237781) (lf 122058407960636) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980484317) (lf 1044957169273602068) (lf 16980484317) (lf 16980484317))) (node (node (lf 12416458905) (lf 102258474139676) (lf 12416458905) (lf 12416458905)) (node (lf 1126003273486450858) (lf 14227865684) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610379350219) (lf 792710503452590092) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260709) (lf 122056796831770) (lf 3260709) (lf 3260709))) (node (node (lf 55528894308389) (lf 1134993975837900830) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 124808529559566) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638249672) (lf 999880490666328078) (lf 15638249672) (lf 15638249672)) (node (lf 3490125) (lf 7231952427191074488352) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 990900780410650656) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 6862972516317008347180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 1044959918052671508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941707) (lf 122055320354830) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 9060515868) (lf 999902483180912688) (lf 13624270987)) (node (lf 97318390243469) (lf 116559910174766) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 124805710331942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 999887088138846228) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 1106016) (lf 1044949476047650886) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 1144016568389845050) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326211) (lf 6936714444521079078934) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 119852807864348) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107373) (lf 15435874400) (lf 12685107373) (lf 12685107373)) (node (lf 122610177982622) (lf 6936714439023520940044) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309873) (lf 972880879511109658) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3424615) (lf 936849888569131044) (lf 1155205)) (node (lf 7046766629) (lf 837764095133827116) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1044959918186889238) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 8560036925811680657422) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 94566926286892) (lf 999902483717783608) (lf 918828891648401540)) (node (lf 26941189349391) (lf 8043618184630142189620) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 114361021259824) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 6936804515414115024916) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546408279848181766) (lf 86865042718748) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 9372080998813587701818) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 5903597691702104670220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 8560136009401529499670) (lf 3260685) (lf 3260685))) (node (node (lf 122606352326799) (lf 819228) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672815) (lf 1022408384273760268) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 6936804511016068513804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 122060286918682) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3482023) (lf 990910676283883556) (lf 204817)) (node (lf 3154485291) (lf 11543543852) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 1022408385615937568) (lf 5302214667) (lf 5302214667)) (node (lf 7449927759) (lf 122055320649742) (lf 7449927759) (lf 7449927759))) (node (node (lf 783713206178758790) (lf 138547391594550) (lf 114361826263100) (lf 783713206178758790)) (node (lf 1071953480082866342) (lf 1135006070466150452) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48933972254741) (lf 124809469427768) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 1044916484390240276) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 1144009971319816220) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423310975000) (lf 14362001486) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311374647448) (lf 999880490532110348) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293463) (lf 792721498568917018) (lf 3293463) (lf 3293463))) (node (node (lf 10805829785) (lf 6862999530218191224862) (lf 10805829785) (lf 10805829785)) (node (lf 1450145) (lf 124804099424270) (lf 1450145) (lf 1450145)) (node (lf 9076870068535266394310) (lf 1044949472155336716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 936839992695898144) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384593) (lf 3473789) (lf 122056931262502) (lf 1384593)) (node (lf 1417261) (lf 981880382318624814) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 846766896543399972) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 846758097832853524) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 1089614) (lf 1044956072446328892) (lf 14027071633)) (node (lf 3557187619) (lf 981901273039798326) (lf 3557187619) (lf 3557187619)) (node (lf 134705007206597) (lf 124807723647038) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089087) (lf 846759197344481302) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 119852807667740) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451504287914) (lf 139652204838996) (lf 137451504287914) (lf 137451504287914)) (node (lf 1126021967399051466) (lf 114358604742668) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227943) (lf 120957419438106) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 112160789856286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 1044959917650018318) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108541313192) (lf 6124994650483552600078) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457359) (lf 999900283083882528) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 990895282852429856) (lf 155653)) (node (lf 99517413531813) (lf 9298140884738121613342) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1022413882368851988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 892971) (lf 990874390923231246) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3408255) (lf 122060555993126) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 837765193437495342) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 114360215953444) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 122055723008020) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 14362001413) (lf 14899871806) (lf 1812127763)) (node (lf 12148170899) (lf 786486) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 127558583386174) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544902529086) (lf 122055857225750) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957988797898440714) (lf 918836583665713180) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 126458199326806) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766861) (lf 6125039685380314759180) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522861) (lf 114361020842010) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3318163) (lf 990910676015448096) (lf 1204363)) (node (lf 8486285992611741450374) (lf 7896017206044386557996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1022413882503069718) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 999887087736193038) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 1105948) (lf 936856486444302384) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 1144009971320225838) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504262753983479878) (lf 1022435873809694758) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1859763) (lf 7231862348601457147924) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 15435874309) (lf 14899970256) (lf 117110136316053)) (node (lf 99517816152213) (lf 119859250413626) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 15235530960) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 6936768487716607623190) (lf 3547567) (lf 3547567))) (node (node (lf 34636831121435) (lf 116554944118812) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091061) (lf 17046683748) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769312) (lf 6936723446222775697420) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424567) (lf 118753161887770) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3228009) (lf 990895283120865316) (lf 122887)) (node (lf 11879653543) (lf 981879282807193644) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 124806918242330) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 990888684574605326) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794827) (lf 95666571952174) (lf 1044936275599540280) (lf 43432789794827)) (node (lf 34637770711055) (lf 112162266251316) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151123) (lf 138003474677808) (lf 5839151123) (lf 5839151123)) (node (lf 8523800631) (lf 8560117993903508357140) (lf 8523800631) (lf 8523800631))) (node (node (lf 711652314142883974) (lf 1144001175226662940) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 117661435084876) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 1044917583901868054) (lf 3293455) (lf 3293455))) (node (node (lf 122056529404046) (lf 17046683676) (lf 122056529404046) (lf 122056529404046)) (node (lf 11732696719070832476190) (lf 124803965501452) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 57731273252903) (lf 846753699920838668) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244349) (lf 6493992592248802672672) (lf 3244349) (lf 3244349)))) (node (node (node (lf 598057) (lf 3424627) (lf 990888686185218086) (lf 598057)) (node (lf 3959775243) (lf 810743594062610478) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 1022424878290599968) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1044949472289554446) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 981886982408585274) (lf 936856487249608764) (lf 2214731789)) (node (lf 1450033) (lf 9372080995515052818484) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 891816086956720188) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065756268) (lf 120960238911508) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 981883680853491740) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 819278) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 6936651388628737638412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408159) (lf 972865486348091418) (lf 3408159) (lf 3408159))) (node (node (lf 11208532131) (lf 837756396002263070) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1022418280012775438) (lf 14161584323) (lf 14161584323)) (node (lf 7047274597) (lf 666610811921399822) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 6936768493214165762080) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3490135) (lf 972865486348337184) (lf 286727)) (node (lf 810742502000967812) (lf 1035914782559731742) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284611965060) (lf 124804502372372) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 811083) (lf 747675606019424270) (lf 811083) (lf 811083))) (node (node (lf 2885787659) (lf 3539327) (lf 8560118009296671146032) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 102266258800686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 124809335046180) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 14630469637) (lf 127558247841854) (lf 12013723795)) (node (lf 1482805) (lf 15435874358) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 124809335308356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678942) (lf 720658407912374294) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 33537319477275) (lf 1135009369000722460) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810925) (lf 1144034160576036954) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297944780) (lf 720652910354235404) (lf 138553297944780) (lf 138553297944780)) (node (lf 3457327) (lf 846777889042399258) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3490145) (lf 6789194542823244169252) (lf 1597587)) (node (lf 1384489) (lf 9297969755648862617644) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 124804636590102) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 990882087504740366) (lf 1663147) (lf 1663147))) (node (node (lf 112709673787531) (lf 1035914784774340638) (lf 1044949474571255856) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 9371981913024715604014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 1022418282294476848) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566565) (lf 6936723450620822208532) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087049461892) (lf 1135033558861054054) (lf 127558248792168) (lf 954862087049461892)) (node (lf 134702591025301) (lf 1135009369001033786) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 124809469689944) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 936849887629606934) (lf 3227913) (lf 3227913))) (node (node (lf 17044242358287) (lf 1035945568885194780) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148527) (lf 138001326563388) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 6789194529629104635916) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 114362363183130) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1171591) (lf 3457387) (lf 120957285416996) (lf 1171591)) (node (lf 12416524453) (lf 963864884968865836) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 124807723647002) (lf 15638143177) (lf 15638143177)) (node (lf 138554371571884) (lf 936852086116024334) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 96216999387275) (lf 1135002772535476270) (lf 122059750834232) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 1135006070466002996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 1022420481854636088) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7969840197942238478356) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 1035922479140667420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104703966975552176150) (lf 1144026463994642508) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 6789068428839538032652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 122059750555670) (lf 3277077) (lf 3277077))) (node (node (lf 53328528793629) (lf 94568603549726) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548473) (lf 1022435872064864268) (lf 1548473) (lf 1548473)) (node (lf 131407277777095) (lf 999902480764993548) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244351) (lf 936838893184253984) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1384583) (lf 3449251) (lf 936849888703348774) (lf 1384583)) (node (lf 11611234443) (lf 8043591159733843034158) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 124809335013408) (lf 1679437) (lf 1679437)) (node (lf 7315726385) (lf 6789077440436839301140) (lf 7315726385) (lf 7315726385))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 972891881338503228) (lf 10805715087)) (node (lf 11879702701) (lf 102261292744758) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1022435875286089788) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675347516) (lf 999917874464882708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780629) (lf 12080021532) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 117661971955796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 990874390789013516) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277089) (lf 846766893925957658) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 981871586225602590) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1022424877082640398) (lf 1613893) (lf 1613893)) (node (lf 7047258185) (lf 6789068429939049660430) (lf 7047258185) (lf 7047258185)) (node (lf 3391821) (lf 990888685782564896) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3293529) (lf 936856485370560544) (lf 286739)) (node (lf 56628540203047) (lf 139648580960286) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1022435872601735188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 114358738960398) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 116553869918215) (lf 936852088397725744) (lf 11476770955)) (node (lf 95119232770189) (lf 1035923578652573742) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 1022418281623388198) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007219) (lf 936836693355659284) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 786437) (lf 122060556238916) (lf 29139004465171)) (node (lf 33538661720085) (lf 9371864826031473524794) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788998) (lf 1022435875957178438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195139) (lf 999887088273063958) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 13690830876) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900734477227950124) (lf 138553095848026) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 140202699612319) (lf 999887087601975308) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 122058139172890) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3457381) (lf 999895885305741348) (lf 172037)) (node (lf 7046766631) (lf 1144008871808253996) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022435872735952918) (lf 5973286981) (lf 5973286981)) (node (lf 1024109) (lf 936839991487938574) (lf 1024109) (lf 1024109))) (node (node (lf 918813498284261508) (lf 783720902088310828) (lf 846777889176649784) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 837768490630168628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027423888) (lf 124806381420592) (lf 14027423888) (lf 14027423888)) (node (lf 7852564533) (lf 936845489448812564) (lf 7852564533) (lf 7852564533))) (node (node (lf 84022336846697872777953286) (lf 1144052852743716988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 126456320278586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 127558584336488) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 936852086652895254) (lf 3178765) (lf 3178765))) (node (node (lf 10551816850933027127310) (lf 1144034160575987740) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 69823216705583) (lf 124803965206540) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 7969786150348663422988) (lf 1859779) (lf 1859779)) (node (lf 3326265) (lf 14899871770) (lf 3326265) (lf 3326265)))) (node (node (node (lf 57349) (lf 3408241) (lf 120960239042596) (lf 57349)) (node (lf 15637881001) (lf 9371927868729675431980) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 15235514394) (lf 6107537483) (lf 6107537483)) (node (lf 909391) (lf 114358739255310) (lf 909391) (lf 909391))) (node (node (lf 711647915559436422) (lf 9060335670) (lf 1044956072177893432) (lf 711647915559436422)) (node (lf 96218744414351) (lf 119858847760436) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569923) (lf 124808529903672) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 114359141908500) (lf 1040507) (lf 1040507))) (node (node (lf 3825410071) (lf 95661135872028) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 139651667968076) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764505) (lf 936830095748923404) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211543) (lf 1044957169407819798) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 95668115193886) (lf 53328528777233) (lf 53328528777233)) (node (lf 12416589985) (lf 1044959917515800588) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 122055186432012) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 6936723457217891975200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3391869) (lf 999902482509824038) (lf 1384581)) (node (lf 12550758563) (lf 9371756733043346669614) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 1022408385884373028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 202317522370608) (lf 747678904554307604) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 11879456909) (lf 13690830855) (lf 990910677894496316) (lf 11879456909)) (node (lf 1466419) (lf 13690830902) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 124809469460540) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980484285) (lf 720658405899059222) (lf 16980484285) (lf 16980484285))) (node (node (lf 14563942553) (lf 112155286749212) (lf 14563942553) (lf 14563942553)) (node (lf 137451571470514) (lf 14227898452) (lf 137451571470514) (lf 137451571470514)) (node (lf 121510733439179) (lf 828739301008424972) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309861) (lf 792724797103849498) (lf 3309861) (lf 3309861))) (node (node (lf 55528894341157) (lf 102265185058846) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1022435872199081998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249640) (lf 8559955861018387841038) (lf 15638249640) (lf 15638249640)) (node (lf 3359055) (lf 936849888300695584) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 972891879459455008) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 95669054717996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118210990497987) (lf 124804636295190) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941675) (lf 6125039686479826386958) (lf 1941675) (lf 1941675))) (node (node (lf 909820592747806859) (lf 126452897726492) (lf 8560136023695180660784) (lf 909820592747806859)) (node (lf 130304007577765) (lf 117659421818926) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 1022424878693253158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 8560009907512451268628) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 1089636) (lf 1044956073117417542) (lf 83418980732527781374738436)) (node (lf 101716973740197) (lf 116560715481146) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 124809066971224) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 936838892513165334) (lf 3416479) (lf 3416479))) (node (node (lf 10477894764999764770828) (lf 639004) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16980091067) (lf 16912449632) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088606) (lf 7231862344203410636812) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3375413) (lf 120958896013338) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3457383) (lf 990893084097576996) (lf 1220741)) (node (lf 3825606697) (lf 102266124582956) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 124805307432986) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 6936768483318561112078) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 11543814188) (lf 8560136028093227171896) (lf 1171471)) (node (lf 34637904994343) (lf 837768493180338228) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 124808529838128) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 828743699457835028) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301523) (lf 837756396002066460) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 981896874993238092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 6124958620587021942796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 114359276126230) (lf 3293453) (lf 3293453))) (node (node (lf 122606218043535) (lf 138546787418140) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216672799) (lf 1022413881831981068) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280644) (lf 828739301411323916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 14899970074) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 3506545) (lf 1044956070835716132) (lf 335889)) (node (lf 3020251171) (lf 126455380754476) (lf 3020251171) (lf 3020251171)) (node (lf 6107521091) (lf 1022413883174158368) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 7305793436785970806798) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 139647037456438) (lf 972880879511126076) (lf 1187857)) (node (lf 8781442908838841073806) (lf 12080414772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 1044959920468590648) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089211) (lf 936856484565254164) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 98959670804508) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 119853479051342) (lf 12416622761) (lf 12416622761)) (node (lf 977398781112287384) (lf 8559955859918876213260) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326231) (lf 828750296124751898) (lf 3326231) (lf 3326231))) (node (node (lf 10805829777) (lf 810734799580200990) (lf 10805829777) (lf 10805829777)) (node (lf 103366442483872) (lf 1022405085873045518) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394278) (lf 990910674673270796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293509) (lf 7969741125347505913888) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646737) (lf 3506557) (lf 1044926379994890278) (lf 1646737)) (node (lf 26941055131661) (lf 95663954509870) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1022420480512458788) (lf 121509793849541) (lf 121509793849541)) (node (lf 958515) (lf 81368021418004) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 638983) (lf 1044957171957956668) (lf 14027202705)) (node (lf 3557187603) (lf 14227767350) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 15235416126) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884832141422) (lf 82467533045782) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 50031738724379) (lf 126450682740764) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241098) (lf 972854491231764492) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260711) (lf 122056931065882) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414894044026257412) (lf 10603839518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342723) (lf 1022399588717477908) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638003880) (lf 6493929531958414721038) (lf 15638003880) (lf 15638003880)) (node (lf 3490127) (lf 8560118000500578123808) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 999902482107170848) (lf 286725)) (node (lf 6641602578041397330052) (lf 9371927861033094037534) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 1022418280415428628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 999881590177972238) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3441023) (lf 6936804530807277813808) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 8043618181331607306286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 124808529739812) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1044916484389945364) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 14362386518) (lf 127557308317758) (lf 10134659219)) (node (lf 12550824099) (lf 139646433230902) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1022425980218163268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783983) (lf 1044917583901573142) (lf 17114783983) (lf 17114783983))) (node (node (lf 85232590957989897410068490) (lf 102261024309276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717709) (lf 6493974566855176880140) (lf 139103053717709) (lf 139103053717709)) (node (lf 3359023) (lf 972874282441244698) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3375457) (lf 122060555943968) (lf 1335435)) (node (lf 1035920284480454790) (lf 8043591158634331406380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 1022418280549646358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 8560009904213916385294) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 138547391594524) (lf 990899681972748336) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 11677761582) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920480632667160590) (lf 124809335062566) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1728691) (lf 936838892378947604) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 15436128358) (lf 127558114476136) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9298140900131284402234) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 127558584238184) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 792716001950433302) (lf 3383707) (lf 3383707))) (node (node (lf 18144022421519) (lf 1035944469373550620) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091053) (lf 138553901154406) (lf 16980091053) (lf 16980091053)) (node (lf 23623114784) (lf 747674508118507532) (lf 23623114784) (lf 23623114784)) (node (lf 3473719) (lf 14764458010) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3309929) (lf 999902482375606308) (lf 188423)) (node (lf 12416524455) (lf 11543363628) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 103360737280026) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 999895883829346318) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863667727) (lf 981880385338818606) (lf 936856486981173304) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 9298077846437966217268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 124809469362224) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 846758097967349780) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 810742494416699420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 119860458373196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 6051198665889813790732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 936857584211116054) (lf 3178773) (lf 3178773))) (node (node (lf 999887088878010510) (lf 1144052852273938460) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11732696719070564040734) (lf 1022424876948422668) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214782563847118798918) (lf 936852085981806604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277117) (lf 6789140497428692369440) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 999895885439959078) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 6862999539014284247086) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1022425977802244128) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 122060555796494) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 102263507681338) (lf 999906882032795708) (lf 3288473613)) (node (lf 3288719405) (lf 918836583665713206) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530389) (lf 114361826566204) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 122059750539284) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780631) (lf 98962489376796) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 15435874382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064394) (lf 675616914080448524) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178785) (lf 120957016735770) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 918821190502891550) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 846754801915494414) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 5903624714399380570126) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260743) (lf 792721499508572192) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 120957016981536) (lf 548871)) (node (lf 810742502202318980) (lf 10604019742) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 1022424877485293588) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 792711602964217870) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 86863432089607) (lf 846773491130138672) (lf 1812062219)) (node (lf 97318390292645) (lf 9297996778346138517550) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 124809469263908) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056437) (lf 6789122476433113088020) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 14630821978) (lf 936857587298123844) (lf 14161207443)) (node (lf 33538930286629) (lf 16912449590) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 124809469526084) (lf 1761367) (lf 1761367)) (node (lf 2089213) (lf 936836693489877014) (lf 2089213) (lf 2089213))) (node (node (lf 15944730714125) (lf 1144016568389681180) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 1035947767908565082) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553297895628) (lf 936836692818788364) (lf 138553297895628) (lf 138553297895628)) (node (lf 3506479) (lf 101159230963738) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597603) (lf 3514795) (lf 6936768495413189017636) (lf 1597603)) (node (lf 2751782949) (lf 9371756731943835041836) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022424877619511318) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 8560027918612425900046) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112711552835723) (lf 10604290078) (lf 122060556075056) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 138550143057966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027423944) (lf 846773493613166640) (lf 14027423944) (lf 14027423944)) (node (lf 8389566549) (lf 747678906165018644) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813060) (lf 16912523388) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996881045) (lf 1144016568389992506) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1044959922616074328) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 990893083158052886) (lf 3260681) (lf 3260681))) (node (node (lf 34636696870935) (lf 14362001436) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148511) (lf 1022395190134030348) (lf 34638576148511) (lf 34638576148511)) (node (lf 811075) (lf 6936768482219049484300) (lf 811075) (lf 811075)) (node (lf 3227961) (lf 122058944577562) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3506539) (lf 122056797044772) (lf 1237127)) (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 124807857881114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 990895281644470286) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 1144009971924451374) (lf 1044949475108126776) (lf 96217938927759)) (node (lf 97318524510351) (lf 116560312827956) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698602707) (lf 124806918291512) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 990895282047123476) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 11543085084) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 13691027532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332377) (lf 6936642381429482881036) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293461) (lf 1044949472826425366) (lf 3293461) (lf 3293461))) (node (node (lf 53328528793625) (lf 9297933719155262193694) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685025441) (lf 124809334849548) (lf 12685025441) (lf 12685025441)) (node (lf 131407277777063) (lf 8560136003903971360780) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 990882088712699936) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1646727) (lf 3187075) (lf 8560118003799113007142) (lf 1646727)) (node (lf 11745452195) (lf 8486313017503677579310) (lf 11745452195) (lf 11745452195)) (node (lf 1495254455082893380) (lf 138003474546720) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 202317522370664) (lf 936831195797438484) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11879456911) (lf 1144016568994218042) (lf 120960239239228) (lf 11879456911)) (node (lf 11879686313) (lf 12482723894) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237829) (lf 120958896332860) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549853) (lf 122060555845652) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416393365) (lf 1135006070465789980) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 9371909876321398472788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 720652908340920332) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178789) (lf 114360215437338) (lf 3178789) (lf 3178789))) (node (node (lf 12013887651) (lf 86868129923102) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1022425976594284558) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258153) (lf 666610814337318926) (lf 7047258153) (lf 7047258153)) (node (lf 3440973) (lf 8560081971703559094304) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 990899680899006496) (lf 548899)) (node (lf 88858040197222780681601030) (lf 6641611587432091074604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 124809334915092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 972855590743392270) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 117656804573212) (lf 7969840213335401267248) (lf 13624254603)) (node (lf 103915460059277) (lf 11677581358) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 846767996055027750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 7969714097152671875092) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 1089632) (lf 1044956072983199812) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 12482887738) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 124809335324742) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227907) (lf 8560009908611962896406) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477269) (lf 1135019264605519900) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900734476825231388) (lf 139652607492186) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 140202699579551) (lf 8560009903114404757516) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244337) (lf 103358254252058) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3359079) (lf 8560081973902582349860) (lf 303109)) (node (lf 3288670245) (lf 837764093925867564) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 124809334931478) (lf 7047028805) (lf 7047028805)) (node (lf 893005) (lf 990883187016384526) (lf 893005) (lf 893005))) (node (node (lf 7527046280383705464964) (lf 783720902222528556) (lf 936852088934596664) (lf 7527046280383705464964)) (node (lf 1433647) (lf 12080037940) (lf 1433647) (lf 1433647)) (node (lf 14027391120) (lf 1022424879364341808) (lf 14027391120) (lf 14027391120)) (node (lf 7852433461) (lf 990888684977258516) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 783713199668314140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 138550948364346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 127558584352872) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 990895282181341206) (lf 3195149) (lf 3195149))) (node (node (lf 88521357582479) (lf 786460) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705567) (lf 1022405085738827788) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 990888684440387596) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 127557308317722) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3441009) (lf 122059750670372) (lf 139271)) (node (lf 8560118009301034123428) (lf 11543511084) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302214723) (lf 127558583386138) (lf 5302214723) (lf 5302214723)) (node (lf 909359) (lf 972855590743687182) (lf 909359) (lf 909359))) (node (node (lf 783705509597364358) (lf 1089590) (lf 882808885621538876) (lf 783705509597364358)) (node (lf 131403384938639) (lf 9298140896832749518900) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 1022435875017654328) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 120956211675156) (lf 1007707) (lf 1007707))) (node (node (lf 5972893719) (lf 11677319196) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 981901273039798350) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311374647496) (lf 7969660049559096819724) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227927) (lf 738678302235164698) (lf 3227927) (lf 3227927))) (node (node (lf 10625473221738958618640) (lf 9297942726354516951070) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1515697) (lf 1022398488803180558) (lf 1515697) (lf 1515697)) (node (lf 131407143297191) (lf 120960238845964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 747685503234785312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646725) (lf 3416479) (lf 114360349868070) (lf 1646725)) (node (lf 12550758539) (lf 837765192095285294) (lf 12550758539) (lf 12550758539)) (node (lf 1495254455082844172) (lf 1022413883442593828) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 974965) (lf 792714901499101204) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 1135019265209892940) (lf 999917877149237308) (lf 14026940557)) (node (lf 3691421747) (lf 6711525430) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1044938474623098940) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980353213) (lf 747680004065935382) (lf 16980353213) (lf 16980353213))) (node (node (lf 14564139161) (lf 5234933788) (lf 14564139161) (lf 14564139161)) (node (lf 137451571470506) (lf 126458065109076) (lf 137451571470506) (lf 137451571470506)) (node (lf 9224371956933029675210) (lf 846753699786342412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 91263626166298) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 9297996769550045495326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 124809334865934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541313192) (lf 675618011176157198) (lf 128108541313192) (lf 128108541313192)) (node (lf 3408207) (lf 7969822190140798730272) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 120960239009824) (lf 1335429)) (node (lf 127005338443943) (lf 9371729710346070769708) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 1022405086409916438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 720654009865863182) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 229381) (lf 114361020956720) (lf 1155085)) (node (lf 103915728511117) (lf 119858445107246) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 1022425978204897318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 6493992585651732906004) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 819207) (lf 120960776274008) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 9371900854828492554298) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 14765654115) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 6936723451720333836310) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 138546787237916) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 17046683744) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943790238) (lf 936838891842076684) (lf 139652943790238) (lf 139652943790238)) (node (lf 3424565) (lf 122058407641114) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3539303) (lf 8560118002699601379364) (lf 1351813)) (node (lf 7046832169) (lf 9297996777246626889772) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 124805575901210) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 792711603903922190) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603766799) (lf 11543085063) (lf 114361557827640) (lf 25840603766799)) (node (lf 26941189316623) (lf 102266661453876) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 114361021456432) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 936849887495389204) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 1035914782559158300) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 13690847308) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 639588117061419020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 972859988790198294) (lf 3162383) (lf 3162383))) (node (node (lf 87971601760398) (lf 139646433263644) (lf 87971601760398) (lf 87971601760398)) (node (lf 69823216607263) (lf 1022418279878557708) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 936849886958518284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 127558113624090) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3539313) (lf 1044957170347343908) (lf 598033)) (node (lf 3959791659) (lf 138550008840236) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1022418281220735008) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 990899679691046926) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 102263641718842) (lf 120958896029756) (lf 1140973581)) (node (lf 1071953480082866318) (lf 126455917625396) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12544308436063486623764) (lf 103360737296444) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056411) (lf 8560172037099036901396) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 837768490630152220) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 14630469710) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 675616911664529420) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162395) (lf 846764694902669338) (lf 3162395) (lf 3162395))) (node (node (lf 88521290481808) (lf 7896017198347805163550) (lf 88521290481808) (lf 88521290481808)) (node (lf 4765294659) (lf 1022407284896333838) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 122060555780108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 990883188224344096) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384601) (lf 3539325) (lf 120960239058982) (lf 1384601)) (node (lf 33538393350181) (lf 95664222945326) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 124805576114212) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 114359141613588) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 14227767301) (lf 114362363183166) (lf 1204243)) (node (lf 3959873587) (lf 14362001462) (lf 3959873587) (lf 3959873587)) (node (lf 134705007206549) (lf 124809065988158) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884496544902529086) (lf 114359275831318) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738740763) (lf 442396) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504365) (lf 14362083414) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331868874) (lf 120955674509324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 828759092217905178) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044227608580) (lf 116558836432926) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 117111478853827) (lf 124804502077460) (lf 117111478853827) (lf 117111478853827)) (node (lf 909421) (lf 675618013592076302) (lf 909421) (lf 909421)) (node (lf 3391829) (lf 846764695037116448) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 8560136014899087638560) (lf 90119)) (node (lf 774711505958748292) (lf 10603986974) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 954873085387358340) (lf 846758100450377748) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909387) (lf 8559964868217642598414) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3473791) (lf 936849889374437424) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 837765194645454894) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 114360216150052) (lf 130306960662733) (lf 130306960662733)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 14362001415) (lf 122060286918718) (lf 12013707411)) (node (lf 12550824083) (lf 126450683117622) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 124808530001988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783967) (lf 6125039690877872898070) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143888236565) (lf 102261292744732) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860061) (lf 139652339056726) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510666338508) (lf 6789122472035066576908) (lf 121510666338508) (lf 121510666338508)) (node (lf 3408175) (lf 120958090608666) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1044956070567280672) (lf 1597579)) (node (lf 1035923583082487942) (lf 8486313016404165951532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575462789254) (lf 846759199962005526) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859755) (lf 7305649321597894688782) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 139646432673799) (lf 120960239140912) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 1144009971320258606) (lf 130304812884109) (lf 130304812884109)) (node (lf 1504262753983479822) (lf 124809469280294) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9224480056518695862450) (lf 990882087907393556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954846693886673028) (lf 15435874311) (lf 127558248693864) (lf 954846693886673028)) (node (lf 101716973625493) (lf 9371927876426256826426) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 124809335472216) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 936845489583030294) (lf 3178761) (lf 3178761))) (node (node (lf 34636831121431) (lf 14227767324) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100905971885) (lf 139653412798566) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556769312) (lf 7969741114352389636108) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522871) (lf 14898675738) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3359083) (lf 8560136017098110894116) (lf 319495)) (node (lf 15637749927) (lf 1144008871808450604) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 124807186710554) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 999900281875922958) (lf 16980484269) (lf 16980484269))) (node (node (lf 81604190059559036492267526) (lf 11677319173) (lf 936857586492817464) (lf 81604190059559036492267526)) (node (lf 91277957880799342247591950) (lf 981883680853704756) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698586323) (lf 1044959919931719728) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 7231970434992514236436) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 94561624227868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 9371927886321861476428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 6124985642184786214924) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 999907978994302998) (lf 3195157) (lf 3195157))) (node (node (lf 122056462221454) (lf 6641602572536254922782) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685090993) (lf 1022425976460066828) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798886) (lf 7969840193544191967244) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309885) (lf 6936714450018637217824) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187975) (lf 3539315) (lf 8560081975002093977638) (lf 1187975)) (node (lf 11611234467) (lf 810743595673223214) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 124808529707040) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 1044957168870948878) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 12482723845) (lf 936857586761252924) (lf 3288604689)) (node (lf 3288703017) (lf 981886979388424246) (lf 3288703017) (lf 3288703017)) (node (lf 121510330785989) (lf 124808529936444) (lf 121510330785989) (lf 121510330785989)) (node (lf 1711436586065756220) (lf 1044949472692207636) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416393367) (lf 98962757812252) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 16912449614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064346) (lf 936831195260567564) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3211553) (lf 122056528363546) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 954849988058726430) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1022420479036063758) (lf 14161600707) (lf 14161600707)) (node (lf 7047274569) (lf 6051198666989325418510) (lf 7047274569) (lf 7047274569)) (node (lf 3342663) (lf 936845490254118944) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 122056528609312) (lf 155659)) (node (lf 1368103) (lf 126454441230366) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1022425976996937748) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 828740400520052750) (lf 614443) (lf 614443))) (node (node (lf 2885804043) (lf 102263507337244) (lf 7231970450385677025328) (lf 2885804043)) (node (lf 97318390292621) (lf 9371783754641110941742) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1044959919126413348) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 6936696429023057936404) (lf 2007267) (lf 2007267))) (node (node (lf 945853788350218387) (lf 14630469639) (lf 972891881875374148) (lf 945853788350218387)) (node (lf 33538930286613) (lf 17046683702) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 1044959921273897028) (lf 48934106488855) (lf 48934106488855)) (node (lf 2081020) (lf 7969714098252183502870) (lf 2081020) (lf 2081020))) (node (node (lf 33537051025429) (lf 112155421147164) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 14630551642) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 7969714092754625363980) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522863) (lf 114361557778458) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 936845490522554404) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 837764092583657516) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1022425977131155478) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 6936723447322287325198) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 10603446279) (lf 1044956071641022512) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 139649654702126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912656949392) (lf 1022420481317765168) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566517) (lf 6789194534027151147028) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 16912539772) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 12483067962) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 14899970147) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 999900282412793878) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 14630469660) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 792710504392294412) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 118761215164442) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3285391) (lf 936856485638996004) (lf 1368199)) (node (lf 12416589993) (lf 9298122878036193493036) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 15235416090) (lf 1663051) (lf 1663051)) (node (lf 909415) (lf 999902480899211278) (lf 909415) (lf 909415))) (node (node (lf 96217938911371) (lf 12080685108) (lf 990910677626060856) (lf 96217938911371)) (node (lf 97318524477583) (lf 9371900851529957670964) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 1022424879901212728) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 999902481301864468) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 1135001672419213340) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 126457528238156) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 666609714825691148) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326229) (lf 122060555862038) (lf 3326229) (lf 3326229))) (node (node (lf 53328528793617) (lf 6641611579735509680158) (lf 53328528793617) (lf 53328528793617)) (node (lf 1548465) (lf 138003474382860) (lf 1548465) (lf 1548465)) (node (lf 135805324288199) (lf 114358605037580) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309887) (lf 8560027928508030550048) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187973) (lf 3219847) (lf 846767993571999782) (lf 1187973)) (node (lf 12550791339) (lf 98967723868206) (lf 12550791339) (lf 12550791339)) (node (lf 1495237412451287052) (lf 124809469231136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657385143260479536) (lf 8559964871516177481748) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14026940559) (lf 13690830853) (lf 122059750867004) (lf 14026940559)) (node (lf 11879686289) (lf 1135009369000722486) (lf 11879686289) (lf 11879686289)) (node (lf 134705007239381) (lf 124809335242812) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980549821) (lf 1044956069761974292) (lf 16980549821) (lf 16980549821))) (node (node (lf 14563877013) (lf 1144013269854748700) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 119860995244116) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350227) (lf 747674506507796492) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195173) (lf 120957285203994) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 10603642910) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 114358739558414) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282128667113555558440) (lf 936830095883141134) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457357) (lf 6936804522011184791584) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 936857584882204704) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 783720896786710572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 124809469132820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 120955808727054) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 119855693643804) (lf 990895283926171696) (lf 11476787339)) (node (lf 103915728511141) (lf 1144009971320078382) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 1022420480646676518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 990879888884105236) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 786439) (lf 122059750948934) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 1135009369000886330) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 124809469542470) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293443) (lf 6789140491931134230550) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477261) (lf 1144026463994478620) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107381) (lf 819296) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790294) (lf 6493992581253686394892) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260721) (lf 114361826246682) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3408231) (lf 828752495550857252) (lf 565253)) (node (lf 3825541157) (lf 8043618180232095678508) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 124809469149206) (lf 7047159881) (lf 7047159881)) (node (lf 892973) (lf 999890386271125518) (lf 892973) (lf 892973))) (node (node (lf 918828891447050372) (lf 810742499852582956) (lf 990895284463042616) (lf 918828891447050372)) (node (lf 26941189349415) (lf 837768491972378676) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912656949392) (lf 1022425978875985968) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549845) (lf 8560081965106489327636) (lf 16980549845) (lf 16980549845))) (node (node (lf 84023517546404981246148614) (lf 810734797835190300) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 139650460008506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 639588114645499916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 999902481436082198) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326807) (lf 138546787385372) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638307647519) (lf 1022407284762116108) (lf 34638307647519) (lf 34638307647519)) (node (lf 59930430971973) (lf 999895883695128588) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 120960775290906) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3457393) (lf 1044949473765949476) (lf 204807)) (node (lf 1400875) (lf 1144008871808598060) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1022407286104293408) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 120955809021966) (lf 8523735143) (lf 8523735143))) (node (node (lf 783713206245908614) (lf 442375) (lf 891816085010497596) (lf 783713206245908614)) (node (lf 792729753094504590) (lf 12080382004) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1744981) (lf 124809335210040) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 122055723302932) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 1135002771930857500) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423445192728) (lf 14227767374) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 977398781112287384) (lf 990873291277369356) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277079) (lf 747685501624123418) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 810734797969588254) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1515681) (lf 1022399588314824718) (lf 1515681) (lf 1515681)) (node (lf 135805189808295) (lf 122059750473740) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 7305658338692754096160) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 3441021) (lf 120957419634726) (lf 1253521)) (node (lf 6862972516324592599178) (lf 954858784151748654) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 1022418281489170468) (lf 121510062301387) (lf 121510062301387)) (node (lf 958563) (lf 828743699054936084) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 638981) (lf 122060556173372) (lf 11879587985)) (node (lf 3959857203) (lf 639030) (lf 3959857203) (lf 3959857203)) (node (lf 134704738771093) (lf 1044959920737026108) (lf 134704738771093) (lf 134704738771093)) (node (lf 9335178535360133824700) (lf 792716001010728982) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 32437673631771) (lf 117653515976732) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450858) (lf 138552693194836) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1126021967399051474) (lf 76969974906892) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211559) (lf 972868784883023898) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 9371783745845017919518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 124809469083662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541313192) (lf 5903633721598635327502) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440975) (lf 990893083829141536) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 122059750637600) (lf 1138823)) (node (lf 127005338427555) (lf 6862999537914772619308) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 1022407285433204758) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 936836692953006094) (lf 2056431) (lf 2056431))) (node (node (lf 42333143965709) (lf 1089564) (lf 120958090723376) (lf 42333143965709)) (node (lf 130304007577741) (lf 9371927869829187059758) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 114360350171174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056371) (lf 6936714443421567451156) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840616371656237060) (lf 1106020) (lf 122060287901784) (lf 83418980840616371656237060)) (node (lf 103915996995749) (lf 117660227125306) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653084887) (lf 15235514576) (lf 135804653084887) (lf 135804653084887)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 18144022454295) (lf 139646433083420) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 15435874404) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943757470) (lf 990882087370522636) (lf 139652943757470) (lf 139652943757470)) (node (lf 3522869) (lf 1044938474622779418) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3178857) (lf 846766894060372004) (lf 1613957)) (node (lf 7046897705) (lf 9371783753541599313964) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 124805710135322) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 936845489046159374) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 1135001673023848492) (lf 120958627594296) (lf 43432789811215)) (node (lf 34637904994319) (lf 9297996781644673400884) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1022435874480783408) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 7969822183543728963604) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171548823) (lf 10603446300) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 1144026463994495052) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 936826797213990924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 120956345892886) (lf 3211535) (lf 3211535))) (node (node (lf 999887088878010510) (lf 15435874332) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11732412989545260630046) (lf 846753702403866636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678076771388835266596) (lf 7969822179145682452492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 127558247841818) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335897) (lf 3359091) (lf 6789194543922755797030) (lf 335897)) (node (lf 3959808043) (lf 139649520484396) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 846764697520144416) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 8560181040999756775438) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 963872583899070522) (lf 122058407657532) (lf 2214731791)) (node (lf 1071953480082833550) (lf 138550545711156) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308434414017740820) (lf 882808887701962812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056379) (lf 8560181044298291658772) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 918833285130780700) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1144034160575987790) (lf 1531963) (lf 1531963)) (node (lf 119311240331416) (lf 5903633720499123699724) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244315) (lf 87965091233818) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 8486313008707584557086) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1022408384407977998) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1044956069225103372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 8560036935707285307424) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646745) (lf 3359103) (lf 122059750686758) (lf 1646745)) (node (lf 26941055082509) (lf 11677384750) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1022424878559035428) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 972858889278275604) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 14228168788) (lf 118761215164478) (lf 1543675923)) (node (lf 12550840499) (lf 119853479051318) (lf 12550840499) (lf 12550840499)) (node (lf 134704470204565) (lf 15235514430) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884832141374) (lf 972859988789903382) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 50031738707979) (lf 138546787041308) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064504349) (lf 1035945568885309526) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455565) (lf 122055186137100) (lf 121510733455565) (lf 121510733455565)) (node (lf 3440941) (lf 846773490995822618) (lf 3440941) (lf 3440941))) (node (node (lf 99517145063587) (lf 117658348077086) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 1022405086275698708) (lf 117111747289283) (lf 117111747289283)) (node (lf 893027) (lf 7305586271203111387150) (lf 893027) (lf 893027)) (node (lf 3424597) (lf 936852087323983904) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c36986c307721bf2919c6d30d7e195c37e523184a217da917c5ab0b9148b63db86e8a45702844b552298b6216d411148478e4a211c308481f8e42207a8f4d1e913c1489e36992230dc648964388725102e21fc8ae522388ae197436986750cf21bec2598564a44321d440c521f88ce1194017521d88c6117c01744b38966206290dc307005d48662f185c6a42f481c44252158b6616d40175213899a16442be52118d821bea3f7c8590fdd483e43f920da3d61bea905c63708a2028423852058cde480e439887510a547d689b8850a3df19248d151e982f225aa8f2c65121631b4c37e483583d608a2391c26f05b912861728672858f128457082c70e4629bc3c7c3b915691c8e8f284a115c247ac326820f043a2b7437d88850e3a20e439142c78c2647941638adf0f0e128457091eb0da21934311878f0c8228a48d6837b0dfa1b9c3dbd1db10fd1e3e30991e504820b1c56f878709422b848f586d10486193431186fd10fe1c9443886e506f60aac514838f12d51e1e3558ada8e4719342d591ee89430b1c56f91e50482090c32686230c3e184c10788d10cce198c5648a6f15ba18cc55a822903d61c8c2508abd0cce29bc311861f06e2475c38490a089431b1c368825f05fa12841b2837b070a47d2250c5ab0f6e1eec38d871f0f0e20dc42582cb09421722391c3ab23d1128625086108ce31c8c3c742c7a3ca0b1c51486230c26480a163c835058e47ac57042c7906a2b6c31e864d0cce198c5378add04b20b948f686c515a20b1c3388784858f47943318add23da199c5378ac9048e090c326820f058e03144f08595216120d656d863d0b521934107920515c2199c3318a6f15ba0b948f685c7106a19c639288510ce1481655a86230c3e48141d78abd24130e6c1ba52058da6479456d85a90c9a083c3818885110e1c7438f88390f164814537821d23de2b723c4c789240f21ac41c5205a3ca19343118613041e48045149203874a46b2900c25905ca0b1289ed13d0c2147fe20885c8a3d71b0c55a51e78c22207442c884aa3cb47940f581e3041e479c56e86650cc629bc5708ab523d619345648ae10d861b4c38188870e3e1e2c3fc88830e361edc43f872510a2188c30991fb058a0b8c1728a29055645b41bd8abd23fb0bf41b251fb8c06183c33982b9094d47e6310861f0af947de12f82fd06d9479e8f386c7156947d61558a28a3e718cc8f8c6d10dc5479e2d5864d041e479c8f7c5c723db178c56d51eb8c46187c8f551e7906a1c948f351eb876647a61bc8abc8df71b4c37d51e795b6214432685e30c6219b28f2c8d123a5478e0e5896aa3c3159423891df902e22043f451dd902e476e4408870a3b321643c551d785ca0e6451451d581b2035c01180770289474e11086650449474602782210cca461a8e7c35700ca47363d7872d909e1cb28e5c3df08450cee01e824103c60822198c3310d260cea8e4c039053a02c28e3c74710de1d9a8e2c4cd0aed470e07181d4a383042408386a6a37f0bfc1b851bd887612c28ddc6990d4a14da8dcc5190a3e1a9a8dbd1b71fc208fc7f651b7847608f47fd51b5807605b404151998ba610fc8cc45d58b62175431651b383c6081a8d5c051235546c6027826504ce088a8d7c5b3080946b612182410555469e8d39020a3570f9421051a983d209da8d3c4352025469611e82391fc20a647e251a38dbe09a431651a182ea112c8cf4fc19f823f7c1168fce9f8308cc11c8fc0a333013c8cc519f809e0914041519d84760d528cdc2650c921184316518b846a0044000827d03ea462c1745199844a00b421245298a5e14a43535197887612d28cac051087e020a8c9c5b10db61b2c3535191a31a02cc32482aaa31f11242fc518d807202c28c5c7930edf21bc3b751878482461a8c4c3d3079242328c3c04f03c608923efc86d0fbd1d8e3db88750ec5461639286eb90e21baa8c1c6d10f6a1ef4392872110e2207c2b385690cf2180437541b3876203140d9447383e60e24239514b8da61b0c1dd87028fdb112404145ff8bfe1bac43887250f6a217c1b2860d0d1117fe2ff86030d120d94431886b0f711dfe082812a88e70fc435880a10b5216fc418871d0efe1fb48a5860f08e5460603b8556a2ff1fc43088721109945f626686dd0afa1194211517b91021ed28bcc6d305fa1b0c1b6914f0df945de8aa85a0a2eb220441244b38e36220a256c4ad00f612ca8b9c45108e145c6352857ca2df09cc13a912fa25e15f28b6c6df04d20e641ba516b8da61edc3de871b0e42220c40f86fb0c0e15a28a5c643229545a632383a5055d451e2d486b30c7a451a8b3c2ff0671459604e81ef0561458e2a285a0a2c30dcc1ba86930c361bda8afc6dd08c215ea8aec6d30cba115c37d867f0ac9456e36c864508c21bdc348857aa2b30e240f981171d3d455e0be836ca2ab44dc41251538d5e19041c586e4a2a31b4c37f87010cea17f4372514f9106453643a87b6a2970284145514985ee0d928a3c1f30b7d451622285f8a28705f412f85670d0e0db28a0c6d30dfe220c38d881908a6190c89f86830ac944fe369865f04b21bf43088883227b21d4424513b85fa0daa89cc6d5097a159289bc88110fd44d635b86f6a26715ec3528376a26315ec897c4d309aa00ba896c5810ae917ce2288411094517c62f880810be5) (ReplayFast.packedGroup 6 0x43b22ffc0b10e1d172643f87b506eb1b4c37e868106c902c638f837515a61c6c05844b988d6114425684a703524402058c0b1157a0dd456986e30b92278455a86d705fa0eb430b84b9099a131c5688acd0d921ab42ff46178c32185c2be4703a2f621c22e4c5930b911b8e1c3896a8b93186430b86130afa1a5c385437581622af43868adf0b9221c4440881723d60dd22e4c6d70c5e1b8a1bac6d70c2e184c1b889e124ea2b442ca86cd0e150dc636b817d0ad102c630d85c915a62b2422b861906e22b7c36880b10c5e0dd42b48817110221c4371c7870dc50dd630c861b06e22b7c36885c915a618bc30b837506f61ba44388881102e159425f8ad10b2a47a21b8c96b0b922b4c3818ae101621c9492586df0e121bd431686a306e1492e2e48ad324961c9636a870315c202c431786450c8e2b0c5148453014211c48f087e9097e1c9456888170b2a15a40bc89e0a4971c0c57080b10dbe1c2431685b115b62b742f885e31a6517263818ae10b921c7a90dc7eb1a0321d441345c98e3a17243818ae101621c6e56b862f0da2164c4f08adb0d561b8c439871b104e340238ec6df0d460de22e4d21b0e062b84058858f15a22b242c989e10dbe2344467920d14de031493b862d0cc62b742d584110d8a12a43fb871d1072492c2e452778da202c456488d1119e113c2b8846106ee2b0c1bd863f0dd247fc253520d8dbe199c906521b8ca62b22906c62d08ce119490d8378a3ff21c43f9c8810fe545862d591fe8e072b2432e870310321c6c441920c858f0b1c8b052678d7e195c37d51618da64582924c0ed01a51c0e369870306f6492456991eb0aca19e493d8adf0dce21c4392887f24cd486e182921aa49349ec56f86d30dbe4924906887f0e4a21c493b52818c4a1a842bd527f82620d3293ec4110b891c0e381926114dd49ee3818a6f241309bc36f9208a4f33b540ca900ca26711140414d0192d61e3e0e585a48e071c0c4f08ad712d6072c3c7865f0e031b4c38047038f1e197c36980b111a2233c55a86c30e0621fc392882510e22b5c6808ad30b222b448998adf07360ddc2c09163159944ce36986df22660dec93bc6e90dce18fc3568ac3159a49a623084c70afe15ea899c6d311a2233c1bb9133159a1ab437192650c8209a451452658dbe0dd2899c57f12d62b0c932926886ef1b7c898837722660c14183921e9a031e3c32f86d3156a1b0c381887f0e4a21c493c86791a022b7c93b86e69a031e3c55a86c324f212f4566839b22da44fc51485851a0149e63c7865f0da62ad4361870311061c6c40c91eb0ac949de932896aa4eb12fc2b2475d90da1d72939c76b0e5b1cb403251318dbe18ac139827522611eb643487ac9093212443a87f49027204c3d8c8230f6149c62e985f6a4df194437d484b9096184292fc6df24bd49b63568acca4d71c6c43952698c7e1ba2933d15d159149961c79263a2da28a2930c6df04de0dd2928c26f0c59493e36f826f0cce1c2c34c8378a2e31a4c3528504a2df1b7c137866706e21a6438545639102205a058d17112d602c44f0916f15a61b5456b81cb0ac6493c3868ae10ca21c0692b8700a2e30e6c2b1516f8ac60e6c05889e112d6158c467916f0b062b0c8b89261145202dc050924f1ba545c636f846722e24942930c6df11a2233c92d925f8d4a0c14183802f08ca15f292ec70d15c1496e13492598dbe0dda92bc87f0e4a495641285a4a4a71b4c38052518dbe09d41bb524580f601fc0ee522d8fd61c6c8f1c8270b4945be05889e1249e44228b0c6ff1569450632e8700a27f1b7c8b0456395be02c44f08ad722de158a680d1411585158e56f80b113c22b5c8b68a290ac60f444b581cb201d158e3208d011f4e1b4436f837506e6188c315826f0d321a942be8a6f0e162ad45698ae10d861bfc89f910910fe158c392922d10e2491456646ff8d861bfa8b7d1e30da202c44f08ad7249e45bc415c87b0b4a1c86390882aa49f493c53783b71569493e36f826f06e21a6455a83bb15c2199c38551cd80ca47341ac52458d5a1b8a163c3bb156902c616380b0a47f2b8491dcab523af194436186faa2df0dec1cc923a858f18ac36f82c706ea45b4570837b073628a43698ab515be2b24361865d0ab102c6058827522dd02c6058916f858e2b848b78ad30dbe0dd49248ab50d8645b49228a28858f1b7c1bc83750d3248fc55a82c70cce198c5378add0426475c1e79064a49b1be4387524b84262ad2924c65d1591490e35b8504a3d7115c564478b8a8a145238fc70d15bd02c61378a6f22de2b4c36a924315c2197c8f58ab50d860ee43818885110e1c7438f87a30f1609bc537924315c22ad41dc86c30cbe09a412b86df06e60bcc86f8fa7119e49240ed80b112d606446e952498382070c09780bb06920b241a7924785c60f6a8f5c26f14de490c570865f04d228a48f5924586f61b541cd855915bd490e1378a6f04d228a413986230dbe234491f86990d962ad41b98add0452084c1e782e520c948b61378a6f0cbe09a451486d5156a0ee438190df11061c6c40c856508a62b0c2c2896b071e2b7a2acc641245a1bea2aac55500fe1562920c4c9099600ba91fc6df0e1545be36f88d1119e15f4352916f247b1b7c1bc523b945219043745239a3b61e1291bc6df242514fe42886728a7314fc34b8538a46b)) (q (ReplayFast.packedGroup 6 0xec48a1513b80964b02897c6dd225d3a2601e91b2910300e48c848758d8a49f2437c23f234921b6028917c90d71b5c8ab4869875e45e22f9c6590be50de636f837890cf06548c248658dae3a2242fc045250521662d5928c90af1b4c8ed484f8daa49d2426c6552401212e02691d490870eac8fb46ff8da61bfa096c03902590da636b83688b7716a42dd4119806604622e2c5ab0b8907ee01a81fa83ef00d40fb41f9806a07e20fac03503e90fd601b83f487e700dc1f943f7806e0fda053c031014d028e01880a2814b00c40524137808a04da09ac045026904e6022813882670114099411d80660472063c043018d032602180c8842f011c10b4219808e086210ac0470429047e019811e87f300dc1fc41fd806a07f210dc0470435046e019811a905f1b5c89d44158092105220bc049082d104e02484128833012420c47eb90ea1faa3fec8750ff920b643a882e8e5f22043974805910220123ecc84f0fb11dee427877a8ee3213c3b84739909e1ce23cbc84f0f2d1f9642787e48e2b21a438a47e390d2210a3bcc8690ef11d5643487548e9321a43a447d390d21f8a3d3c7d30f4d1e7e3e9879e8f071f4c3c1480b905a202a401c82d10051fc641687f08ec320b43b0484590b2212a418c85910ad1e76435879c8fff21ac3ff47dd90d620c23e8c7d10fb920563e888148fcf1f443f34823904621123e7c8230f9d1f1e41187c68f33208c3cc477d90461df23b9c8230ee51c4e43787128faf21bc3eb47c190de1f02388c86d0e211f2643687c88eeb21b43ba468990ce1a22398c8650d111cbe42f86888c23213430840658e620192394c72f00c91c9e39480648e331c9c03240178e32005a38bc717002d1c5638a80168e271c4c00b47bf8f7e1f4c964c88b2161486632785ab243120661da817d06ce1a1c36983690c1e1a0430490b1110621d440c856aa2831b4c8a043658dae0d921b6c6d706d90d9e36b836686d71b5c1b546e98da21ba22b4c6d50ad1159636a85648acf1b542b3456b8daa15aa2dec5a90b7916fe2d485be88e7190c23952af80a24aba956c04b25594a8e2d992a2a4ff013493f52498096492241ac04f1069474612091d0a3a7013c8e951c981e6472289ac6d92269472e02891caa4271b7490951c58dba47128dfc6df237d4b1e12091b2a333091c8cc52c584a6463a110c04f0441088e0278222844b013c1124229809e08a2212c051084910a6028842888470144211442180a21082213c051084d1c2e36d870a844f013c1134207807a081a2bcc6dd0af115de36e85768afb1b742be45758dba15d22bdc6dd0af521fe36e887ea2b7160c8ad40b7807202da059c03901650fa62d983e8825700ec09541278076049a092c03b0249035602580d481b3012c06c45df8b62177a3bfc03b0efd05160268144828f01340a3414b809a052a0a4c04d0291035e02580d681a3012c06840d38096034a05ac039016902e601c80b8825300ec0944143809a050a961c03b025917762d885dc8bb716c42ed45d98b621762102c03d0409083601e820c841300f4104420b807a082a202c03f0809100e01f8402881300fc2044407807e101a205c03f08150dce36f8372a2a71b448a946f78db21bda958c04b256149a636e9268a5031b749405229809e48a28d7c03f235d1c463888016a583034404b92bf813218b295ec4250b660f9c35352bb9abe39a40c68ef2a573189c13a82730d4e4ade26784d1005d4ad6313862501364852959d061210a0d0479152b181de4ab2957c3e508454ab604c80d2a557012c02782daa55318f40f98284a54f16d4313820905594a9622884a6a54710f422183e8a543061c0c98d7ca53f3bb40c98ddc9a73382469c818d1bc91ed636887b48b8f16ac32d86c70b8d34062d388739a0221ca2e3c2130b8d172636885c8a53b05648e747898f120b12375c6d10dd54a6e35586390dcb1b44372478190b21e028a4c45722713d5e0c68c3a9d173d64745818d1b091b9e36886e69d13097c8a44d839eae360c0c68e88a3b712fc2b345c98dca476c2e45299a53243823fcc8590ff14a662dc90d49b1346146c4818d1eb946160c381931ae91ed68c287b4a52f0c2435352958dae097c1d58364a52747643dd478591021e12948c22d19514a16942806486f30b341bc40a980ca4a14054528f807600fc28385430b41205e40b8881104a16828efd1df08d920e641c886b0fed20ce42c8832a51b195c2e2472b90d21cac032528b906221ac43b475190da1d42430c87510c21a22476c8ed0ea94a26406874790de1d1a943ca2d070228fa942c7350e51075e3b481d6a50703fc09a527f82d2050a3d1c86b0f4549ee359886390d6218c344480f90d2203a93bc7650e7b21b439e48ed90d21da246dc6fd0f751cd64378734916f0e141c088b6919b236c47683ab1199492e07c8082a41f03bc041456d82ea020a285c36923d615b2281c5030d22142a8fec307060a48728f5c7bf0fa620828f4c6d7075e1bfa8bac5a522ea205a896c6c924fd2026435880890ff131c89648498ca6184442484a28ff720b43fd483b81f6020a3c3c7d30f7d1c9617582d88e370bac16e46fd90b220ea30bc6d7075e47f22ffc6d705fa0eb41b240b181622b8431785ff0c8a191c37886f31452194490788810fd221445618ac908a211c43398281095a) (q (ReplayFast.packedGroup 6 0xe1c37454898bc616eaa43c6af07021b92a42c6330d5e47c295cc6df257147d68fa866ca9071ab48f847a78b8e084c41e87a70699485e0148023027a485aa40d1c128d551fe06f81a103a951f60a3947b821a042c3535479843e199416c547789b251d607f811c893f184c3108498892f127c30c8496a8e7124c23f862ca8e30c141399258a8df0464a36c3550f621d32a1ec42d07ba046ca1e83f2a8d705ac09354698ee61f6aa33c2d5287d51962e18216a8c7059c122835ca8c30d0c2e182188907120c20245cb8b96108aa2fc0e30062011407f87270e8e516aa2ec61b0c56126aa2dc1930235516608081870235515e1938128a8ab112c2fc41f183e20fdaa29c7e70eb53d1e02480451e8d509e331870a8edb509c3b654518bf2513e03e855ca89b03ec25b544b891212daa24c0f50969511e099801304294b7623092dca88b1a2c34b8504a887184c310849aa88329242a28a4ca87f19249cc543d8fa21d3aa1dc1730ab950e60408079096948163199204a86f10c439554358c3218ac155435b86b60f6aa19c64728631ae437b448b88f2122c316542f84a64eaaa16c15b01fe143c09b44f389c613cc353542b890212baa14c30306b9509e3ba8216a84b00ac210542381fe046aa10c1e70411507e1918124865f093401491c1065e0822a0ec24104411cee030805d00c607d43b9874d0e76506e08c800f0145505e030805d0022004ca0b54198a4a051a2e7c5cf0bed505e05193b7023550562988420a82701f42fd54118682077c10c540f8e6a1cfaa06c119277a04d2a05c3df080d50262788126a80f12d4a02c0770ab9500e04880e901a5500636b93ff06eb21143dd888706e94ffe33e868527fb42c49fdd14f06c94fe604980f501654fde1248208a40b48148f853f58496081a9f9c5c10bed44ce01f9132a7e3133429d53ef972e15145b953ed8d621acc56653eb8daa1b4c5ca53e9a51616ea9f3c68106c94f960818132a7c7038406f8fe692c313644b053e1806600dc01a8ea2a7bf08bc10d52339a26328c2e18d2ca42f4adc29d48598d7e48cc90b8858a7bb1a64352853aa7b7043c01751a5887246929ecc1df03e94f5e14c8206a7ab30641898c8ea7a71bb435b840709294f461c793cf8c821ba29e6c16f25854f2e1349264a7931a4c92c53c7860e49629e2c545022e12ec26e53c381e202e29e0c16502914efe07580d6a77b1d1c3a94e1d835638729ddc79d062d4b9e35692e6a77315142d1538d8c764e329dbc7390e954ed6137923ca7671cb4408854e900b201441253b18cfe181c2b2536384b24d8a9d7c6bb0d4d4eb603b8126a757112c2fd53a983e64e9e35985bca74b0eec37f53a3870221929d0c39924b54e7e35686e690d70ec412f88210f0e21aa9cec265055d4e6e13282dca7330994316539782fa0daa9cac70d0b114e4e0f98314a72305e49c7c4bd0acd4e361f885bea5730bfc95c91bea717114c1b853898f2a4e1e3d68358a70b1b3c35353838c1615929c0c091005d4dfe333870aa6fb19048f853018d5e4c028a5c65d22954dee1db9362a6f3058c0a153778d9e176a9bac5ab0d8e218a9b9c2ff06e54dc61e782dca36719848d9536f84ea49929b6c5e10bb54dae137931aa6d30e349b3c6af0dcd4d9612e83850bfd4d8e062866105913cf60cf81a31e794d860a5810b06e54d7e3978870a4e749cc0ea535d8e561d029adc08100fa157a9acc3df0a0d202e0628661254914564058514a6af04c4364878b89761e2a9aac62b055d4d4e22b80c50cc2129a9a8c16902914d3e0788498a69b0914113534b80f201f40ee534982e2077403c835ca68f01ec2025345887210129a1c4c50a094d061ff8500a67f01dc25b533d82ee0d9a99dc2ff06694ce697a870aa66f0a8c316533582ca050a996c65d22824cb495253338e8e1c9a998c0770abd4cbe17b836aa2ab1b042a291e522aa168a996c1a90b494cae17f86a6a65318e435591f0a64f025c06c532584d24c6a991c273264309d4920531f8126463298ec20105554c6e1cb91bea6330f8c20153178bc210342ec5315903e159a3dbc7b70dc94c4e33285d8a623079c102530f8c9618b2986c3df08414b2e965887a900318ec2a286b109760fc426d846d0fde2002985c17725ad202e4058730a613198c365843d08961762983c6630d96177c2ec82470bf5032e13880cb05b94c161238220a60748842b25301871a1b9297fc3f30fa2019297ec7f90be5201e9358806a5f7059c0a152f98056108a97bc2530bf14bd63119264a5e70b7416f826d04494bc63cc8728a5df05b409252ed84de4962975c2f706cd4ba68e08124a5cf190437252e587e2151425d86b109b54b8e389873ea5c304dc96fc7510e314b762bf84c70ae94b6e31f91f0a5af097c96b52d9a3ba47c296bc3870dca4b563818368a50703bc06b513988ae4a0c89c52d38ff22072968c0f903b94b3e0d085a4a59b14742ae52cb8e421682960c4bf251b114c2b25283903a1fe4253527d8b0a101a93ac23b239d4836124820ca403115c2b251fb85de0bb404151f78ffe206a8f0c4530ad1476e26685748a271fdc4048512a3ab03b406b51b384b221128d2c3df084946463888718a30b114c89c40a9806202a28bec26f2419142e36b850a9093114442451798cc247ea8abc6d523c115663688558a287) (ReplayFast.packedGroup 6 0x110c61540038b66191c34783a50dee000c61580812aba0e4c2d885b5044a304c1ec8c5c985749f42024c138c8e0e9434786f72aba000c1c986270d4616d460982b11856092419a8208985713ecac783d92b15304e35183a50c8e1a3c37b955d00060e4c2d982992ad60cccac183d92b090e4e31386a30b6a16cc34782af0556123cab591af066a02041044003aaba191c34783a50c3a1a8431385b10b6a09e437085f12a560f6415782ab007203c460984d7296a141cab480b302d6008c04881dd024a4e6c0ce830b0406088c041955f085630940018cbf0d46189c92c8ceb194633f41c98c508f671a8c313925919ee331c6818ca918aa0e4e15d833d1931000e0b0956506b21eac3d787b30f8220542a7850d028e30ac1c9800302061cb462080e117b13096351862724b2332c6558c93199a310c15d83631515304e3518627074a191c15582af0b6217c4aae868f0dee16d4612833504120204a25958d1826334c60885b10be20c3c67b8ce12b271364aa74c1399aa33ac1878c12ab230cf4a7b558d8b6217c48f68d24984b191c31383a5055e03c4155955d0d1e1bdc2d885b504f21b84abf958f02d65544a3581dd0616008c07e8225033a02cc2448c2499330d8c53a4c25aabe30946158d1a984b189c30e82d91956324c6668c2505760d0c53f4c2b82c20d643d487ab0ea21f041c98133067e0d0464c43939852306c6158363072554ae2d883a50be255742da8c6318e25604ac6954f2a562ffcabf958f044a562aac7c163020a049aac6c3a52aba16c4323868f0be231c46318c5d18d2560401e823f086600dc0b086a10b6a135ca5a85072b1e0c2c101812302420d643d988150a9e1434ac68c5b05d6088c0a3958aab1b189c17182af2ad25632ac7d4f10676562aac6c30b02420d6490a87af01222f6c02180e10e59562e62c85b10be231c462e8c1d0682562658495878bc62c2aac2c5b10be231c48f6c5b123d9560eac18c09061a3002ac1c30f062231eaac0cc6118ba1a8c3478c570666552e186954aaaff01f410192c2aabb5574abec5b10be155ee24480b2aaf308e41198c72aaef10d46835575aaea06540c58bfcaaeb30240c38c46aabb0f5caae5571aae21c9aab9c0e31791506e39587270e6e1d1ca0d55718e8e047aaaec647074a189caae83d5055555ae27d848f081125869ea8960aabb191c34783a50dee5574ab5956f891212b2ab6c033006e3032ab5c62707aa0abaab0d5611782064c6045561832a5582aaed545064e5572ab4c01f00ce02caab3c3272a8955761d2955caacb011c0218bdeaabb55746335563812203528d6d1ad044955860cb8baeaabf557c663822f1951557e11e82331921548e21e9522aabb339c6928c11032a546aaadcc63030e312aaaccc67030e313a5fdcc0f0a1e2feaaabc8450f760daaaaac15102ae30cca788c12aaa7269c5b7817b163555460b592c28ec31d843de554f8b6255365b985e316e947b68f68adcaa9716e456d54f182c653c2aa4c73d018d551e3b28751026555162da9502aa8745ec3cd5541892a54fe01180b2aa7b310c61e831117f954ee2dc8c62aa73054409a553780920114617553580460492a99c6950d4216c42d984230a7954c62d885b5044954be2da952d849a082226ed1f709b954ae63184d918d154a60bd9527897e159aa92c5b309da101aa91c5b10b661474212552189021104202551f86823072a8ecc8f18320c4466d551b8b6254664dc85e3137d545e2ca9515888e501a4d2c16d2585268e2d889a287f301943e883f8934726942f189a2aa2716c44b485e312cd544622080f5090a12daa87cc6b2a1b2f340c48c52aa17089416c544b81ea512a978d2f105d1542619d82d8aa0f03d425755058eea1c62a81c24b0411345e62e8c5706222ffa61bcd171a56143c61b550189e24f32a7fc8210f0e0d9aa7ec4570ad153ee22494f981f612d2938c43f24e1204e1ab88130a9d53de39487b1233953d6309861b05b9204621783dd09b2105c2a787e5102153ce0f58308a83305a4a0c54f1820a0492938c24724e114d62dc891c8a5b14b429a86a6a9df091411254ed820a53ae0b18146a9d3078c10254e781e64632a72c2c320c1538e104833b049a176aa70c16b0249537e2ef93050bb13dae7b58d99031a3a7aa6ec6490561536e6e5904504fe42629a7c0f9269d5366026804b038d535e92f94d5a9a648f292fc6a524bd534e315827304ea44baa68c6c32161533e125820ca99b00a410454cb8b621b3c9d754c98a0e123c28253af898a4ebaa63c7b70df5531625f94c090eb16ac43a54c382ca0512898c6a50ade44c491e54c1a3e247749004817902e4802967c4570ca618cc8f8887910e221ec3fc85630e42129c9678568a97f00a411054bd8b1e1c2aa5dc167029152e643c94b7906219b292fc57d08ce497a0ebc72b03ad48de91b862b247952d62c29134a967160489a54b188c2484aa57c737014552b607282e901461cd43c954aba16218241b254a98d9e1762a53d201103e529643d86e8a94705f42b354a18ca218d4336549f84ba0d92a4ec2ab05620bbc05953218d4a51c49909258a93711842328404a9330ffc1f454978d320ccaa4ac6330dd1524e17f9167066605b409354918c6647c43558aa4a91f20b4429485d8f062172a46c2b3055e0804135802ea917)))) (q (q (ReplayFast.packedGroup 6 0x3ac47bf810d045603f4010801b195e32c4afe9061045a40b419486cf029257bcaeb808303b63f8aafec30b020a3ac47bf805f00b603f4afe8fe3030e04643a3876703aa068c84655fd845600a48e982210616008c8c495fd036a57fe07580d2abfb0ad40828eb11efe017c02d80fd004638ec9cd81af28fe1d043a48119031a36b4afdc0f1231957ce18581051d623dfc08680fd195e32c411c823f205a4214af98328abf308ac01495f9213608ccaf555f9845657deaf785f6abeb034c71d55f3abae57c61eb8fe2abaf059c02f805b030e04643a3876703aa575c2999098abdf112484955ed816636b2af5c22520c157a62569092abcf06847bf55e589ae1364201908eabc70f7c21c8402abc3022405255df84a6020aaeec4c70af5576e0a9823f02660d5caecc7b10eb1575e0ce819f02923c8aaeac43d0841574ea018e3aaba3024407480b2a32b09348ca55cf820a051aae6c4c70aed572e223855cab9308c41169085064e40b2a1bc049286d571e00d8021010557160f38308ab874704093432986520c6c35355c180ee01ec2ae84c50abd56fea3d9594ab7b111caddc0f9095d56e61f08404ab6f111cadac51d08414bfe02483dd25fd56ce18d8208ab6304a418e832b0d4d51660ab9458ab5f024c04a862cab5b111c0b485210aad56ae2228406ab530b0c06354e9848253a2ad3c2bd018d569603e814883fb00cc0fe49bb836a500a4c3c98712ce0e044dd441587ba170c20a55a381d24632ad0c4c50a81567e01c80f10105567622384aea8671f5c3f042d1874e50ca166c2cd05a218b2acdc50f0269566613f80a68f8b08c43e25597888a17eaacac1690a420512ac8c0472b1b1ca4ac5c7b106a9561603d8079080e00b41045583846e0cfc1aa5581804e03528c0c07b230155e611681df03f155de04b82cd01a94c3621c930c8fdb03ec3f6555d859e088c01280d4aa9700dc219872caa57110424084fb080551fe04680c69a830cac27e89a490cf219c6a0818b1a9949f693e819703162ecaa34c209055520de2878c38905b16f44168836a8c3313c0c58ce6a81333dc0c58c54a463189c9184817897a205a9c3d58318ee332c1898c0497e3037c5f852918856512c1ca52318562312415749a38d421a3c1f584d90a0e268a659c4f12b1d326618781590231311e0a780ff02651f1619e83548f8716c4aa783f10f83178c5a74395aaee34920fad5792522323a009c01303e90e4e18993d883fb1cb43a5811a8007191c1d2862704f21b84aae80032afa0e4c6598c47055632640fe815d0f86546c6638c550476039c9188c39270e0e543e287c10f2e1d9c174947f03aa0ad45fc819d27ef03a404880d0a70f0c2c18794f1183148c60ae85b10206067c0ea87650ea204cc1a091871951326632383a50d1e1bdc64c818b2896339a64cd44b189d311e65986a30c4e0e9492c85b30c8e1a3c37b8393185655f4001955d0c4a0a641998c992aea48c4a8094f119ee311c63d8ce1185233ac2dc819f165e28340bd8b8f0b02484c9f78b8099335574abe81fd05da3262659d57d00065574323868f074a1bdc31382af196648c493ecc4703122f02659c647074a189c15882af049255f4aae8cb299fb00f401c82b08f87546c67b43938856020403d957d00065574323868f074a1bdc31385b50f8633f40ae927d055e0aac1c9820906164fdc0c58c551882312c11f80e7006e50240598091270e2f62a04c489189d4fde0ae807b19ee32bc67080e7006e4fdc059848919cd4fde11f842b01222f9c9c3c043239949f61d280030f8655d403f807b2afa5574323868f0dee1a8c9188c4703122f0414c8333024a4b0c01194b5016548c667e95750d4616cc347819703162ecc62a82992ad60ccc61e954b189533f6665818b18851f0e040957d2aba1f0c659c1fd19330e94abe80032aba09e4370951b0d46189c92c85b519ee315464c8209191e0c344ae83631a05326667b86a30b6a1a3c1858333072a4f5c3e28bd30e7230960718c138112028a3e1c627074a0204abe80032aba191c2da82790dc20aac104830b03fa0574a8d8cf7198e08ec1ca93870f8507f6a8d8cda800716c40fe8c2524625574323868f074a000c37b8c250d4607f4437833518920f642d98c1318c656046384c498b6a4fda612c5b30c8e1a3c1d286f70006304c0fe886f2ada1a8caae83350c3a189c2da82af055654bc104833b00f201f4115855f296a02cc04882db184a512c3d995772a36304467381592aca0c3c0c78c41187e31248d7959090df05bc278855e83fb191c34783a50dee000caae86270d4616d403d807f010207f443782af055602cc104802328120cd2437c44707b2319a0fec003088e10f4225842b010216cc323868f074a1bdc609955d0c4a189c35185b508d6126464c833504120aac1ec8c6318ca345c62b83dd18e209e443785b903fa51a41fa4c9980da01d42d986470d1e0e9437b8003182618942238499015a485407e85850aaa10f4225842b010201fc03d955d0d4616d4a80958f06664f5c66986950d421504286861d0c4e16c42da822505b2557c3d986270c3a0b64351925907b607740dc819d19fa32bc6598be11922310419e82c3193133f6a9b91af1862054c09a8cfd0eb200dc002877d1a0a33e4a308c9aa35f03845f84cfd8e5a1d5c09a8c309827) (ReplayFast.packedGroup 6 0x7c47bf8fe3030e104cae9909b0436425421b95ef00be03f40118021003603d440a908f09b207f40248043212238ec21d80830276034a40ac0f51029104e06d81f10042006c209808302ca3f8c06f80e31c7636b44069098882701fc20945d78bae105a209c02303e2104c6d680db2132203471d80df1fc646260db81dc901b06eca01441381b6038c06e8fe31c7606d406941f1aba6426c10d90952bde3ac407e802b1e4607c4209908f09b22034286850f20c35814848480d886e4182209c1f11e46086c84a95ef1d6203f48c4880d1fc6104c08d874521261d44af3885e8827104c22090928827425c01584132bc94626015850d0a1e424421c8420901b20340f895d32136086c84a95ef1d62424421c843701fa00ac83084d7080d418608d92890a9d20360f88f2304364254af78eb101fa00ac406942d0ea61d1c08d90972126110424095e4902b008c658480d9e462034ae9840d0052474c11285d90d321a5c087480da0c24acc1a191888baf17042e195ea856711ac05241f19e463ac440a909105663f8c0f8908f0bae50920f8c21b212a143cae9909b086e57bc75884d907ba07c481685b907ee1f5c406854ea84b424c22095f6996312140594815902a10ec84948159d620acc7f194250a1a3c8c02295d32136086c84a84372bde3ac4019805f01fa008400d8cb1026a1d643ab875b0f621cb440a80db010605c4842854f022e0d62658cf231d6206747bf818d035656d22e7d6090269086e10d9091087a50ba10dd5f11fc657bcae9909b1d62017c07e8023009210c484984472c02086c79181692b8e036c0fe84d72b5a426210dc0231d6257c47f190932c02111caf795d32136017c07e8021003600a46578cb12bce57d406d80e30b9e037c0418dad026638ec0ba87590ea642143be874702320c2c188902d040a0a4cab182b52c060b5410d5603888e122c25755f5abe23f8c84995e700463ac4b0095f4abcf0674af35601832636b484b957b81ea55eaaf3c0232bce38ecafec0ef01a5086e83085c3043557d6024805f2ba6426c21895ef1d6200ccaf892731fc557c68499477888e51daaf7ceb102b242140ab95f0aba757bc2fd55c98f620d62adbcdad031a3dfa159c1871efd0aa6154861b056556d6ae98daca8b756dc84c43ed810e064c02e87350e8e02941f6945aa8ef05cc07c95c6a85f00acada9098a7e701dc1ae45d781f2424a209c481212507c60a7803300520f740f8850f008a017c07e80230e8a1d2c3ef87510e5a104cacd80db017e0674afa45cf8042006c06d808302ea421419f908c8b9b122484b432f8ea204da0f8d4770616082202fc05f210a08fc84d8237205a08c4830822b005232bc65881f12c2e0cba0f8c1f100be173418183350d22043a0f8c02900be421411b902d0456082202fc1f1213608e4816802904560824115802903e2426c1199061044a08e481680210036008ca17924109ae017c07e8caf19620c2c18186bb02420ca4a6591931d62175c08e90910e8a173c84a81750aba111c84945cf8ea21734791805f01fa566c0ce859f213107c6010801b0052008ca179241045632bc65893f31d6207c4848843f2c164184116902d0412173c19453f3824258520f8c0290b9a3c8c11595c90616584c84a95fd211e08241ae902d00fe4fcc0f855fd845611141ae8077212657dea159096ab930444a1784d70b9a3c8c02f822b01fa008c08e87450ea257dc84795c9212a566c0ce95fd06ba01dc0b880d31fc6579c71d55fd8042006c014802324820c0c08755c9888a32c40ba95c92bf957dea1785cd1e4608ac65895f7212a05d4afe844b2b93584c2fb9429299550beae48eb12c1a5804185960321221734791802b2b56423cafb942f21295726b069601060608ac0148caf1962042419595c90d4e4184b0bc5d1044957de287805f28ee1d143ef95f6ac1b580418196030b9a00a484d960d04721a5c8168327021d5846a01939aac0f008c8c65601845600a4b00909b0472581ab00d6112c06424411596132c024252b0ac16d06b958062e68f23045600a40158caf19620824816822d20c208942e085d123823ac40f89600ac2705d41ae41f187ba018c28784170fc21d1c3eb81f0ac23580c11580290d1658341ae807f0bf5583e20b943307ed5836115909b0466418411291d30bb1582e2e98224ac1314342105607841240b2b01d6072c0608ac6578cb121264264294919700ee50a2b03c02b2c0b424c21d8420ac07173411586910d26580c1ae816d021d580e348868b195e32c4194902d045a08e48309271213557de031822b07ba105c2e095f683e3018c02f947709b207c2b00d5ab211d57f60ba95f988961572aebc48f0165156e0ba844b0ab5551eaa381d48b9b08ac2e6908502ce575aaf4c021003611049254e8981e202ca2e6c1051d623dfc02f822b01fa00a40158caf196208c411b823f20c240b484d82250ba61744848947b06761aecad5908f0b9a05a40b290951fc613640c3943d08d657a22e6c23f213608ac014823120c208942e99091005608dc8168caf19621744a3d833b0d7656ac84783dd0616170411081051d121734758806300be03f4afc909509b204743a287df082e14340a4909903764e6aafcc23f213608ac9d555d7abae0d72af9c119238e0752aebc1672be6426cafc830b020a)) (q (ReplayFast.packedGroup 6 0x198c36585daaccf186431582b0accb00f401c82a8acc7509c2f8566182ee05f44d8565f8d0a2112b2ec0a10c860a2205ac0f30169596e1248206acb33b346e4819320053fe632188449e5f066480143e187c211a2723cff91c8e3cbab2bc4bd2cab115c2b556538ca619caa69d4d324be4962b28d23d0c4618ac38586970af9593e75a8f87031a36d2b26c47d092218b2b25cf8f1b7a06247f956499f223fdc0c48dc0ac8f06540cb8d5aac8b114c2b55643ab5e02cab20d48f0cdd58fe07980b8ac7b184c31084949fc7393480181a51e693dfe7bf8fe29b0b3d640c88d849eff36b40c48f7eac773fac75a81871f0d107e028841f005d58e60b48144ac6f0abcae882d6ac6b0abcae8939aac6703eca21563185b24924170562fa37649fc2a0562d804e034ab15c305247958a631b828890c31b5425e8860a607484425f93031105525e3459496a63b099c98e562784de46fab12c105028952eea5d814902c60cd2b11c6390d5616f2b10c4610af1487e3528303243e15f2b0fc02d07ce57c22ffc6e50e0617fa3c4c2130f125832aabc6d72aad587612985fa8a1705f492991e50c12181c33f850aac3710fc2105619804a099ca4e561781420e246cc52a9816e024c932482d8c62178c416960c8f070e2c12c82e522a64aa43c1887c8f6f1edc8585615a90e1c0c9d1560d8bc6171aafbc2f706fe4cf2a4fc2f706fa527a409c1611025268e2a189a2a6031314980558b846e562a1f6c15707d94bfe21692feab6305b4ad8546f82b251ba9e9c64527a54af602892bc909318d4424515788a6455a8a1c6d72285560e36195f6a8bf0544ac1481182b62042a2ac15128bd4de60829378a8a3094ca2a47a788965142363c6c70f4d4ffe30293fea54f185495355f585fa57d2af8c6632be115b6366856cab6b0554ada548982b25222925c04d249556660729598882b10d420a559b82aa566a847c465211d0e4e1168392aaab057caaa555d81da5572a32c23328c957a636595e8abcb05a4af244838892120ab05c1732b95224e2318892ab67092cad95597849a565ab04c2532c2558162228404ac07091cb0553d9845a4f62918c615246130960c48c24a8af05b4a2b45cb887e172a43ac65910e9505621d9414a7af09249eb485f829e217a421c6d7108504b60b5812caa9355243c855a38122568aa05c4392815558e0749562aa4b110ca9254278d96509aa5ac6452969580621d92aea3a3078c8e851cb8872472a963c03d258d57de1d787bf0c2d57d612e83af06c957c636594de9c8f0694723541d86065072af7c17b0ad157b613282d8abd715a425990b08bfb17f430193fcabd31654a13456d8cc6509c29885de849f093c2b655e784920812af2c527028d0cae0b692c30656570aae9c0f5017113ae27584ff0d4d56d62878103026d56b6040807f044255de0148146a9ab03b406a9577257d505e13882d5257d1ceea0b873aa9130c4408f5477a60e17c2a2dc1a128fd51163098623055550be3cb876aa84b03bc06a47ed84a21fb2a11c48109da578a658c0f519615076180802ea80b078ca0e534587be54aa257c0ef095d4cae25685850e1d4c06a228503268a14f2925c16524954ace36f932aa51311442365203a40619ca90bd30105ea4d7a8edc43b08450b7e03d940485af0b7c31182d685931954164518184ca0baca7a82ae9117222c92951318af215ec266859ea1330f4419a45d78bae125284ac5b3080d424631894888aeb13342c78574a11f134c2bd50618d4a44c4a6a4f238c66521a449c0ad10d309ac04d481584be21a22ebc649231a125a2e7c59123b517360a794228827049ca65812485670c441ac4293810e0374052421b852618b209ec01503ed04360ef821480bf424ca1c805f01fa00ac08681051efe3c8c022813d1fc6067c0a890930b9a38ec06f82b3212a104c07a8dad0062173c84885d72a721d5c396842d0436423a2ebc50d230213c484b45cfa1260acc84a802b28b50ace2eb813d1fc6173471d80df212604340828f2302a23dfc0cf804500be03f401582b32122425ca95908f2a961d5c2e742b3827a3f8c2e68e3b01be04340828f2302a23dfc0cf804500be03f4acd87572a960acc84745d7827a3f8c2e68e3b01be424c08681051e4605447bf819f008a017c07e843b088e11048489095211e566caa587568b9b424c07785d71b5a1734ae845d7821a424c20990950566423c0828f23027a3f8c0a88f7f033e011402f80fd0056038caa58757026a566c28690608827008400d816f088e020a159d093021a00ac10dd52b212d07c621e8082827b424c086816b020a3c8c07e8021003600a4a3b80f92bd24254041908f02aa10ac224843b2136424428783dd03ba0674acd87570fca175a086c05f01fa008c010801b1d6200ccae9909b2bde086c84a843703e23dfc209810d02ca424c07c95e90106423c21d84d92122012497f81fd08d60634af6413b81d6571a086d0931d6207c47bf8fe3030e104cae9909b0436425421b95ef0066017c07e802b027636b4044810d088204f439381fd0e6a0accaf2413d8042006c01580490086424471d80ef084204f4041410d882607c408695d32136086c84a84372bde3ac402f80fd0042006c015908f09b207f402480431126424471d8507087603bc3458083282a485c210413b9d62) (q (ReplayFast.packedGroup 6 0x53e24e6c9d505ca2732bc3c3bb15d92a5e3298655152d5e162f18ba0a3eb19448fa926eaf07209c4129221226e4a3433f91e4abbf1124aef57818c8602848ab577f895a448abbec59325b95dee31985a110e647c226ed149022e12f426e5779874a52cabbbc58b22455dd633c91f0aee71184b6054478eaa1de4a235771810e031abb7c29729d15db6011976b80ee0492bb4c0f3092d5d9e25f9200aecb588c945d28b26515d8e41887baaec3471c08f575f81fe07f2b6dc4531089142e1da850a8edb08b43b656d18d465b42b59c6d52d655a2e35696daac5710d4b45519b8dba466a797c1931e5d09ce139962aa71b1ac49c646578d7e195a9ccc6d927314ea631e93a8ab67079cad952178d5e485aac8c0352b215c961759724aebb01e42fd575b8c8e44d2bacc1e729c55c8e31d9686ad530dfc1c18a2ca53f4a7c81240c381320f8205fc4510ca6129c25180bf01865c8a3b1c6cb2d5106ce0e5817710861d8c0d957578c8217fa530c37d14c15d560f48228acf3039cb3c538f82f64e3aba9c5832ea31914a18521ba4361682ba7c3f12e9b21e43f79288a66301ec998574b816e119c9095431874650c28bfc45122fd5d2641385a0ae8f1c0c94a533d85fa0eb499e47fb8c9e19b23c6c3ab14e50b2e33185db2d52083c20682cb09521fec3c646718ce20b2aba2c6db0d9a1a9c2a091bb02d25d0ea3d8142a52b0bf494a540d81fe5032ba0c25f06c95cfe31a965290ff21fc30c9134ae7b099c110573b87be1012b9cc6350ce55cde328866cae6b19747fc53858b224e12a17d42f03a95cce0ba83da82471aec28085050802048ab42c63f2d095cc62d4863b2e595cbe310849cae5b1b5c32f825f108958661009618abd71b5c12e8637108945ae17e817b22d657aab95c4430a1157ae1b686090c1e57aa091c12301055ca61f58508ae4f115caf7572584ca0aaa40cc4370e55142e40c914f0a155c8e2079190ae43472c283411da66604723b6c1df0eda07e2b8cc5812b9959160bd9644ae0f0974b8347b785fa0ebc2fe86e52e321edab8fc37f14e14fce03c93f2ae3b1b3c20e8536851b0a3414d862c89b716a41f884da902b197c40a536385ca4d8ab8dc6cf0a754e1636e921f27094b561c396db02ee4b523dbc5fd0f6d5c66438860922f6185a9c2c5b1270952a633294a8ae2f49ac99457158216052a3dac7b506c917fe1c285feae27188416d57118c265c4238dc6670e355c46a21849d088212d29bdc25905ca4deab87c07705e15c360b881dcae17013402581bca7774eec43b57098c8e58d2431c4bd05fa1b5c4315385899a4e12afac3832be958d61759634ae0f1944ac1570584ba560ab81c13f03b2070298bc4510cda4c5c25157018c6647c4438913724dd5bfea3d814aadf713342be96fb23895bf632094c68f7f1efc1b648db9086236c2e356fb88c21632b6ec3872dba5b6ab7cd18705b1218e8f48689110a1814431538390ee21c4431856327054b9e12e838525ce1c0c1b256f782565bd61838372ade71b5c12e8ff88b9f11842c185ce9ff311447fc52378b22497c91b56f18b26535a908c85709664842b77c65124211a2636a86fb110a1a24441565f8706097431b965eaddb0bdc18c56eb841645629ffc64527fd550e17b825d03e60dacaa18318a7fb0ecc32f825f27f95ba6172866eadcf218c40d8564adcb18ac16e4575a97a18842ba56e38cc2114442356e1903a5a0e22b968291db23b409c56df8c460abab6ec871226e45eca55566f8cba1beab08c2eb2c220aba917c5ab2cdd195e32b922ea9ef08eca7b56db870e1b9ab6cc20905514b9e1c292e6adaf18c4422555d84865572b6ac3b12c295b4e12182f0ada31a3c9638332ad9f079c35356cd8dea42d2b65c62b08ca119c67e802ead9302dc04a857aad8f1b3435356c58b2247122ffc25d0bfd5b0e18f86a6ad8313342c7857cad7f164426686dd2d26484ab5ec03d00760ce2b5dc667297b1b34a5e562582c65892b5cc81f23094ffe2c186f68d13218c91093828c1b1b4c30644d3a502134c2bd460d8c1a1a244318787110a52aa306c60d27fd46ce22b91b2ad6f110c2af56b58a7614e42678422ad6716ac22b966ead631b6c3339250ace71b6c333919aa5b34b648a456518b265942269c4d309aa59cc31656afa5be04d2b56c1991ad95aae20f94dead53198c2ec53998c8e000c9cc511da1d61bd488e517fa2fe4a22b53c6cd0cce5a8ab52c83110510d861b08844ad47165438556a18d9a14dab4fc0eb22755a76033802ead371e7c43e569980a24adc296810ead2f56bc05b5695a3ba4ca2342d17b0d095a4e90f96918c4a1a9ab2fd65f06d5487e180921ead1f507435346858c1a1a141b2568d82fa05dc4d9568b8b720fd2b44c18d1b215a1e1f89288ad0b114442256838cc22112b2bc17b2cad5a0602780510bbd59fe31582ac8ef708543bd8756acfb114c238567b84262132b3cc0e30ce6181c23856778202046226fc033006e137aa9fc0772a7d59d68e0812aa52f00ac0169296ace709c4136802eace30fc4229863510071fbc23644db89b61cc64018730acdf1964423566d8ca619b2b35c407092d58de011812690bb2174339541380fe504a3e7c7cf0eb1523ea47866c940b05ec502563584ca58dcb1a91d105554db68ec8831058a19bc107936cacd3) (ReplayFast.packedGroup 6 0x45b452a915310ee1abc368937517325cc436186c9173a57a45be57318da245b452a91530d5e0bd49c156eb8e1a2e74b758aa107722c0ab75c39b28e245b452a826f2c4e2b5c4da83892dd62d2495480a115ae29545cb820b03e63662b75c9b515ae45b452a94b516e24f1cb758b96a78f4f1c09547258cce1c92b8bc1792dd35ba42b4514ba2962d82b74c45716c11cbe3558b968e071c0c37246eb85fa1b4439786eaadc32e742a28b86adbb022c01e803b066d0cae045833306560ce29dcd2c70bbe5e4c2ed47038e060daa38ac1cb2771015e3a4871500ae046231dc5a90c754e5e0be93972d2b1a1c2b35687acce1262b42c703253559ce32a96e8ace310fc211566f80f20342945c17706d516ee31c928b0b7555363158494a7cf4f9c3c754a387aa0cc29f3c87326514e4614580e505090a262d280e701c60a22259d149096659ba985c3bd077224e2973c4512e614b5e88481a91cc94b568f4897c905f09744175299a2922da21b4c3b106d148661c389b4a3bf29fc1d78a8aa337494c8f2860927cd45fe2c9937ea2c7097cb4147fd8ffa209a31dc3f10c7645fa5d4d299207d0dd6369865d08a20dd2431c3af160120161d78b029003178c507478ba46a2bf235dc5451709022e04586f924311a063618b008bff18c496b45158c620fc422991df23091156361886286c327cc9b589d2868b0d8440e42cba3ce4522130c65124a5022e045826116c10b2617282c884c30984045851517521a4c165978d16290b2e3c586bb16ae4ca4438856305962d7425e94a285971e2c35d8b570d520b2c994887b0e42266c0e593b916b2163cb5d94bd284e193434042cb82ee266a130c08b100a27ea045c51517522014045826114021aec503878b0c7227f49948879106259b42f18a0f0cc652f435c89fe84c3201404586bb13fa5b7428a41cd93964c944f9408b81161e2c28a86390d765e5458d8b29290621ec390878f1311022e3c585150c721aa42ff92d90bfe0b2c28a808b175207345508b03075a0bf45c4868f2ce64b9c52a41cd8ca61e2c31c85a906161aa434586b9290621e443b887110f620c43d1917b0e4219ccb3685a50bda178c2f581cf039a09845808a7f15fa163c9bf42618ff21b441d682fd2eae0ba43ca87ad0fa61de41ac826106da21140d08455082e12a2130c2fd075a183c13084a7042e06941a245ff85961e2c28a863901162ea435d86a90d1e2a6457d866710022dbc8cd85ff1491200635d86a92ce10b2e28a8ba90596097c3c585150c721b442d488011752022c28a878b0c720ec4354930b135e5dcc4da86b913592006b7091488597194c3c586bb0d1603141d8825f10021784165954c900318e4b36885324d6522c4d346b9a90621cc8b14515975220143c585a90d721aec3548b77142220045c98b9b25aa4dacb5d8b35170a12ec2a28b0d0dae0bf409886c90a294b5635c8a110d262ab496a978d16694b5635c8b67161a2e6c0d989c090031e2c35c86bb16ee2d9c31885a90ca64b52045cba90f161ae435d808b16ee2d443189391155a2d9c32984510b522e6c96a880117265aec5c253918116201435c86bb16ee1e2c5a883f10c622d9c9c887f50fd64a229c8c6b910162842045c8050d764e444fe86bb16822d5c22886bb0ca61e2c0458a99018a129cb8b87f481171aec3c586a9056a4dac58d8b7108a2194c31c86d10b524b6c43c887b0fde20c4b4296f30e4211c4b9f966d01161e3c2f694acace34b3c5b853918f161aa49c8863916922d841f8974d25b54e469c8878b0c722ea4a41887910661fbc41896712d0e18e4a41887b0e4221e44188b3d2cda458c2f18b43169e163ca1356878f160fc49c6968708ea11b40f7809d0c0e19cc171827f148a0e8415456718c722d14b438b5ca72320143c59695272227e4994967110f14e469c8918513252ea64028a130d722ea43c589c3265221ec390878f17395d3e2f187faacaf18e4a6048058f1616a435c86bb0d1620145d48b770c622d9c32992d51726164c9bf9427155a2e942f1966d10aa481cb068b0ca5ab1b5422b9149103a1fe442284a704ae02ec98d8b3504be0974556871b14b920163c586bb0d5218e440292d52cae5d3c5ab9329298221e425f883116d659b4af4954cae9f1aec3c596570f1618e4994887910f620c439096dd16c25d3c2ca916316b157ce08081572be55d3e3c5868b0e16509c3268b650bc619b2b6ec78b097a18e435494c0acaf18e45b78b8916ba520c329887910f620c4390866d0bc62e44af4916316f54b5eba79482a5ab20145ca86bb16f21e2c994887925aa2cdc438856316d2595c4e152d58f1618e436885a90d264dac1cb9259155e095cb418b68900b201490cc6b90e1d2016348868b2f2d1a06994887122f621e441886fd0c722a544cd8b6525ae097c1c385e306d619bc34082bb24311e2e58497890d762dcc3c58b8f097a1aa45b1863329811e2ebca8b2f05fa5e24354878b17461b0c1d796dd13711e2e35d8b730d164b54552866726fe52f42c98b971702283409886c922c620143c552d58d221a2c96a8a0d2f2f164c8fcd1f90e154b56bca8b2f04be0eacbc486a925aa26e2bcac6932f191ede36187b6a287158c8bd9142af2710fc12685faaf2311842be578f8c66520abc6c39706e55e2e2908554af131ae45d049d5888e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcb4e56f198362f640d28c3aadd730f4620827f17653d5e7ab8bfeadd3112c2fb56d7848648a2516c6150c4e0aac5168cc6ad9b3304645827f179933361f58506981731f46668311181528b634786a30666336c6478cf7061a09f4516569b890a1012212c5b10b661494212569389ea5942a9dd53b18ad51be188946ead2319543278aaaa39f074c8e7568f8742081a18ac2f707020c52b38cc0309b232d2b2ec247245117d603d80790be959562d885b32ce1481632786ab240958be2d8962eaca3110c84a562f9746178c5d35629820a4ad214bc5b5052e596ab0dcc8b0b72342aafbc6250d4218542d9868f0882110c24d8505081152f65fc8d03057e331a821c30f0622410aa52d33127ff111c25a53fb93862b8408b8b78a573022cb5e92b8a793038c0ab819303a9483e223920ea77713149215365a7761b92971c5f3107221d28d9c6cd099a2e628cad74922c34884935928d0cf24b6a8a5c06d00d2157289dc6630d965a025cec38d26d25a6c18c4b9b807a46525ccc04d00a215025cbc6992c5d032697180c897130bac1564b7dad9a43225b8d6510d321a948fc4b61859a44ea5a4c341043107c602881f0965303ac9f983da96072c0c1dd83b913a52c0e53f83bd13dd2b5e2c1870e9543191c37b44db8d62136a52ac1171dd5281eb608621297916fe441914d110a1e744438781106618f412e82f706fa1acc0f993a90c2e0a1418a9391063216fc21a823d253926d636a94a70d065a0a162c65b0589172632f85c8923309a49e486f68957115cbb392d30955245e0c98dc2900b4dbc068472f83423962375c4bf2ca9183632397788a2f18d432a82e510ba59721a8c475173602fc3868b9c817f02fc594880523662e241a8851724d22dc228bc47517360d448d98b890b06145c35a860c8a2f46cc5c4847517360d442c185170c1b5d4456b4517a3662e2423a8b9b06a21cbc9ff837b0dd62e744da80bf16520bdc3068b7d0b9e281cafb914f0a2d1cbe8d98b8906a211d45cd85830d22457a1a8cb490c6a11d45cd91b317120d443f8872f14aa191c1d294b316e22e5c9448b608e5f1bac5ce8651136a02fc594825d0706452a375c475294919d621d842488eb11d452a8641136a02fc59483870dd219d455080bf165226d41c389188ceb11d452a8641017e2ca412e8917136a0e1c8d98b890dae19d42c9917f2d4e509c35e8b7d16062e642d5872f0dca1bac43c84bb16c22dc432c92dd1ff22d2233aca0708ea295432080bf165226d41c386e910e245ec9b28b0286971b141a54475922e26d405f8b29070e18cc374887910e21bf48bd86751542458423a8a06a2c346cc5c484c3041e45fc3658b992d4e2df435e93fb22c22d8233ac9b5017e2ca41c3863312321ba21b4c38702ee19d41b4491990e245ec48c558381161b7431284672d1d555e36e96910af9538e04586dd099a163c36696932d81183625d86c10c194cbe0bd932ea95716a4b6b54a58e1a2e6a9fdc65316c14a4e0bd95568d0b1b5c372887910e21a148b151b3817e2ca44da817b2365486643886e8a3670d4440f96e888eb4cf4581436984be0da2237c4750c0211ba2fbc5b10bed2e5e1f88b96a297560c581512d90664ea233ac78710fa1ba22e4c5c90cea19ec9fd4675a16219d42e44917973a2c0c3288633017e2ca41d786c32162220c93589b5017e522c5944351817e2ca41a88b9b2432245a48cd2951605245e1a88b9b0c6652921a8c70d173a02fc59488050e1a2e74444835090131b0ca554725870a190412e87bd10f605ec372867b06d51bfe2ef85db07ca586a162c3ab252a084c94982c48987099439240bf89864dcc4048ad7098649845508b031732084ca388229017e45b452a86ff20dd244e126820690132e5c2619471017e45b452a837324ca1a6417f862329c62b5c0f9903f0dff0e244da4517a2962c0a261c39715ae0e6c5cd916d14aa454c43c8781136a0dec05f851715420f3c1e8825905ca58a42618f808a2f09bc91e82f316060e5c56b839b173645b452a915310e2158c43b87a3136a02fc1e7870f0cce0b641078517140e44b4b8b8b7d297a2e2228bc26f247a0bcc581839715ae0e6c5cd86af12322d82261c1891fc91306103833286a70e6c38743518dfe2c0a1a5c65922c102fe05f8ad704b70bfcbc640bfa366281c05f8b9d07762c0a05fcb612de246cc5038b03076e2a8433380bf05b20f3c93240bfa366281cb758b9b16060edc550916d14aa083cb7e869926fe454c4388563017e163c5c49717136902fe8b68a550d32454c43b88090f4621e437e87f910664dfc17a8653140e1b445be85990d9204c48b0834b17320d441a980bf081a1d8c2f093a9172d02fe8b68a55122e244c28b8683097613042618b7124d22d2405f825b10915bf691e96f1a366281c1378aa1076e2c0a8d9d6eb17361abcb9882f316065bf45ce8b61123245b48a98a549233246448a96f1171245b452a8b9b0c821b4443c887710e246cc9ba8563173257a4bb38b7cadfb5bac5b0865d16061b0c5cd86af22da29541c596fcae635bac5cd86af22da29541c5864112322454b988b892de24ed491b8b9d15422df432f86c1298d5cc658196eb173645b452a915310f21904368973123662e741dc93b5154146ce25f8b7d0d065a9c55091b316c15cc617a96eb1736) (ReplayFast.packedGroup 6 0x42649a581dd2a6205940b98c9b05b230b4684850705760cf43e280ff14ee29ec3d48545065d42667ab8bc50072463c088861d0d42189c35185b10b6a16cc84c804f04520b7404881b527b542668c78cb5002a333c67c8f57178a31fc08886a30d1e326c61f82bb067a42645314f57826e064c63181991ead463e1ec955b026f04dc6834c7f802a333c2da830b06220c3c63f8ce10542082a212c243059e48a209bcc4b020200546678137061610940ac8119182757243a642b382d214842ae41379896040400a8ccf02b20acc08c874d0f62109400a8137199d0ace6258015199e10940ac8111006616c42da85b306220c3c63f8ce118520824a97820b054232d40408d0f04f22f140728c1305661cda7abc3d119c1325e1418944884b16c4115823f231e343a159d437258904de0ac8358817b1da43d68159046e0aca00ac42518c6005439a8c4b026e2f140c680bd07a632d205ec0e5017a304a212cc4b026e2f1400a873502ae3094a1780bd25ee338209bcc4b0202325c68380150e8e04dc631955b02ae0464185954518fe4a1c21282391eae343a64bc047192d04de1e98cb5285a04dca17c101002a1d1c0c7811906160c4caa28c7ea85b05c468380f5007200543b7815b029e34246168447233e492c64d824b18fe0f24670827d072510966258101002a1d1c631955b02ae0464185954518fe0c4c670842525ef0f1c65a442598c6055c625803301ce1cac3a0842517d6516c15e8c97a9de326a212c03902221a8435185b50b66012c048802f021e203468641378792338205ec5b504f209fc9fa8c7e802b53bc683801519361094616814f192e00cc02392870e4e03fc09b82b501b61d4c223843b1a123414acd819d017a035c5f540159a0e10949438c2d19361ddc3f08137088e10ec2248d091a0a343c28794650b86005420b41379936109461687530d2a1a8c34d85b10d1e04dc6849533257a341497b942c826f326c2128c2d0ea605d409b850d0ab904de07f814f026e4bde1a18cf8a50f16c42d9842b250e3d5c6878431258b108c68252878b624bdc1ca44259a0e326c1ea8cb5045e011c01985b1258a343c212942f0e4e039c943542f82ae4a1e1eb8c62992f08ccabe8d0e9923011c1198726884b10acbc98431084a3412614c6a30d1e0a5c19a8c4896731dd43d48354966302448e44aab85c25eac16e4aa78b6216d415a82c30452326a539c0e7285e0ba2530ccdb191e0c3467b4a2d81be039c5f049f7ad1a067c0d08bd6905b27dc41697a9166d20b64fb882d2f3a28b458796412f421874313835f14c229cc107833d05b20f3c6654a7399225e74516882d06be5e84b208b0f14c229ccbd5861d13ee189c16e83a907b6332c0da833f185129ce4fb861d0c4e2ce416c49f78b6a5e74416820b161e59042d8822914e631cc4fb835f07564a1c3c64a738b6a5e74416820b161e5904bd0833d18ee29cc2d88b0f2c82189c351923d2f4927de2d885b504525e74416820b161e590431386a318e648f43c68aa703e628fa416d79d161e5904bd086a30b6216d49d08aab04521e345988a8f2f46324c19f8c2113ee20b4639830d16730f3c64b4b31ac822c3c55583ab155d2a9e59883ab154d2aae1758aab2f3a2b82555c61d2c82189c16c8ae32f3a2aac58797a11671324650996410e3a2c3c1d68b36967358bcbcf4a73a50e29ca38ec6270e392aae30e86270b62461c62482d893ef3244587964107560edc15f89f717be06ec653482d83de28b458796410b62596c55583ab16722ccc59886ab10595e76abe97a12c8216c42da979d04522c3cb1797aeaf3b5e8430e86270d4616c42da868f056a5ec416c82dd044a461c571822b06660e84ad183d1161e5904bd0979d2c5e5eb462a8bd318e2022413f818929595ec6bd082eb079e5ec2bcfccdb2a3a0cfcbcf57b18c3a189c351868f2da20cccb2d82d8945b000c58796412f4216c451683a30be258bcb6897af99b60cf465457ad98ee323c19e8ae318e528b62da800304162c3cb2097a10b6217c4b178cdb067a32a4bd58a2d0dea34cabd5c5b10b6a090c112551faa3e3172b48d69119215ea635193b4a667047c024843126655a3660e81ab17b52816b468a0512855e9e04494acad230d046115287954e07cc50e4ae38b6216d4123822495834a1c5718ac1070e25ba943d287071a0dfc59c5287938a0e044c64a61a50e2ce45308ae2ac8316c42f8962f1a05310e6108c390b8630ba61fc61d0c4e0b62558cc3f18360d046214aab800616c417182eb154e2ac455586392d225902a8fd51f18b15906b209622af4358bcbd057a587565e8e5998213151d5e8635183cb0c4e496430e83d529de0b64abe8ca919ee331c68182bb151e0d8c62a4aab8b622aac2f18aa6af3f53c461c579d98b631045dd818913855e5ebcb8d10af2b5e54632579b9a4a10dc68d5799886210bc69655218b665482bcbcd250b863282bcacc590b8631c2bc9c435086e3422a77c5b10b6a53babc6c5b10b66108a600cc8909b23002bc4cbc5179613645d75779aa7631c2b38d671197d1e363c68ac09eaf16c49624bfd9eae064c0c48bfcaeaf09442fb565b8b6a596aba6c6250c2a16cc615849b08095cc662d827d18c14a1e943838b070a2b028a2c5b104a64512b8bd4c908095bf65da8c5b04fe315ab4ec5b50b66)) (q (ReplayFast.packedGroup 6 0x347c220840508d61a8434790950a0a2f9c1598bcb01c63224399873d12965d5c65f8c3317e6038c5718ca3057a5dc40ce81a517a930ce68f80150882252c350868f212a14142d9840508d62f9c5e582b301c6322439a8767009603bc6288c3319aa05345408cf984a644ca66ad1c3056530ce0ce819f17ab4de4619494b8d421a3c00a8d1f0882425428285b3080a11ac5f38bcb0566038c644873518fe00c46968bd517ae48cc651894b19213226052808918a1252e5e586270c2a16c4aaa8a81064a559c1588ceb19120a0c4a54bd59a3e2f9c5e58c7f17ae34b468980490566038c01885b3002a1104202846b0d421a3c84a8505007e013c67c8bf301de10946288cbf011208f40528bd50e6e53c466a812299f3038c01885b10b6a0a4c39b822519ab08ac1228a81286d31fe63f8014977b2edcab38bbc993b08fc11c8cd32ace3212625cc53030e3052615cc53031633ba5fbc04d25892f9e00a8ce11a3d2f6607380e317752f565ea87270e6a02945e64bd7af32344c21b8d1897ab057c0a88c3295af01240238c9c95634bdc68a4a8182be293e0ae8cd4906f00d40188bb68a9f08ac91481f4898334b441b8d188567005467c854f05661304075804b007e1a8c2d885b50b661a3c68283d1149e5a4c22183d901064e541eb8ad7066a00bc52580cf04520952527cd0501d607741e886950c4a1a842d8857b036a06e429d91a5186e1a8c3139259135a2dec58f817b18a516ee4d68b7b15fa2c7c0bd8ab0898333e4159854f002a0f441eb83d90d1e00fc31386a30c2a16d42d985bb09f655ac84a9551055e020426045bb8d461a3c19a8a4b270e47b42dd8c189497189c30a85b50412082c9a58c6f055d16ee67b8cc70c4e18541558c8f2b4609f45e9819912890ace2a78cf9056600542dd8bd517f21a8c34783d107ae2f9c19a8be3061e47b2489c50f17ee46245eb45bb97ea2fe42d9956b175a2f64a8d819107a22f9a2a7c2b3002a153c2dd85b32b5613ec5fa45bb802a0acc2a78913088a5d5c5f0914517c616ccad585e10c3a1a84313868f0a0a30ac5f482dd2cba2f7c15d833d150216ec53e4913aa4a2fd22a7c015088a5d5c2d9840519f200fc30e86250c4e185402580eb149e53dc2a7952502e6126c8998c6f0122091c16c80d08a9f005467c8a4f29ee1114bab85e10d2a1a842da8c4b2e9a54bc489955b269606d40dc853b0a9e292aaadc015088a17da525cc3717a2292c662827f191954be22294f718965d5c313861507a20abaa7bc0eb00961114bab85b3080a56ac31286270c2a05ac27d91330936568c12683d10555293e67c80eb002a111425a4a4b949616ec5274cf999f20052a17c46b081146d612991b498df16d42d9804b012200bc56bc6a10d4606d4087454f81d61a5435085b1234a14ec0da816503b90ace00a8ad70566153c407c5b10be21d26a8d8d248a9f00542208d08856716c48e5803f0b6631946338c6f088254846709095080a2ed426b846b05261cdc3a4880f05665a4c634842f285e307428781550a9d50be05d804d2c510ace26b86a10d1e2ffc28285cd05663072a16d1cb1a21503e0a7975e8e871df43a153db835e2f0a9cacd0503b94e062ca81dca5ef349c2878c349a170e143724d078d4216cc3478409080a110c2824ad7802a2b5c67ccc6b2a42319a56bc0bb002a16cc67c8d071a164bdc9c084fb212a1024ac780bb248a071c56b859327292b5e56b8596a703343c68552f798fe549401f86950d422f1429e92b5020a343e1e88d0d9a1a063c0c68bc09a1b2ebc0c88c089a1700546839521189d341e05d803f0b62472c685806d088a110cafb92b501fa041404083d92a62557c6838c529a17189430a85b3080a126c684c0f90969341e0218d15179a349c61a803101ba10bc0d5815525be566a682c03f0d4216cc03f807d00d201dc0b990951a0a101267cccf90029341609186a10d1e1004282816b2b8e049267ccce10b66313c1e88ce7031e3044ab58d1e99c316cc220969a8b771aac2dd4ccf81f2326e0b981dc98ff10e4bc64c6381e20772625c6a10b661a3c22297172b5530b62f18b62981b1bd42c54beb844a3292051d40f01452f1634a86a1009a014429e4aa780964e023afc5810e1d1d56244858c830b05bcae54015802a318c63f85b10e1e17c46878c9b2a3500565538015181a05ac5e285611a1a16c42d9819d037206dc2c8842917d6312c67c8c2d1a0a023408183d119c20d8c0c2875f0eaa566c684960b1a0d326e64d8d0a98ff3434553858f0b6216cc2148d05002a30342c99625185a33e463f8c63034e283c4ff841113f531fe6868aa7002a30342c9816b178b077407c8d06954f343400a8c0d0c3a189c6838cf9178a318c0b580f907b207748c483d7037230b46678beb05ba2a9c19f8a7e978b342c68385b118fe162c2448bc50be2343ca8d8189189531fe3868c7ea58b041490a5287ac6e463263fc5b10be2343ca8d870f1a16326c63f8c62a31f0d8c1a18970a13306ec29e4cb5889212d263fc015181a000c65a8bc51896064463f4c9b9936312a7abc4892ba532d69e180f10b0a4634011946a9937062c63fc6f519c129de34783d10ded19d619f94f6865f16c42d98674826f111c4374015826e556c7ab8bc501e231fc8c78cb5002a333c0ac81110c3a1a84313868f19f2) (q (ReplayFast.packedGroup 6 0x39400a83eb0d421a3c2838c032ce226840c68c40878f0acc14b8181065e048c052801507d616c414983c72f560f4c60e8c6918e25e54632850f16fe54ecab38bfd13550f1e1598293052e060419780a52f560f1c1ec85b12f2a2c2a1e3d7ab07b2547a0c0c6950d42060429e4379802a300426c8c1917f616e45c042b38566048a14bc123052e0ace0528c6701ca0f6465d4297888e036c25a41f5865e060621d95328247048c5e38409179105fe0b581dc82472f245e880a5176a05fc5d681b90246016406d8bb3030211ac64d8bb1175e03fc00a83eb2f12343ca1e418183724914257417f82462ec40bf80a5176a03845dd8baf00b20f345d98bc11a1a4f6ca06830b062631245db417f979203845dd829317a602945da8baf01fe00541ee805900ba14342878511179605cc223855709ae0f345d98d0d27b602342e6943d0e8a1d2c3ae87d903020fdc2db915682472ec409180db052e2f22091cbc9002a0f745d8805900ba048c5d680e117760a4c5e98bb302064f6c09a87570fca105c2e181f4824702945da80db17a205ac0dc81dc814b017406d801501c6037c05281232ae62eb4149842517a62ee42048bc707ba170c0bf8bb11766040c0cf8297082e514ca9c429788122f1c28793ff179505fe07181231766029406f8bad2ae605fc14b812301c6029406f8bad084a2ee45db80152ae60a4c5e985b908122f1c2e185b11786068c50581bb17a105fe5d9842517720a4c5e986270d462f0492c8bc30b620d8c59985c308122f1a091c0a50c4e1a8c2da868f00724f5c0918bf1166232140488ce7189e49640bf8bf70672304467d831306c6068c4ec81bb1a4505fe0918c31014a2fc42128ca11662339c31386a3189e49640c5918f19f5048e05297ab01be048c2048bed002a02941498bf90b6a4f5c5ee85b917be170c2d88b9e8247012c01c8091242a029421282930b6a4f5c02a80db0d4616c409180d5056a0de4159840902fe0f1c6398c3d190231f42e18b3306c60f3c63d417f81fa005431286a10b62306c60f8c21185e310cabd81df07ba5194599857b02fe1dda204c5b10b66476a1e3c2b30122029401c8bf7101a102460b8091002a16e40258039242a03f421283c706262cc46794409a39255d21e3c05902321d2c3b89579194d0ace052809101b6035415a8123009600e490a80fd084a0a4c2da93d700b2016c61c8ca918aa323c6818bf71832061c15981190e8a1dd408683d52f5d0ace60c85b527ae323c189951d078e33da0bfc015006e16c40ef85b90e2605fc5c6429388925d5a091c0a50122012c01c92150b6a4f5c07e957b014a109402c805b01b6322c6528c5303be067c06a82b519fe0d0c054c77b026502960738a2d17b232ec048957b198100560918015014a5494b498d0708d6594426b82b301522f340718c5328b24edc41b41f5af562ee2091c01519c20294a928d1e8153005405296932a4a3052052d57d014a07d411980150152548465094ef0245029600a80a92a42346c00a80a92a420acc14982b30246005405495212f3631fc39981f502be16cc39b80a50812135c2608c4e814b005405495210566057c24780a517911cde1598123002a02a4a90979b18fe1ccc0af834f0b66304427d956b0812313c39b8bc908d61c9c39a88378312578239bc033006a00c45de8bae8e6753bc56b44c1830e1792149c0db17e255cc04895d683eb005405495211a49048e00a80a92a42349400a80a92a420a4c0fa812305662a04bcd84c10152005427d84d72a420acc0e48c111792123cae89559189e2fc42f2c10103f913062d8891d0bc6249a149c0150152048ca9085b30812123c5e441f58c4e18542d885b5045607d411e823f047208cc6558c771926081c14b91ac83eb08ac2d885b519b608c41128ca882470acc00a80a92a4234940918c1115025e6c669823f014b0acc0c980150152548407185b1189e50b40808089006216cc024943703fa1cdc26b942f0149048e15980e300622a0400a80a92a4216cc27d8409281611ac62780890312029439b8c9d286e3442054c2b317ce5434abe8d1f17ce16c42da812300f203ec11280a882470acc399815f0b66005468f8441080a11ac5f385b10b6a048c5ec8293044a08ac5e68cc103ea54cc8d28bd72a6e32220fac2b317ce347c2d9801508821014399868f05262f342d89187106e16d4112822b00fa08a40918bd902be11ac35090950a0a00fc0828bf70286021406780a5186607d2149c12317ce02a65e6955f05662f9c5ec873302be16cc00a8d1f0882101423586a10d1e4254282803f0b6216d40188ae32a6646945eb8ad70e4e02a439a8279014a0a4c042808909824854090820b2dd513060258bf482471ccc5f385b12f56048c0268051178a226c44c88951886130428785e519222f1a091d7ab002a347c22090950b6610145f3803f02462f34648d7ab05661ccc0af85b3002a347c220840508d61a8434790950a0a16c401880e315c654cc8d28bd715ae1c9c39a80a50112314a571c2b301c600c40af8015007e2fdc04280a50e6a34cc6528437192107d6571928482471a842da822b03ea048c1044c89806202a4395827904fe1cdc96395e1187930ce2d880490086472c5f64bd5847a08d411d8c8f2ace336a571c0150b62472c5eb494b80220852399c5b3002a) (ReplayFast.packedGroup 6 0x22a649688ad123601c401d803d11fe23c435888b7119e07cc454839b113e23a408b88b9121a160c75348a9916e233c03888a911c30e2444f48a991fe00ec01e88a91d3d22de00d83a326d65d4c44f88e9121a0e0c46a83af02f63e52456c01b125a22b448d83f10aae22ec46a88b726d60e8c47483af11c223961c1889e91c300fc86a48b7919e11cc44f48ad80e223fa454c117113d225e26c9112901b141c263858a817f0114970407180361be4387807111e2006c05f86b7101a2434229865126062414262928f104e20949109137251a1f9633f926e80e3006c37c870f00e200ec01f80750d6e16142818509098a157200dc7e5003624c2406c4c7007600fc35b880c912316a493d481383e6585a23ac2812065006e386892d08ea006c262890511f22434bb3881f10f64ca448d401b9026006c038803b007e01d4283855d2d4e22b2409c4750e1a24b400d86a9115a5a9c48288f91236243425f965688eb006c40984751159204e03880752d761572406c5810a1111d601d803f098e45fc345850686e312fca53401b88ea0674038803b003600fc03a83710aba051440984c70a0e1a2c406807100de06740ee8075096a227c01d8039039634e495d81ab1ec1204e038806f033a077444f88131219223e74a8d8f031a3d8a409c19d039605e42cc8f6686e301c4037819d08ea0774553803b007e01d426296bb06e2141c34986a9276a12d44098897259e2242409c19d03963d840bb88a911c10dc633386cd0e16147400d819d2b2a150c037801901a65aec2628475154e1b6c01d8039007a00fc03a84b516622dfc2db888f092e204c98384ef11ca126430a94f523720f54179833111d222dc1b886e90c1e21c42b1917b15024a2c44b48e58cce067400c801d00e618ac112963086e322dc374887110f6158c39083710b46072c44b488f8b6e01c4037819d08ea077455386e1007600fc2c585090116223c45b8fe2911f23944474b7f8cce01cc03a83cf260e4bca598c26f26e24992571c3990b6d11d623a8aa78e1a24b2540c3710c1e4e5a53bc1ab1e25292e7e283131fdd28b6352850894171a2c34b850893b31a9428348e5a7ce23924d5cf5f1c3a3c2a4d0c239086a515248ecfcb204216e4809491582fa53fc2b346b98c661ae2454c17b02f222a2489ce972d123d922abc3a50aad22e61c4817b2a851f963f289309137353474781891cf122660ae8ebe912b1b349f847e58fca23fc47488d5122a01c403780750abe12d43868895125a0eb431988ad2d4e1ae44824895807600fc87e90ff09b23b4a41bd1112242136477347e58fca24c2409c6390c8222e23f2c70d0cce09bc932923d06f61a641e782dd101a162449687e511fd2036037801922fe034a3f2c03f00ea01bc01c939f10e2158c25a8497121a4614478477b88424c1a051c08701ba028cbb84737884615022dbc2eb2cc9155e132864719f904f62dc813d2c55015e07696d280ab03bc8de40538afa162a005c4392e7500260218e050aae03bc7a5400780a600340058009000e0154189819900ae52ba2abcf47232e3d2a288c0ef087656042114415857a0ba21e9c1af28fd0f3603c807d2a6a46321e3d1d327360882159d3cd0116570a14bc19f02a2551a149c4e509ee1a9a0fac28f263d048e1888ed080b31634bc88588802f005c61881232ade0162060c61514ed016661a80178246030400b95d30912568c1e383cc802f0f4c0608017024600e400a83eb0d421a8c2da868f03ea0a4c22381730566142402c93d7053a47ec1998021024901660fa82b309ae005c06d829302e607740ce80c102460164b05850d052e04d43a987d70812030400b805d002a1a54350854103721054ade83dd08d60fca14bc0fd052e0f3220accb701c22fb21bcc3412bb50ace00b80db052605cc0ee80c1088e07d434a86a10aae0f641e6840903721502149c1f507a6030400b8123002a0fac35086a30b6a1a3c2808181065e0acc6938d1525ee10549eb8293066655441bc8b6a882b005c0fa801507d61a3c350850105660f4c09183cd0c2a189c15580390d461a3c20a833514951056abf9531187e558a159c3d1002d07d600180c1002e048c06d801507d61a8434784890166163401195bd0a0e07d40b583a1024907d60018123018212242c684d701b602cc01186a30d1e1a84ae883d3002e00541f585b10b6a141c0b5812506664f5c8c3841505662fcc48981f4882b0f4c02e805b082a03845f98be917c60cfc409441580ba016c65f8cab2d22204a1e9c3d7002d0f3666080e117e9030606083c787b2005a060c0c1002e048c01c81df18de500a060c123002e030406d83c7004646340b581dd07b2000c34a861d03be06e41e4c70b0e1d0f1e0b586a30b6a1a3c14b812503be4f5c1e683328183005c09180c1052e0f4c0efd1af19750306ab380170246036c313802307920f4c4404017814a319c0528c3b0206048c1e380a51876048c2da829717b603840468c5b27ae0a4c62b97ab081200540528c6507ba31c402a805b006e3164bca81df002e1c4c3f38777082a030410b43c7804655ec63542b38a1a038465d8cbf065e143c65b41f597c22fb40fa91ae852f00e42da85b3154d048e09180e5052e0acc0c0832f078e32dc61180e5197e143c06e8be1014a316c06d851102d607740dc8cc48a23)))) (q (q (ReplayFast.packedGroup 6 0x649074cb78032538a655c0192b0507c600c81f0994f0064b554ca380324e12650c01929ad327e00c94d2993b006491b4c9980325afa269c01909a5324600c9698883f006420f4c898032487a643c0192495321600c941c849f00641274c83803241823f6c0190fd931fe00c948c98fb00649914c7780324c82639c01924bd31be00c92b698cb00649534c5980324ad2621c01923f530fe00c91fc987b00648be437780320dda619c019243930c600c9240985f006490a4c23803244ba60fc019233d307600c91a0805f006401740838032020a60dc28104fa367260bc153124130068ef83b907662bb25fec6a12e5200525fdc6db2d8d2fd616f959c97e71a8434b869d0d225bfa5f8c6670cc6088a41dc019088e20ea5f7c15302652fa6040848508152ca60768b2897cf18d4b3c486182e6218220ac0e108290a5e0818296827b08e409e42b382de0aca5f1c2ff25712e5e3528b9697c31b548b14bdf8d5a4b624d1c9a300290c56357831497bb19046854bdb82ca462237fc6210dfd04660a78118919304044644057859e015a003c283000d0436116810c912b163c44a4bd981be516a54bc651152d2f5e06e9770979b022c99d4bc781164aca199c08b06650ce60458338866b022c19a4009808a00225e1c58f23652ef6045952c97730994b084bb38dae597a5d8c6d1242d2ebe11a9590975b1884b884b8d8daa4e0a3c4c64f0f112dfe04594ba934704444d149338da65cd2496c6192d9524ae36a9682924300dc97f47c38f86005248dc08b2925241631a92888e37099438d48f9865a5dba08cc0ff023123c6045833a91d749ac8a682f7290e180c1b248e98d6a4f12467c8cf116123860d481b11e19236634586910a79233e02588ce91ab072c80e48cf9cc201347a481b12201232e287911e8be74b0496985f29193063c64c433781160cda45fc52126a122ee4fe83510a8a27fa45cc16702860524299947a916f127424d88b38882229607784b4913f0064aef4861a48a1572149c16f05260aca41cc6c30ca20ebc4308883216104d60cf8134817b05640c980bd23851f3e11a82bb02191ef61258327299a515a3dac03101ba1c621dfc1330f9e0efa2e2c5c51072128a3c1c6af24d918f6223944c8bcb194c41887f9262d15ae228865309451296118834106ae04e6aec8138874f0afc15e9076873b390c71a82bb1cad0a2e175939b05ae4744a22428586fa097417b81f30d6618f443c887710e220cc3c0879d22f6451c142939105160c5418c836b086a08ec0c681590bc90ae600c869f23fa4942158c15502a6433a03ac08b06060ce2039c155026901c65708b37073a46fa037c7bd0f0e207c43e856b0c021ba201fc26f05b100f6323803b85520abc0f2820880730cfc623401b9cc20b0c83e40198032006c17980712db9007630986230561006e01c803b003a246c35586390036232446a825f07561ed41c284a5117500e601c88e8807700e44748019007a00ec19883a106f6007448d88b3007e006c46483ab11a900feb428364807322dc00c401d91c2006c4658019003a0b8c17288bf0742599200ec8e1124201cc03a85fb11c2006c4658655074e24cc00c801d00e622dc475822111b2097c1d596690f1224aa00cc8f900de01d425a8019119e238400d8039007a00fc329892d119223c4357863323e221e4418891b0ce61e0c17189051175006647c88b905720b94321825900de006c039801905e21984228807508d612c465e8cb9227a214c33942b98032238415c88be803301bc03a846b0962006400d80d5007a0ae444f8c83190e38a48248635057e0b04b9f96e310a1227e00c806f00360354467803b007200f444f8def114a0aa476483d5061a3af2452c3cf1da60afc759489f919e0c4c18884a5216a00e46de88e107a222940c98ff2894b00e401e83cb07aa0aa215cc635119e1b4435791f10c6a1984228806f00ea11ac258889f0032006c06a801d00e621e443887f9106219cc33685e1057212945f7840d2dc61d8c15b82231c650ae631a801b003a01cc15c82bd2dc6088464f49058c922412598c62b093124c631996d4924b0eacb0a48ff8326061c6b842c584be0b12472c6b327252386386889e9167006c12f825d1165227e1d389308247048c85d83131d852196109834a8597115c16543a791fe23841d388cf074a191c67e826911d221941bf889e90cb22e447f88e1074a191c67e826911d20ecc48d86310c46095cb3282e3074e233c32f890d10ca1af435f87bb26da2492470c8bb11720b941d388cf1176246c037801b00e60bc401e81f311ca238481648e5807a00e46cb803b1d3a0f4444f81931f850e9e47f88b7074e22e432f88bb11aa23a4472970495c7192424c48ff91fe24b2553c313062236e2486c2f727f90e9e01d803d074e528cb324123861a048a482d67f093117261d985c891ff1b8492648f5871e1ba245cc01b1191172612f85c8916f00ec01e808b072e459a448c2f5112122b630d8498915345ec89b83b5233516de44388312e6d155e022940e80e3022c1e596bc8037155c038801b11fe1ab445488bb0b6e2b8c1bd88e90dce21c489b91e911a922a62ab864111aa22a41c7889e9153006c361855700e223fc35694c70cba23e22abc8a9115a155c45d48ad915222b401c803d11ea22fc13286491711) (ReplayFast.packedGroup 6 0xaf40074a77907229dc0cf8e0490733d9c53b8e22894b054c252431f92fa485c48d8aa3110e0c7c4a6825d0dae0bcc4dc85a91ff2264cba897530b0a20e27fcc5a90ca23fe44cd4aa392364b5490b4839934e26bc3588838863f485c0f7831f123625f44dc82d123d2221c41886890bda220c910864704f249b44c997530b0a26bc55189a6a4db20c43f788330c6216a4328938d0ce6269ca5989af08a659f42b4972d2f4d1a2631897368633097c18c4605897a1814344525187fe00ba91bc64104b21b4422b8661246e211440e8879240219e49be52378d0619dca6042ff85fe262491b870d13821a6490e923724a25a9c8bf83458dae266c4d789ad0ca618cc25f8457298a529c9008677068947fe3298457094647fc8f9525f90aa59b2928c97d075625524bdcc33093125de4ba897712f2144c4bd524da96a1c3a925c6470e1d49060a381bca46f25f41d789c2a46757441544933874258d22acc65d0c7e0e1412e85590dd219f44998878a4530eb44c0521fa43e0ec41d68952a43f24d41d58938a43b485c49f83ad12f9485e17f8988913f30cc8f7417182e203e444f42b98d460ae2404d17b226e0bf41d78808a42b022cb61520f8cca4e628fec4c50aa2141a65cc04b197147ee34986a50a0147c60ad815f02c23a328f5c4e90b11477e019941aa3b703ac0dc962d08414726ad986a7098a40ca8e1d47b298529de0d08a76a37b01f4b8750bf9c1a3d640d28ef6a09715148bb96ee9dab412c85f83111da9368635886b512cd215e0bd836b23d6215a6bbce7b1ebe064c6bb4a1d804a368250cca1d143146ce0f58224930725cc4cb83af130546be1d58980a35b387c7ec82bd1fcd469682a8311219546867c98e8306223dc28cfc5970381286650c8a3ea29f0b941624e79831a06247484db781ca039c0708d8d037234fa6d0c0230611346e3f7920a96b70bd436186889677453c1304247809e091c0414ac78fde48843908e7895471ac422a4a9383ce082a521cc1b1545245e32a86530c9e2a4a23aced721be374c0cc89168507536c23a827d050636da23ac4751b41245e76b90df209a346c8cf481396762d6c5638813148511ce2398d8b1ffa06647484473922e065423943b9877225528cfc313128946261418ab38b7229623c6c78d1565366e03d808105e12a8e820827f1b89286650c83b9145d28768c48a1c950f00dc01a80311b3529ee53d8b2d160a0eac5514a7b94f62a1c1dc8ae894f70ecc1d78a7aa3370aec4e843478d860d1a8c7c17b1c69462e3528309028214f2575cf03034a3862544caeb04262a2250eca33075628728c4c3b3075e285a65dd14d244205ecaf785670c1e32ea8c2c6010cf215923dbc6af07021eda26ec6b509b945f681f90b306223b1248bc9171d8939e622986351cf215a28b3c301040d458e2668bfaa2af036406b802500f208820ebc23b03ad32ae2328caa90e7169443986e8a28f472cb5051458d4e1404899c3eb002944be2f193a8a1ff0e2451f407180e21c3412d8ae0a1fb114c848c179039645d42b4479b9d9e0c4482244739d22065c6a743198caa211a038d16d00e10a1e04e82e322d101c6038870d172a1c345d1828706161c341cd81f3063252d45a989c328e24aa4105961686330a1c848831908e511b63f8846c863307cc35982f506161c344e193fb07120c643cd8563253142463868b7888e71c345874071873611cc0388919898e43fa038c39b08e601c4323891880e31c345bc870d073611cc0388a5f22b62d4c4e18117071202847668cd51b9111ce2c0870d08e62de228bc2590a2d11ce239870d174511ce239891b8e1a270a239c5830e1a2d4c8b6847290bb178ca47909088e701c423982878e1a297a038d11f0e1a43f431a8ae126d62abc4e1891b0caa01c40f78a5f01420964172885d050d01c6134870d06be01c288fc39b2227131c2c090ffa96618642bd50fd8e1a2d4c386975315c1246e1cd96f5123542562c082d0a0ef01fc99f5061849a094c19b47fb8c6a1fea494d68112511416b95850496e74fb456d86b516e5309613f8c24a06711141f18406825357742bd810902513f8e13e8fe28f1b1e341d783b914c93f8e0708235057e0ba48c595489f870994b9e4f47820251ba75fc33306020882201c48508053a8e01880e50e593a7e02295b5085e4b7a73cc5a5031259f2424c5ab08222122475c38111d5181630386052dcd38d698a8e1c9c675ae470e4be3872e2f8a5d9ce1d23ca494c40f93b081532074410878717650046019815701ce1c62007c22f288e1d04063800f002202a2714c521036e589270ec88904c1365e28e859686db0bf40bd836c9a37374c141904c9a2725344b5949f131134460b0958c9a1f1adc2834d0d8ba2461a685c5a12d4a19b2683c1db03b2020a682c6d52db533f622f83e899f70494014820499c30d0414b4cd5816e02e401193ac99a700c401a803700663a9c6a2848f1d452e763578b9c8e6323a435a8730997b1abc65e473189761cc23b0c76106d53316018803708dd12c622084b0997f03cc1784cbd806a00cc1c096ec99771a1c1b544df897a137a3e7c035008e54143e74bd9835a054c19f8bef2bb246723b8c2bf17b10e4e1c983130ee21d2c08c4bf7844e08a4040802d0845144e36284110cb2115c25f85130945006600c8bf69973)) (q (ReplayFast.packedGroup 6 0x444299dc4d71d263fcc9f493ec9bff01246ff4f478a3a0b7c8cb4f099d2640247f98fcb1e1a3d8411d8f469cd33c2473481531d193c96a798f209def3bdc0d1819f1e493bde7c081a71ded428e3e590a29e8b01240228f44a09f166495695dc934306f44d588008f9708f44d0933b209e1f2aa2dce1f2145431686290579dce4c8c866831120ad515e22585fb28ee01f496653b7a6124eda7e0cfc128a54b869708e66a8ab12b480e5453a89a4fb474953c58be24f127f8c3eb002a56e49874fef8456089c82f4fc59fe23fbc7fd8fc52312361a9e2d03d278a422c81ad03d20693c6e2e694891e35387e0738e1ea89b513470f50c5a18a3fca6ecc9a11dce376405e90569a8b00cc01a80311a894e7e5068631273e2842a0dd1a71fce363478680e52835405e2f891b71fce405ca26c0e51b195036a068fe69d8741ac79095869cdf17c44008e3f052f394476c8e851d860a5c7374f539f7e067c7a94c75aef25bf452c4bbb802a0aa45dd8caf198e462463a543d90024082a06d1b7281a405a75bce25287a3c52754cea91d6d4b3621e92cc9003200450654479e9a069c882543d83624042a17c17528a257e428e85dea5b317ac2f38b9e9cc74b6473153bd8d1e2ff283ad0ab22323b9c7da902101ce40f40248f09098141ae5848f219e4242f479d834120e93c868358f2b067a3c82835c33f068641aa7e8c33f06863f4214bc33f052d26ae9de89aaa85b4bfc7498fe7204208f49f64a2d8d2628b21c9c5f104520e4aa0ec44728914eb630d954c99c342f47d08f3b19c241d29c8c30d002530be0878c2ea52f10843b14fc78b664a5a1c8cf0d1fe6054c7f98f611ffe3a4c8048fc707214bde6cd91bd0ab9394676f87670e8e1734a2c8f049c7303a404892f69c5b3ecc0cf8f4a9c0f03a404895ed01a9047e2e6811e9be737cc7494df9808a37e26f9d1b727d90e4e9708e391be6381c71683931ca13c7e0228f1e9c7f039c8554e0981ce38fa6fad4270cce4bca609cf171be92a8e8db8c12935726ac5518e0903623bca97fd3911c7d3c5e0cf81a71f4d047e78b811e9bfb1b34a1392fe9beb2a8c6fe81a91be94e160ab93ac91db054447681d4a5ff472c2a05017a02e3c3474992ff2041304e7868e931fe63f2c0a9831118253d1e19f8f4684a309449c2503d847a08d411d93f12079506e8db84d70aae12b4a07ce9309e2407281ad3f12069503606d80e5096236329fdc5b50d4d0de60818378a7e30cec82f5035846e08fc81a539580860fe2827c237209d43168db8e931f96413e188939493433cac75e90cd218a40e44d08dbc8f97057482747ad8f5a1f2a1fcc0350b7210d41fc504f9e363a946ce904f20ae011407f80e3086a08fc0fe53eda34e155c7864b078b862c1a78fc049008e3c7a6fcc047008637e29f4c237047e3f3a78ccc4904925b3c1044f179e323c5c1898f289497292c7e3c30f06223f1a78cc30f06223c629edd3db1f0206c477b53db835e06ac7924df78aae4f6c0218df6a7cf007438553e38aae4f6c0218e00a7b700ccab85371847e473244cd1f111314ae677f81a71f4539b676981a71cd923869b88aa311c23822784c15902ae053c78450a39d6642ac851908725723c9a9e2c5ed0bd22e7a95cc23f25714ef65518dfd0352069c6fa53b787ce1d8a70fcfe701c636c269fcd3f1b1a037470f4d3f81c6037c69f53b1a10e0cfc84e48e191c240229d6c15d02a239aa71fd3e31c7d4ea60ab976103a942fe55190bea73f4a6c35593e8a0c3022c83091930bf14e667498e6d034a37ba9cbc04b012e0794618539582b2304a9c9ce931cfa068c76952bf84e24afc16d5389a7120ba295bcebd256e39b29c8c0e11c3d4e162fc913b01054e0e2429604a6fb008c0a353719546384c0d28efca67f46cc8c38338a677354c7368edb1da600c40228151086a4cce0d39272a6473b9c6ec8f4d220a069c962532181162ff40ba804f03c630c428283290aba4c5e3679186984b359c78d8c251df93b7e0ab81d49dbb00cc11e80e702ae4cca52dc5e314b53aa60738e6f1d523b7476f8151046a248298ac27f14b137fe0218dfea62709fc55952ff8862155a1f3d30d08420f9c28452f7a6fe0352970c1a51ea54b660d281a91e854b562da86a3040e0cda962c1572ec24f2295cc4350aad4ade73e87d91da5473621b91cc9827304c08f4de985760afc6f452b582d2051a959d44b2a22111c2834bd98a62052a3ecc10317b10fce0ac946d023d00360ab945909821d2c00687d907e54a9e2ae855f0a1a135c42f93bd0b994a3e21e852502d21572946c6db0db21c3a944c28314314a1636d86dd0b35422630a86250931363e6c781911ec541b604583230d4d102e27c840a816b0a6405a4fd78092011c7eb5067a0ce422411a903aa0cf08dc11d9030a0bf419c82f823d045e41b282fd06720be08cc8455067846208fc11d9066a06f0c3c1899036a4ef075493b80c697e714ac5f9527b83e2112c98947c7890e41da3a6c2430441004e11b833f28be1ea43d587510ede004c0994391831e59dc1b1874d0f8e0e4201cc14f067e00e4936d5d906a93fe69b7802e972f0c1c5cb4e35897a38d2433c89b032e219a6c4c6cf0a79350e0c781911a85226e6c4889a9bfb3bec7af81a51c212a8e55181af034606b46fb4aa3935606840cf8dfc801f) (q (ReplayFast.packedGroup 6 0x45b42de9309260e4a3c21081bd211e16622dec9170b7a06f44d089ab1dde24fa2dec2df0a8601340b48083088628b419a8e8f27c23bbc4c386310cde21543ee85bd0d6625aa2dec5bd024625aa9f0d45f14463c524c3c967130e51b29d8d309260e59a4210802d04414e7e147829f0c59449ea8c905694db3c844bb4145813205140b795cf09ea449c16f81852bf21574040930914da21841eb939f2762558c0488fd10986461ca1a53b1830a0aa48c394a2a73f05bcae781c694db4d540e08a6ca70b185431382aea66f05bc8e0941f0525449e0a2816f2b9e0f6416f95f90aba4c2417581c101ae52ba7e7d0271bbe065c87c43e79e4225f20a2c2df27fe02640a28fcf26124c1c2ae83e7261a108403e808b004e00b41f282091fa20aa27e7c2df27fe02643d38fcf02e6449a7e7c145013215742218a0b266e3f3c6ca870aa66f15742218a0b145a051416f93ff01324cdc43083d7066a071c3858e8f28894cde3d3933726ab06fca618e2d100244aa99bc1c326a10516a1383d905be4ffc04c87a7028a1574893c169295e3f3c808c6851fbf546489241458f4e0f6416f93ff0132110c50581451c723f7a0a2c09905be1e9c1ec93ff1fbe0a7c0a294ae9fdb54648954fdf8d0a54648934fd18bae02ca7e7d3bd0db6574471c95630e0a282c23e943e9e5f3b240c38f969ddf409c87c81951ddd38fe30c93549b2b184cb6f46859b2a1a1474b4d95acb2065c0ca8d568d0b3cbc6c841fda00e3a6c0cc8d9481331b6c9cf870705be4ffc04c84f709ea05bc2ae80810742049401191c10c2a189424a80b3079e319204cd39f05be1c2438384d70db64ef404c829d054e0a5415095af0c5a02cc23584612c9a515c5168e69247a0e942138599033a0b7c9ff837b07a20f2c0fe83452a32408471f8e511d510d1680e94bb1f6107f62138599033a0b7c9ff854302d206ec2ae939b28fa44649f086a91f9e26241a281472b5a03f4718905f03fa382493981571dcd07f682f92ff03f90d16a2f863312aa0d144d7868513353f3e78a90271f7a061c7774f15a8be5dec1a84e69a6124ec25c4d3851cd11f2e82f92ff20223f3c7f68fdf0f961f3a04cc3a50131030e0de859301851f2e8088fd11e291e4e38386db0ef705a4a3e42a3944a0a5e74d8d95031a3da204cd39f01324c2414b8599211e1dea14bd39f01320f441e583cf29de0e8413c81bd033a4c242ae814d05be4ffc70f84d728ae4c1cb34930d08420cec24b802701aa0ad45c4879305460a5ca0d47939aa208f417487950f261cd486280450e56469c21a87cb25423b6a862cc251e192e2624b84d72c76516ca0d4099a73e0f441e583cf29de0b7c9ff84d70f4e02648278b889cdf39447734b8993562684a1e8ee7254239ba04cd39f0e120f441e583cf29de06f43d382df27fe0e841bd84d70db6150c04c84c304ca0cec5c490c528be535c35780b0884f10f421350c5a18a0a8e512901c81331e9c9de82df27fe0354012826b013218b451382a309ae08a4a2a8ec3144a4312148c291266d53fe0e583509bb320046ec54f789e6125aa77d39f079e0f441d082df27fe0dec26b854302d24a3c74795f90ec65234aee8599033a538ca2f8a2329ad538e70f90211f6a3b9ca6dc187238d535ea2f835125961b9aa69cf61299b06346c6539f874a4e7aa63c16f25d1530e41c8801204d52e6a1386672df14e7e1d083d1284e1e9c9cf82a7297253c40e09403295d52e60a281c12806509c3d394ae828b0b7c0b4855d283a110c5058e390e16070c310954102894e7ea1387a707a20e8416f939f02de0494a7880230382034ca57c9a122554e7ea1387a7079e0f2c1d082df273e1a5ca57539f87420f441e583cf2972509c3d382df06f61414284855d02d2530c151939ea977061c771539f83820fac25a94272976126c95689a113564e7aa61c4b5291a289ca5dc1c1096a509c202802701a6268489254b9a84e1e9c16f868b295f1c2c309862327fe0ab419d8e8f29473b0c892467582a619d2a49c265264d4ec636d96690ec646ac2ea4a278c92126a512d2a11ddd288e35586af15b528860f2820a8a27288c5138a250a262882842d4572cc529ae53587629e9b3d34882502da05a42141888eb0a0d3009404b950a9e9b433419f8f4c94db035c06984c3004a0892535c51d284d29a6183802e94cf29b45358a670a2629a2794d3b11e4d0a9679490b3068641a210dc2a50435523630c967ea1c728743535041a08243c42dc90e2a913138c7e3840487e73acc8499087061e0fca886d5c5106a0952712ce931fda3f3c80490071c4a0c4c7f14fd7805e30c41f44431886a10c48864b21a8be3f5c5904ffbad4a19ca7ebd1051f6a0d8c8784e8f82d21574040957704113a1e71c81c29497292c7438e8d061a3a3a0fece931fae07f47fd5487a6522b6aa37d44d0ce5471e76f91c728b140e6a3790391d920c4482053eda7da3a4a0fec15903f951be81c830f061a3a92a36c123208d40be7599087062240baa32c63329724d9aa2fd7851749513653793fb85ca28a29f6cff306223f2a863d09d1fce068c7c14edda14e0fcc8638ff31dba4332260c15709812c865998b21162e144c5925039a0723af418990b49c63012402380431c6135460198037006235429f4c20928424fea70fce1f2899446696c9119085a) (ReplayFast.packedGroup 6 0x4f1438580a52a4630140ab800d12423132337cce127561b6c31687050cc61c2435384271c72070c9a8911903862e244d589a1127e46cc3e58ea9030e3efa0f3c0990dea0f2c1d083d119c213b4277801d27560a9c14a829d05be13c427092b309ae1b6cae8858b0166008c233857d0e12164c31695951cd2548ca36411daad2162c2be95570c3218ac04a8c89293a02cc03c93e8803b0074a138099003a047433781e717ea1e24984855d02d205d4a1d86630b6213c438686db0b160bac2c9857123aa0a3481c88e1066224da0f3d30909c213bc8c984ed0c920bac0f384991e8e4c1a0f3d6672356079caf84789823a026400e9309287613c41c946b38e1a162a337c11d0cde00721c9c8671136350cb568e70823b026400e83a10732421408e439191fe39d2100cd73032639da08ed30909c213bc3b186cb0db63f1c2104053a36e0474a29401d813213b427886b304020b7c02983d51fb2007419a86990e164ffc24f401d9fb21924029809919c21acc276801d009a05a4747883b2d0d0076359923104023f64324809919c2014c57182eb07220b7c27084ef09e209e44a089d5003a599ca6e825704ce0b8c36d81c110ce2d84a8c89b9072624e449d89350f1224f24ead2310c920bac36d8f190e0a070443394d5135624fa4a0c05301321acc91882011fb2192427687a70722138427784f11282599c4ea84989fe73fcca2f49418c920bac38686db03de3c6438281c129aa25027ecc6b30132080402983d50e1a1384278858b1fb20cd434c91f89fb30264386858b0d6608042708fd92cce15f283ad6471b9a064c7684ff3870e2af27ecc6b301322fd4100805305d60e4416f84f11d1e070406b8dd9a1de26ac80f8aef127d2b8e13493a1237e1a64a1093e680a70e4404c870d040213b435984e100a5250641c8a0d10025d947b490071d36063c4a040539c7e0f6c0ba855d088e2b8c0294c0faa324c8a577c195032e354a1c8c0990e1a080435984f107b2582c1eb82a91b2a1c2c8c3869927420cd47478f2121de2ad44be837f071a2bba100c09909da1e9c35984e109de13c426b86db0e121c3416f8c0f07b20f5417583910afe3764198833518520804181828d18665c2c2cc4dd98c921c1c36d8f192cce4ffc24c439187b21c2438386db0c7a162c2b8859301ae0e441988c2905190e4613c92311e3256fc4708dd90721303e04c87a719c21c3438384ed0d66138427784f109ae1b6c9c28e3f05521a9cad993e906060f6c99f8861287606dc03692a3181e192463f4ce18102513a607c58b0b2621842568e1f181e219c90e8ce0981f387ca0d8df28d670f3c1d086b2980b00546078c0502ba2482359c2df27fe1aca680d45f06a218cc68086e89277487c49d4aa3830e06246ad46b3954602647ec84ed05be0f2c1e88649093218ac231948d03de0ceca5c8e8f01aa41ac0e08631135626844f086b3274d3f661d090749f97184c311861d242a0ab26f0c1931bc12ebe5c491a71e423f9c7e593ed1fe62ebc7ec5075884e026427684e10dea2a8c2c587a717ea0b7c1e583d109e2135c2be90751d1e523283ac1c10afa4ab4a364aa381321bd427684e109de13c426b86db0e0e4aec040844b088e10f41e883a107960f3c63293e9291a2b8c36d858b0b2656fc83a912715454aeea038707013213b436d92bb0c9212641e784e109de1894353862b0c920ab490a81e7289e082295dc3a1267504765c48e1f1aa246dc74991a72576011408e533b81321bd42c5859307a2109c38384ed09c213bc27884d70db61e9c2ae83cb079e01f40b48e1f27d241d449f933b2a32511a83ad119283641d4a47d4ff100151b688c89a120e950f6a1e8292a8b71b6c2d886cb232650f619094c69ddf3bbc4008351039620e24dbc1971af926168018d9103223d924b2c965136e0e044c2541f938226241c0896aa837534c74953219e2240340d68f64a0b726e4bb289c09e0b068c0d38f04874f0e9c1ce4ec39d66063c7c14e07824231626ced63b25424ada4c3cd8d03223d8208ec0ff0239257e19890390fbb3c844eb429b895a347a0a2cea51f96064c6ce4099828a026416f93ff0e121c1c36d9457053613dc27284f502de4b342ae876301021f744af898707b621845ed81b92736089ca514987864e0c74149861512c7189c155495f824a4fa401182a9286a3f423eec145053613dc04c87070db61f742cc92692bba4a0430c862b08ce4cdca4e48d586a2546446a88008fbb051404c82eb07aa0f6414d816f28ae4b343b182df27fe150c2c987dd024221540de95632aba16f242ac16f028d1f7609294f1004603540de45bd9d863f3c7a689768537026414d85bd0cdf4c24a1d97330ab916f614d814528ae0264bad82df27fe1c242a185bd10c20f5ca1d8bdb0b2606e4040844322da4e6c5168335044e4f8433781ef20d61accb118b208d6718c448b948e8cdf416c0918f4d156916f614d814528ae026416f93ff0e120f6c0ba855d0102404433785bd0b32131c282808b06b916f604087070db616f40de466f8db6558c0488e0704ca2204990833a8b7b0f6c9de835d05db022ca3e429ba77a051404c975b05be4ffc38486db0a860f641ea82eb05da558c8ea94d50d0a164c14d8649066240e44b6895f12ca46544b142ed828a0264bad82eb05da0f541ec82e328ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341e583cf0752509c13987a7040a4d44a13842705be4ffc26b895b127e54647a9901692b7509c21382df27fe11ac26b854312b64f848108de11d51256e276929e9273047c06188ffa4d2166208fc1e705be4ffc67080c30a8623fc08f8169251e57e42ae87630886125c2bf814700520d741c982252a3225dc8829081067a43323c9c49709de42243c947478e0e51f208fc1e7038223fc0ce81e719c2030c26b800d0e0e0e4c4ad84ef09c213b4b09945719c21b6c16f93ff21121a9c98883db25ee24e415a8b890db61be4a8c9309260e59a4aea80571f8e34fc1af8a4303aa1d943b387c90e8e0f0c08f8ed2948734fc5c491a71d263f14525823f1bed256e00680c303ce23fc1c982df27fe338426b84971bfe110c986851328ee0834a8c8939a0ae40820fed07503f923fe0f382df27fe1c34061800d0db60ea447f81690aba110c24b908909de51f4383895a91ff23fc1e580c314864b74a1389389487079c1e588ff05be4ffc1e78e1f001a338406184d70b2624e49848513092e13bc27091932622515c4be8df321463d3249cc2df27fe150c3d3893912ed23fe0f382df27fe31321f9caa307e63a121c8c39111fe06246a44513a61a4c1a1f9c1931b01079e16f93ff19c21c34061800d0a8605cc1e8943b10c20f5c1ec95f908864c2424b820d0afe079c1f9951912ee24e40da8df52072299c28982e5215524e6a8c8f4c87e70b7c9ff943b00da110c45682df27fe50ec2219309092e15fc670820d0392150c49c8d0107e524e649c903917fa42aa49cd45f071a3fca0f3c49f07ae1c345ed81b927c24bcc48b822703cd0fce7cf8ed1031a3732061cce12c26030c1f9893917ea003438683db25ee45bc521941f21dd290e8778aef203d0fce49c80c317ea00341eb83d907e63a3c81c854f850628a21f9d43b2612338426b820d278a40e45148a431e52424c76183f28863417c6fc8e1f1aa2153c7238d8d08623c8494e93989b1b4b8475b454f9e42407c2a789d193920b944e8493985be0f441bd80c319c22fd4006870d07960ea46c693511271363616f895a9a17342c80e4939a49e09cc06b893892b7493c0e181c101aa05a49be40c399c22fd400686db0e0e1c340618d8d09de162c2c98861072624fc734961312b539d6a23902092b7256c1ed4e6982d256fcafc874892b726ac9248057004a3c84af3903912b536360618bf5001a36343428dff07b6483481c896a9bff05d4afc855d261240426c6c0c30e12338416f8bf50a860f64a1d886107ae2f6c0dc93090b262796979822713ab275453640c38e1a1c2467082df17ea00341bd83a907a20f2c1e780c30b16164c45f89e501ae034c01390692baa35ce9849306989b31346a18d53031239f26a1c187032635e2626cf611b1a0634a0749e58e4609cc49cc9ab04423c844f2893913a2145c4e440c387a2003438683a905be313482781bb018628b49da923d04ea0352061c707277a1c2400686db09e6030c1b7930e9a1705142d38ee3017a3752626c3cf07a2003438683a917ea135c2a18c4d145a48f431595dd0b32515c0ce81bd251e1d8c9f094e2989b4ef438487070db6110c279836f1fe130be30a86250929301630a862509392b8e571833497fb290c2894bf1986649447eb4b6197fa53da590d4712dea3fe2456c373187e22b49324ae3a2ce0cc2555d01d21da065c6ea49d59f6243b40c88dd492bf1f6484b49418c4e2aaa49ec2c320c524ee35186a1185d24d60c78f649137321419a4867a9da07023c4d18723660cca359d02d06260c3c815400f8682003a337c0451bfd18be1808336801b00342aa45a79d7a064c6de454f9b62064c759428f9c5a20e211cc1e317e104769ff8496813340d481e902b0472422a00ed2a11d0206246ab400d801a026467082df09de13c4270801d256613b408e80ad0c92161414785b10c4e1e9c948854f07ae0f5463382ab2aea07bca8d905a8a9f55b434a86270d461b6c19a93e911024e1c1ec82eb2dae47b4ab1854f2aca30646388cdb1a06055c052829daf5e5632147c11d0c92003404c84e109de1b6c14786230e0a1a9c14e83d52b660aaa14ec099003a047423f84e109da0a3c331842707d20a743828e390db613bc35380ad001a338427892b30b4e51141ec81c326a2070c4d591b312bd169e670829927d20f6c642806d28750a3e14e8099023a007423f8649001a338427886db28e6468c10d828f0e161a6436583392c26026467084ef275604742c2857f003a003427884e12566150c1ed81c9164240e4a43887b0e42169c1a8429d8132007408e847f015a338416f84ed09c213bc36d87070e121a9ca39943f0436099c14e8175285215740f8806d1fad0a7604c8ce109de00741478585001a13c427092b30a860cc41ed8861287606dc98491b1122e4f840f3d06b0c62342c1a8411d801a026416f84ef09e2138400e92b30db65744059802303ce16c434a80030f4e162c08e859310c256544d08d2483cf007404c82df0166025427081e70afa1aca0f3c01d01320b7c059809504d6574400684ef0db6150c38387090c5a18bc14f864729ea162c2c988612b7e0f6c0ba83510aba4c2448b89a11a15003604c83cb07420f4467084ed09de007415093ab054e0a5414e84f109c24acc26b81e708d611fc33785b10c3a1a5400a929118ce) (ReplayFast.packedGroup 6 0x51424982232be20034029805705be463405c9515004e575408f81450926088c97b8023018658e443084ed004a11ac67095a309ae1e9c103828f127e20040fe42238db6199c9bf86952b5d07f64d58e251d52061c0ca8f9e8187014c00682df00ae463401195a301850516029800d05be545402b918d004e575408f802319c2568c9d5876301862184b1c94c31dde304c49f40c3818605cc0a381c6823f003416f80b9231a008c012846b19c2568c26b83d10186047c27683cb079e37d4a1382230f4e38c482f820722324d444d08b890f96382475484c11f7d047e67093ab0ec633849d583d126a24d52061d2b5037d015e00680532a2a1b6c2a1870905be338405c918d004a024c934859900ae52d406194730b621a8c3d3820706724f8469240c38a86014c00682df01724634a8a86db0e1249a42cc8057296a009caea94570ec60094670820701264ef4b268a2d06724f84892405785be463401195a307a24ad40de405380a6030c02b9515028a047c2769351093e338416f84f105362184006870b0d320ce4103802501a63762029c0c300ae545408f84ed26a213c414d88610616135c1e583cf284e1e9c0298c4d03f9047e0a2811f080a1a6434b80c30116141483086cb00ae4d4414d886108621a141f382ec88630514a2e811f080a1a6434b80c30116141483086cb00ae4d4414d886105be15740ba8337079e52e406b9354823f13d408f4405828a0a6c20243e7aa320f9a202c2df175a1c2a14dc14500ae23fa0a2c14502de157498495f90536015cb1284f117ea218446a8e7505d90f9e7a99026865326141948dc903123e6a194c18b136d0bb649f88011f9d0a6e02b8145018613c42728bf510c2022c36d945b0f4e2354699943d0e0e44aa0fece2d127d079e0cf8fa0828b015c0a2935117ea218416f8d732baa009c06989ab189a24fa0a2cbf500ae2184061830b09ae0b7c3d3814503ce13840fe829b05da05d41ea855d08561c342c59351072624fc19492ad0af90ca670f942d2152398c9cc8157047a4f8a176c1fd19c2030c0068ae2853707f467082df17ea015c43080c301161b6c3838709072639a449f88e1267e034c06b83e707aa41a20fecce117ea015c43080c307964d4403a8c4d07cd079e3d38bf500ae218480883cb00ae0514061808b0a12131c2cc935114161e9c67082df084e2fd4430800d0a860f3c9bf807501ae10c4536414599c2030c00684430aba05d457180c319c2110c2ae817500ea015c9a884ed0f4e109c5fa88610616135c1e7905f028a4a7c49f940d1e423b747364145888613b402b8599211e101203ad18723660cda02bc05700ea13d4278811f830a125a03ac05700ea4c2428986630d9616c40ce80c301160c2c26b800d05be33842ae943b27fe05d40b4849709c2464c3bd945727722b8c1e78e1f00a6313485182ff1ca23b6203ac42700ae11ac0ce80c30616135c006854305be33843d393ff0e1a047c24b849f211213840a28ae3267e0f5c0ba83d50aba387c03688ad03ce01d419c8147060230cc24c861b05b207f4a8c8fc127523aa20fec1fd08e6517c78a86ab16122cbc1d58aa483cf1b6c19482070e0e00a40a381c0828b030c16f93ff00ae047c844849709c21e9c21391191aa20034670819d06160f441e583cf1c3e051419b869923661dec82f8793175e2e2478f92730e5a1ebc1ac85a6828b1b6c103921500521c1c49c411f88861574a1d81690382110ca1d82df27fe003406180570f4e33842ae817515c60f3c70f8169029a0fac00a84e309da109c0ce808b0616135c36d870716c248548d9811f2a3239bc80b411fa0be3c7c70f901d144a351496c8729028a169c790958a80af047c0b784f117ea0b7c67095f903e21d8c0f3805707ae2aac7ef4057823e079c0b784f117ea003414d83db05da573c0e280571e422aac4be42ed801a047c0f3829b07b605bc16f8ce103e257e43b180c3024213c45fa808b0db6150c383859305da0ccc42a91b30b790bb6b2d93368537047c2788bf522460f6408f81e702de0b7c67081f12bf21d8c2788bf50a861c245ed8593037227920f3c11f02de0f440f395cf0381079e061808b023e0c8427884e50db61c1c14d86a6823f030c0068ce1023e079c4ea8ae302ea0bb434c895b06710bb636d870b0382187417649d583ce030c08f8ce1001a0f2c96a877b0d320cdc4adc207005224e6af281c08ef7022c36d877b0381079e061811f17ea067418584d70b26079c386858b0d0a24e417f833502ea157498494510b16404249cced320124b146e741e78b261c1c061811f17ea30341e583cf28ae022c9db85930db64ef40ce808b0ef6338418584d703ce014c6ce8c0e83cf4ef42a184e309e648548d98d0b14d9047e670800d07ae0f4457140c3818653c427284f702de049408391932bf213d42788185092e047c01182df01a62184a5786db0e0e166494094c6823f047c06194f10382030c0b78ce109e2047cae68bf509ca13dc0928107232600a4a78854307ae0f4411289d4823f2fd406184e509ee05bc0928107232653c427886db0e0e57e4a63811f2a1e5464692411f99c22fd41eb95312945030e0f3811f1272030c9a88a430726256a521cce12755256e16f93ff19c2256c365937f2761256e49f95191ea64082061c0c31272047c0f38ce10e1a)) (q (ReplayFast.packedGroup 6 0x1a5435085b30e1e0e8ca78870483cf079c08f44c18b6217c44008d32856735cca2480530959079ea528d1e823f047c05e83d1079615d43878ad90de60e941d182b30982135c26686dd017a57742bb915f0c42119c290851f237212b4b4b89ab287a007406980792726431c988895b1e121d2c39c8c25034e079a260c0bd023e0f442ba870f15b21bcc1d283a30566154c2a884cd0dba57742bb915f0c42147c2569697287a3782159c575099a0acc998857722625e2c95689aa85674f34a5289f6851f088c77b828f01ce08f44f293931e8a155c2608efc854738b480f411f823e0f44151901d1be63ec208fc11f210a047c05e83d105461c3c56c86d907460f2c15984c509ca50f436785f089cb16742848bf52b2e167449b91a51dc50ace9e6859d17ea24fa08fc0bd07a20a8c159811f0db61b3449f84430689047e15983d105461c3c56c86d9074a0e8c1e580bd0aa6135c2ce8c1309ea4de4a1e81251a96148c3678023100224fc08f80b709ca409a08fc46b092e500c2de811e856702f41518df70db61b3415983d113ed37de1e8870f07464f344fbc345127d0a8e151943927550a8ea5282a3017a0f446fc86db0d9a50746b984ad1bee1a4c4fb870b0a4226aa6fbc6cd0db6154c6fb4df9a94a0a8c05e83d115b21c3c36c85531ae626ac29397429bef5d0c4d542a3817a0f4449f8df70e1e1b6c3668a6b283a0a8a6fbcdf7127d0a8e40082a31a7e0a4a6fbc3d1088e1c34a24859d175d37ce0d1819f2246148479f4d3f8d2634fa595d34d165522660ab88989b9b18dcb39413582a204d2680c6332cd91ed602187b4882b08bc20a422d845a504265bc0971a01053e0a79474928318744a04c6382d6318a201c44108052f0e5e18cb68473090411c4b718b262dc2661c65526d932460148c908b8b19642e24ca78d5e4d92651c6cf194d32660458c9889a71b742694b3b8116328a47fce3d1bf606b4706411d876a047239bd2d720491c162ce873686cf56bc47f411d96760d9a05ec3cb017a047430fc3d11bbe1c3c33395631b19047605e83d1074a568c6c640bd817a04746e684f71986377c387861f0c3a1c14a1e4cc387a21b6427b8cc31a3e50f26e6c3d11b9a02f4ac781c11bdf16543874dcd817a0e8c9e64cc38a3e330a08ec4ad017a111c6f784f5023a03e46e64def82de157a6f0c01d0a423b8c9538f489bbf1c3c6ecc6cd2d4537360778d8c817b0f4405e48ed888e342205ecd8d017a23b26cec3e914d123b66b99122817b36340ce85950e1e35cc56c85210a3e146436c83a5074602f468f86a6817b35cc2868e1f003a2a4c7a4901d017a23b419f90c8817b02f48044d8d837a14840e14d818ba62fda6b9c0ef27fd02f67698dcf217a02f48244d4ba7e202626a4cd8b04fe3f226a2c649291a12723b2c7651dbd350e15e8da491ff23fc8c64d3f8d3e1a8ca1e4d0badca134a680c2d3235130066008d01166e0eac5874d0198022aba661c3a329e2070260bd403175d304e5fa8c1718263b9260bd01f01ce42a208dc1570235304e80f91c71f65303e87b8fbb0316409249acc0f126a3a5c0c58e80926b303c0ca8934981f3b3480181871f352ff60ae81511e592fd67dd8eed030e40925d7cddd1f7606248124b61a2da4c7c91e4b3186620c7c19a4b2ba80a08a4180833295df571418481ed05552b8e7668ec1061a3a9a56cc6ef0e1d07ae02781eb17e12aae76d8ee71bde4e547524a69990a0ea41398a68954718c431b8a5894db330c660829294cf5bd412d8124841b2b8c1064a5b804a07a44404a4ba2da4c7c932429b853640923e0c7c11699290e62194e6945b131c2be4a25815602bc64283a894172cac1bf8ad893ef187427984ef0d0927962f389be93ab296c52c49b78c6618d44ca49858342399a100c2010312061c6a5497792ee39f46a18f6092ef25dc6a181891aa525dea668e928d671acc816495b8b9a3c6c795493da202432419f8f489273188c30982ad1f96571248ac1e90441244e230859891ff192414a862c87230e4474546b38d663abc1868e9c91c327dcb7848ad833235e242ac18d031e37223e5ce85033236023d3c649055d1e4e324877b84ce0ab2342c6132e5d16f670492fe8b4f3acc8179087007242720a2d0a7028a038473043a7874e3bf470981b11f410e9e2d383a71c01169e0d781ab1e75094607982508b47199c06b4513aad2310cb1f4145828a429a282c18b030e3b42272cfbd0312377a271c1891ba91386a7681bc888713dca1e443181660a9cad74405847649ca1f3c4bf1229007600e8912874f06b4729439d874e0e7449e909e85db3b8c6ea818d1f610a6e7dd819f1e9d0a3e7828fa9033e3d0a111d0091e1a06b47b041fda80a0cda0a2cf49219241f4730800f82a6003a061c61b1661015e16e94f51661014e231809a801b155402b816f001a4c242ae400d80ae05bc06195cf001a014cad1814509e217c4a574145838e2182061c05702de13c427a84f7001a014cad195150db6150c383870905be33842ae95f90172463498493ad185e008cad79269287a0a4ca6386450b32499418e91b329d606f40e480c32a3225dc17f8f4320f60d0486140c38186449208fd1151ea2434c60b911a81870d44a2f8f150d56168c52c8b8f165e1c84392405780ae014c00682df0172463401380252baa) (q (ReplayFast.packedGroup 6 0x3e7c85d909b1e72411c09187d886f33e548598f3121c20de48374e579b723ae40c68f8a97172e2c0bd8b2c8863395c21880b89caf124c1b34e55a47a0ea26fec6dd0c321884230964286570cac6fe900e9ca7091499f835c9ca3022cb7f4ccd8d1e1a8466680149c2f00541f590889c073fdc74b83111f991aee35d8b769c033e5c86c81ad1e6536669c2906d0551353634786a30d424512553cd4d154e3662111ce010445235646a8e571e7e06ac7d248d591aa385c0d68e029c833b8c864830f21d937966f281af1ce1388693088049c0b1924a1f9133093132266448f63201606b47874ba9802a0fac60248c99c8238f40d68e048ebb0994a844745975240fc98a8dc28307040446483630e8a1d740c14c0f981e38848054e4788824c62710cc0f1ec606bc7104e41835e38f2195cdfd065538f672c8fa703563d02716cfbb1e9e06b48844445888a091a712c15502b605847354e15857608bc978472f9c2a068c3974e159f4e06a470c4dfd9bfa3c5c78140b5816a0a6401295e69c0338040d1819f1e7538067d081a71df937f60d1819f1e8137b619f8bee99133cf495c4c0f981e3e8c0d08e54981f068c0d48e149577079c55d85971a612aee94081e783ce0d42546cc890669282e114839c92cb25945058965070e0e3455d498ba37a0f6a4c1c3d50665079e38781e7224637b4607912912df269c2a289ac86ef03d41bb95d2923337f47f48e211fea3c3c0078fda86ef4c7c245432b9ece06b4789431f87aa43420f3c5971c4a1c3c8ad891919aa1c3c48c915b1c4a0ddc36e898b21da079c1ea90a722020c7ca1882ff0c2618644e189830af6380434b888706564ee4418951929410c7ea67894d04fa414a0f3d0ed1232456c1bb86dd12de022ca188b31151a184c30c831f0af61a5cae193b900fe17c495e81e7224925be4b78e010ca2221c4188993248e5ce24c5d15b0959253e26392692d910df64c5896d06fa253a712c6dd0e1e456c55086470c1a0b4434586910af618ac31084671b7e527419d86ff0be24494a8c893506524b0c03b96429bff01fc6ff4e0b87760ed44b841e78bc2079a704caef0d4d25be4c6895106fa25ba700d6ef1359250e4aa930b1285251e4a483af128d37fe03b84b49b7f11842564b1786fe2c5a2dbc5b704c1369e03d975c9ad336fc6b483411b4d2176327885c9bfb37f407380df1c8137f67f480e11c4137ee0b0937093032a642a28a9a9287250c1db898099ab24d466a83289bf3463401282069bef22ec8944df3888210ec1f441ff83fe0cca321c6410c852a3619994970d4a32ac2bd42db843e0b6a50fc38f143d25761c2894c87170e141c5895c92af255cb8f8a8c9bdb52d425644db8976136a3fec7fd0b412db6b708b6d0a8a2de2158cbfd05623c42640c267005d0fe600a83f912423202636cfa71dae06346e94bcf98da06245e74de9815a2fc26f0c4432799364e5a580a114ad30966128e991b2606347b34ddfa15241fc15d91029ab3375c772818d1f6535266a48d3a9a8708f411a822f205134ee6a182bb057e34ea6a1cd431a793526626818d1a33346415d82bf1c15346670882bd1ee931366f48ead057a37b2612cc251d0606246ac4c258326061c6bf48d5835e06c4780477b861223543bd4c138c8209743814be1a6422f840d3819f1f492f8678081a31e7d2bae5758feb01ca3642575c0e701c636d253bc447095d29ae00a8435085a3462445c78711150dbe1b786a6944b35247f24a098dd246143734639a53618e45f0887893ef488c91286e693cb44dc8ae46438c722962142c879050a44b231dc65d0c750dd632e864304ba527c1ba87870cfa4b224d0d2ad0599256e4ad849a930b118c06a495b88be59aa2bac6210c26126c24f84ed0b110ace3199203292902f61e780bc838b261462a40bd838a0acc1e885b1017a549437a86950c3a18941bd854312b614846ef870f2d82303484494030ae9256e37a83c88567111c05e81c50d421a8c4ad82b310de043a4adc1c5017a1bd434a861d0a420f22159c4470c4e12d4159969c926f062463348ffa7b623fa0e2c1c5017a1bd4842870e91ab4854ae248398fbe105a382ca7715d620e230fd6fb0b11071605e81c50dea1c3c1e88a6b294a35cc27784c50c3e545c0e1461f8e1e0dec2a185750a424a3cba24575935626844fd8a0d0ca618c4336885310b649ac39094950b4228222abc5950381071605e81c50dea1c3c503858a8547568c0e341c5817a1bd438786cd038a14840b4870b051e127c30f928f0a42146c02c84ef2e890a3e27696b6838b02f437a870f0d9a1b6c0e285190a3a163c384828f091e124c23f94730b120d9c1f484ef00ce1a9c1b78a24851f02f437a870f038a16542c7851d06f6150c14783510b42209c935949514210a3e05e86f50e1e29ac1e8858909ae13c4626828e838b0f4415180bd0dea1c3c53586cd0aea38e41e88557087a268443781c51de1155ead085570a81071605e86f507a21c3c36685751c72071453589a1127e176681081871f6915d605e86f50e1e1b34385849f09da37f42abc4cd0b11148e3b393c8826b040c09a44e5802a0faca248c05095913068e094f283cf1764a8c411f899a457a05ec11f250202f41e8811f0d2a18740f3855109ca1c2c29084c10b6217c44d58d7311aa3492272d3bd0b62) (ReplayFast.packedGroup 6 0x16fc9f585970d821bec44192212ece1cc4a5a837b074a0e6c5288b232e0e2c02398c6c10ca61bec44192212ece221c41887f9095a2d1469084510ad618d4759472b8dea43ba2dfc09f223e131c04f85810c1a0d4493496c9095a182c2df8b531046297a2dfc6530d821bec44387ef0b7e2c449058a3a8b7f1b0432986fb06fe24342b588ef148223cc2df8b4c8c17027c3868ac90e56182c2b08597013e2da4398885716291cc61cd916d16c651c4a5a820b148a07cc25690548e570d4430585610b2e027c2aa8795159234a436a872b16d22d5c58a86c10e611cae1cd96f71dd6045c5ab460b9592027c395860b108a16147468b6911f623dc58a8a452dde16fc5b14845813e1cac5ae8b3d0c1a160426384ad148a5b24411c0a11ba91cae3958ac8902704ac26a915e8e571cac1a847958a8a2d5a395c7fd16ad182e04f839b28e2182c8b694b5041628f488988128c172b2404f839b2dee0d442aa860b0b2e2d542a28a548c17027c1cd96f728e245b49b7915b041602dc256839307ae40e225fc70d013f027c568809f15be027c3878351097e182c3959767103a1fe422b86530946104456e472b8c1618cc35c8ad316e22b745668abd2efa522c56192fd10f1182e33186cb2276509c2c98ad32ece207c43d881d0b6218cca4a85e529160dec76e8ac3157a51c4b7a889e897f2b2404fc09f170a1c3c04f8b5906a212fc0ce8457071a1abc36886530c664da48ff94a710e621e4a3282b30d06074c0e887f9106208f442284a722f2023c0638741120650da25fcb7b0b26509c5c1838d0ca651942f18b80850b0e3435786530c665dec5ef82b328ca21cc21b823d03a607449d9409f8e1e12fc04f82850c165d9c40e87f90e565d9c4108787103a20c43fc84570ca6128c59a840d06fe1d8c99785e10c0659b2305c60b06a21ff43ca8b928ffb15143fe4795974a2ddcbbe8b5128be4b8a305d4270b262e4a142c2852ece20743fc860b0e57115c32984a308222e92305c8310ff2115c32984a3081a1d8c2f0966d0c622e82142cb711725027e1a8870f097e213c04f936910e2158cbb388770ffe23a48bd887910621fe41c686af033a194c3198d012ef619cc43985e10a8e152411e81d31646243c485860b0e561ca45c8879510461d8c2f7840d050a12a417482bf2745027e9b488770ffe23a443c8871071a1abc2c9942722f620c43f7819d0ca618cc680977b0ce621cc2a38549047a074c04f860b85c61bf43fc84110696182c2548047041e1d0405d82bd0e560b5c463409f96662c2c491892716ea4a54bbe809f169d213e9b488710ac65d9c43c838d0d5e2dc441887f906a2067432986331a025dec33988730bc210dc2a4823d03a6243c485871d0e321cf43058b910cc61b2c2f28763168a103425484a3089e11648f78eb7018d1feebbe84ac8c171bf43fc84110696128c25484592b4d12fe5b3870f097e0d449b488710ac60e34357860b16ba31f458a460ba6d221dc3ff88e90c165df45ab460b8b26509c9b4887910622cf45b28c2d0ff512fe5b8936910e2158c3198b5d097e213c3058bb115ed2c7690d920a91170ecc445974090af0dfc42b456badde2224390888710621fe43f7865d198a5284482856b254a5cfc2d0920b086a012411e80e10a924bc226ecb1d164e151426e4f0585ca0aca77ec4ad2eed1ff63fe88e88943194c2504ef7890e25da773cee714993bc659a8a5d155a2c348a78ba4971b12fc5c64eef871a0dfc59a4cbb870632ea773cb8122b22daa76ecadf071e28a250fc387143d3b46b5490fe957f2e545bc938f23ee23a2532c6330dc91cc617b873092af255c1c6838714c928f69e18ed090af0bdc42b4a2b947a28ac55f4a3d87120dfc1c68a3c958f221c4418ac711113b6e05b976d017136167f58f87031236d26b8cd850316065c6b84dab9b563df40c48fe09db30704a788e6c9d5f1b0475744ab8daa19642554ed38cca0ae2768c0b70172568c011807724813af62f18b8e9d730e0cb824eb785ca2942759d17910891bae3298b95170e297c0bd845701521baa757c6c315f93a7612f83b328010b6e13682da94570dfc1c18a2a9b0f059ca3e44ab882216ac25f920109563a7440e80bb04ae1bf46c382e090130ab41d445c9870e18cc8f285c9110649aca4845fd901217f204fc63308a25cfc9058471013e4bc22fec5fd243118e62d48638956f0e341c38ab69d5b0e34754c387157131f60bd86e50c0215a2381d31b18fa2f1a372c6e510e2158c0bd85690ace183c34387029d4f04840874cc38f76198c6614ea58c92086c24c4bb18d922ec274ec45723ce5d9a74dc4c926813a3ea6c8ca08bcb18d42f245c58822171242bc17b10ae1824908482f870620ba375c17b0dd53a361d2975a9d1712fcb224d4d8d2a35326c3c20f06951ab636886ad09764d7cb45457780b215da100c2011b0d3a161cd913e9cf339e40c5818f1d3539e674281951ed114167cf8505200d39de80e8e7589c63ec2738d50f1bc1312e6258c6a9cdf55d46304e6d803a1bd41c94e6b8d3251f21cfc39f2795362e11d93889aef1e1c43e94948f371e6c85c4d4f9aee39e46c581871a9d39a62c196209b0f3a346c3818d1eb5399e62681931a75003e070800e9cc70afc16190648197474c06541238246438243fc58110fd1d163a2908c8247)))) (q (q (ReplayFast.packedGroup 6 0x42d47cb911d1e66439c0b08a71867e3a7a493c4ad15f240e47618a712e12249a57cc4ad11ed2b2e25683d70ad52afe1c4837f14752a9e0c48dc6952747047044a3d9b8a3e5c0c48ffe822708e4089866f8dea1c3a089c239022619bc6ff932b258519be08994f1047204540de870f296a2694961812b07b601dc01180d505d6539c2b543bfab460bacab14115a49a5542089c239022650e42448481072635440dc81b703b60f5c1ec88ed0e1e12d48cb8cb5085619bc6a5803d041a1acc1768389077e28f407092f1022a38946aa81911cfd0bb63598e571ed623bc1768122822708e408985b90e1d29d62f18b2e91f736340de813f0a6214ac29993f306ba1a9c525824b231628740f68880822723ec0dc81b701e20f5c1ec8a4b022640e47618a710516249a538c37f280a29547908a7494ab28f4a028d19031e313251ec3bf057e279681b8ea1061a3aea1dfc3bf061e0c346f343bf9c1e063c6f54113847206dc1eb870f296a0f640dc819d1f2e3b2486c8e4b1e662df48498113022a045c15f833f077e05ec57c4987980226067248f31001e41ba49cc2bf1c5d23ee04f8239072606e40db81d907ae0f6438788fb11ee0dfc81c8ec3121a4604493d4e905ad2436a028f211a9229d247dd4b524ca0dcc06186990d4a0a3ca05853c91ef3e5c764818d1b8923be553827f1ed516e628285b88ad715ac4c388c78316065c6bc456b9b8a3e5c0c4856a90af078c52d45b99e5e15aa2bac4091c2d155e00790708a0b14140c581951cf914167b0818f1d2513ce5639266887739e42824239813e281c11c843b0e1a1624279443b813e281c11c843b09e7027c36685950382070ca788e39003910ee04f82390e1a57a42c5843b079e155c0a094f109e61b342ca870b0c46070c91e8e390d2613e46b9857489f31314b9096a089e7162c36685950e165a9c1d481c3098a187436686db1c7224e435384ef09f25a84288849e8877027c366859504720704a788e8707250bb61888a590b723b1a11cc09f2d4e10ecaf4870d03b60f641e884f314de281caa88589013e1b342ca870b2d4e215c0da839d0472089c114943914b60bb242bc09f0d9a165438586210c26071c71c88b7095a0bb2279c09f0d9a1654385862307a20f640ed870d2bd21b6c463814129e2281c93288ef10ae23b42798efc91df0f4404f86cd0b2a1c2c311843b2bd21c34b5381db07ae0f64463926529e205042628b990c3a23bc2a884ef0be2341c8868bfa91df281c366870b0c46499426296a1081a472c5fb85070d52465c87788ef11e647fc6ef8a7091e72adc56548ef9d5a2b52463c8c7013d23a635b94b5291110ee04f86cd0b2a1c2c31186210e1a0f5c1ec83d111d201340a094f12d824994777843b0b123b347cd81172aa510ee04f95e90b2a10ec42b88ed1c8113ce30e8623288658f447784f28877027c26286cd0b2a1c2c31192650c425b040ed861d0b1610ec47684ef0aea2fec477ca1d2b8a220221dc09f0d9a1654385862324ca3bbc21d943921dd10ee04f84c50b2a5a84366870b0c4649947778d07087643ba474c3d107ae027c2ca870d0d9a1c2c311926503b6027c2ca97030d9a3bbc463955111d2162426688950a8207c69ad81f091d342dc86e8f351d9a0cfc08b8afa918f1b342ca95e92d4e1314ad0853b087a108c01380d5038d215e26291470a05213e87a850f1e6d2116a728e3a90473e74767818d1b951ff627e860a8b7f5714a6e41f581e607d4a3944918b7e124c24885028f2b063476645bfa99256bc2df95fa8c1705ac9744601ab6e3ac201dc649007516fe61882670c5a333423f964d0a0515ae80e86f51ffd145e2d28827104a48844f244dd9ff6169225fd2070c02497a0f3d2572ddd027e1a8809f03ce12fc38684dd16b22dec5b58b871d5e12ca25fc09f03ce13745bd8ad116b2115c32984bf0e1a52d42c2859706f60e941cd8d2f149a2c7c31b825d05ee4a4a25fc09f09ba079c25684bf16862d645bd8597170e448c56386f522ba43bc2b1925503163eca271cee32aa204ac961901d1f62008c03b80b309c5079e04f870d06a2137404f8b8715a2145c5b581170aaa240c48489070ad6160c40985bf1d0a305477481e71d2e2c7c2a5854d06f60e941e583cf03a651047608eb52e0e49d22b5c351013e13745ac8ad10a2e2dac08b86530aaa12b45a184510c6a15ac3058795163e45b41b996f715263b9a3cac6d906fe3a748768ce71d9243bc4c086f10efe2694aa8857107b60b340de460b96d615342a58903120e0dec1d286f507360f441e583cf28822c7c80e90c9214e5c1c17391ce8ad72c7488e8a4d06fe45b458f4517813e160426384dd0c1a49a45a18a4d2d9212b441144dd89ba027c305851715a65d9c40f88892dde497228bc351013e137428b8acd0e1a412c57045178c160d4404f84dd0162183493494b30e1a28a4561837b15c2145c2b546eb84ba1b5c91745bf87a2456a26ec09f0e1a027c30583510b7e1bac3988071157e1372398c6c124de412c4418b6f24425d9a375c09f06a216fc30587fd16f21bac5a085831d0a2c6c1bf873114920e948ad4731ae0e2bea375c6c124de2224390888710621fe4369865308a215ac2d0917929564fba2dfc5bf0b2e027c305873100e22cdc1bf86eb074a3a3499590ee8e63182c1a8809f0ca6) (ReplayFast.packedGroup 6 0x14e22e0c4892a0e55eca88858720ee008c09291fc8123024447d86f500be15aa048c05f007602441df81c28123027c02f88fb0dea00ec1ed81c30382568c09f80908b7321a48908435221d14d602480431c4e396c29a8e5e88f74bb492d82f08873123423d83df0872175421145a78b4e35540c48e7e8b4f064c0c38d7a8a0b14146a381891ce514160c981871add045628281148a9f406c21990128a5b24749f68ada81230f2c9f9835d0386092c048888104ca558a252c89923e2261a1f4d1cb0cae126403d92ae86db08a4113802500f20352151c5a71e4d04b68008aa71f3102565158eef143d017e11c83d907a21c3c378836d00be1224a8393f92af6574c04082ab004a082202fc36d07a2076c525836d013e08e401d83d10e1e1bc437680950b0e11fc247812d0db20f641eb81c90a1a0a8c0a081b506a2017c2d885c10d9e0fa4577828b0a5a1a9c28d890d094a0dfc7618a5515062a1428b8a8e894b300476290db21aa204486b43e9825a0724afd80250416243455f879a80bf013436c83e9000602b4577828b0a5a19a4316826700bd0fa60e490ef157e2432151c03b038e08e404f83d10e1e1bc4376836d012a076c1eb8587054602b4001847f0db2072406a83e928ce24341bf8f2115d90fa601d81c70472027c1e8870f0de21bb41b6809503b60f5c2c382a3015a000c23f86d90a1a067406a94670949025636c84c5296a3a249e180250046024c04a916d00060c241f443fb956a0dfc576436d87a20f641eb803b013e53641b6814110b2161c2a7947122da49849328b2106e630fc510862304ea133c65188350be2095468383fb1be6030a2a7c09f06da08e442c8587036a53c438786ed0de20f441ec803b0f1a11dc24085b90e8a0b5ca748823157e153a2dcd4d90282316436c91691126099c57785b918de14b467e474586da53c401d82390e8a0db401d94f107a2208a3c6c36d29e21e3242cc36d007653c411c870f07a252d442c95bd1ab1002e00591ba90b3076c1e882390e1e52d41b694f10dda027c262850709621e3601d8d588e8b0de4636436d807607640ed836d2aa2071c3a2935b197235623a2c09f0a72465c6ac4657930a12621bcca1907060e243c6436d86da08e4387803b07a252d4ade95011ab10db604f803b07ae0f641e882390e1e1bc40e394b5098a1bb40ce85390a76103434c86bd0d9e0dcc51a94e1005600a42f8874522d258d412b8229115a0de451b86512162221c44186fd229a195c1bf8ab506da2b4a32bcb3310b2195c2f18a88946f437c59b837f15c122b611c8c008e8b027c01d84c50a761b3c29c82390e1e0f44a5a805508460204112823907a20f5c0e4809f0a1a067479084a50e8a22b2252cf3320e2129485a4a35813e131429d86cf2e4214e2517cf611d26063c7ff49879fea05640ae8e94924f50148e8872290d310cc21b91108cdf3ff47ca81871d8916e60e3814110d200ba279cf991b8e063476541159e5e3ffa02fc02f18de33f201dc03b00be574404f84ad181a162c11c8115037a53c42dc41158b161bb43788c0d09e5017e01d823900be53c408a81bd2b46558c175866f07b649344d2411587a2045202fc03b0912017c11c870f0dea52d448681c90b7124361a88ac90b4a209c9108ad32292145c567403b80be08e401d858b181a12b42b581c9115b0d442d28825226e48fa01dc03b07b20f3c1c988fb296a4b0c6ff856a807708e4337803a8c0335a40c48fa31eee0d0c77f405780ae23da01dc239013e017c47d94b5121a0f6c0ed81b7037252d448683db03925544300803b0902015e76192b7031e22b201dd4b5121a015c8cb803a8c0323dc8cb8600807752d448683db2aa207241a8860100ae50e465a85a51052209401d8831226e249c5518a9728dd015ea5a83db2aa2030c24f916900ae29bc9fd8ec28c030d4430088f7287232d42d28825226e00eca268927a9522b849338adc921b0f5c4d2839291f708e438748b581de465a3a2c37f071228ba089d04121ce41c458390f080bf027c0898587098a162c37686d9181a017c1ec87452ba203ccb1f81bd0166292c001853321c51d1602f83d90226162c2568c0d0ad50bb693e8c6080bf027c089858b0dda1bc4606805f2ba20bb43a286d907b6076c74493c31496008c0498003055657148dc474587ae3632176c11300be574404f85870b161bb437886d9181a08e417684f307b5155e85a8f332126155c72544f38b0e13142c586d903b63a249e18a4b0126287404a800307d358d431686a70d9e19a2176c3d711f606f4a788ccc80bf027c0898587098a162c3788c0d0472017c28f85211b2e5404276839303720f5c279916d28e24984b7a92650416188c31582750d66537c1f4802f0be208a41768d49071222d2279c393039212b457c837f0e8a58d4154890d1d85017e04f81130b0e13142c586ed181a2b2c02f83db2dea0dcc0db94e10d32141c005853c80bf044c2c58c0d095a15ac04f81130b1630343768587098a2b2c37886d9095a08e40e481b9036e249c27d805f06fe1d14001963515260aa4a0286cf1e422ccc5748ae515e213cc573474587120dfc7688a35146e145c51c405f83b204940838029036e06e436c84ad033a017c6db8b1d1b121d14b1a8229130e42d258ecce70a511d161058a87095a36242f88d4b0e8a)) (q (ReplayFast.packedGroup 6 0x39da0f6cd4d03da50e46ff812525d200a427f82091a8907b65138497291a472cbac84ea827b0f6c05e803b015e0f6c1d4870f0e121b6c2c58649027a53c429882010722353c66681ed273625dca1c8477052218b43c98fc32be20fec6a485f1067a29f4ac38296827b00ec05783db07521c3c38486cd0db6162c262850d0a7a15d409e81ed135625dc2408d51142228044f088af06a20a144fd41ed8c92524c156862d0676118cb1880d8827b15d432484c509fa14a2057c4c5007604f41e582670a3e1474290855110b21b6c3849403289226ac057893509ee23a4615901c815f05d42c5950109de124c05780951cde51cc35395af263e07b403c806728522fc2057c175007602bc60f942f0bbe200421d4267827a0f2c1ea84c50e1e1b6c366870904ce24d46a694f125de470429e8029004613fca818367056212b480e8fb1031643b21b3c09506ee43b2158c0af286a465c7e842678076162c244826729e214c4a3185df0be210eca478a2e84cf131429e8267087e5872133c03b2806131424784930562099c9f9918c8563008c977868c84cf131429e89ab092600ec05682b1199a10eca6494730d26099c087841f10010ac69778d410052041c353950312c509469f980b2827b094405e88590e1209441d483cf0076500c9cd86cd0db60a9c1508279098a135c1b38d4d00be56bc1f0850329e226ac29e83e508d211ac23c9067028a36042dc85bd11f60ac444c9101224a3984021813c86cf0ea4a0182a7181a11fc24480af06ce16c466685f10a2753c44d588011a49094601d895b0a3e14842a9855110b21b6c384940328920f6c2898251127a24d427b84f5185e4ba24adc8590db61b3438483db12b653c449a8ccd03ea162a4adc0f30076500c262853d232e25042c5893d2caa07d24a0d0ed0076500c4d5809504f20a6488090c920a640747a482b1272124f601d89ab0b1607d42d8893990025024638485980761672422c859108922b615f82bb1159223ea7893cd258601fc436472984d24c7a2d3c4852bc50a9649c82a51e620d048374539898a1ca49ac85388983169c44743f389821a9a14bc3f3052d1dee348869d0d2e1a8426296748a5f00948e945298a5e14a48e0877a91e703cc47947cb8f96063c0c88d5a92730a9419f833d1e392436486819703163572486cd5f03223bca47dc037006a4142479c1f52c8523b693c90dc88fb4b0c09580772c0d0f8623e83e091d3147ca6348d99dda06646ee48ad9cce386a44cce43214a42bc9ca9030912f42dc7c881911b81224e7888d6b03123c021dfc6c3077d21b626685390a761b3c43648818d4a14f2434d0fb208a43941418ab290b30aec49c4811a16626048464795a0de423415e8e488d1b3334283868d2b5d0de66d88f8303123f9a11ccf85031236ca0dfd305280a296a04fcda31d56064c7e9403b8076027cb62809f007616440df823907b20f3c0e094f1072508e601d809f242606fc3ca83d11c7e0f5c2c88e8f0c4218aca5884ad04721c3c2c09551104631b41bc82dd05b206d4a74903900ad1e5604f803b296212b40df88fb0dea15aa0dfc03b013e06fc07892130c4a37f23c6cab7162e23ca284ca4307b506fe04f803b0b2208e438785cf2ba21424a7881be8a1300ec04f82390e1e173c37a8505895a04521fdc5051b05017e14a82a70c5900ee01d805f07a208e438785092aa205aca5a8a6707ae53c425690ed127a0fea3a2c4d1060e043a0adcecd212e437472690f321f23e6c019815b0086038415f947f086e4d7228ccfb1031e3b8a284c05f04720f44387803b013e1d143ca851f0a323a143c686d90a111e563a2803b00be08e41e8870f03b623b43c694b51d1a02e46ac478d8472017c1e8803b0e8a23b43ca45098aa21adc47485088e8b017c11c83d107ae076c38781c90076027c9dd8745036e1e3425691970c8a236437b4745813e00ec11c870f2776027c01d82390e1e017c0ed83d10e8a1e561eb81c90f1b39044864745895a465c32286f70d161a4429b47298d161a4429d47279b921e547cd46ed9dda225c89443bf8d7e2c2a02fc03b013e017c1df94f10dda35cc0de46eda9e21bb407791971bfe12d409292c30882134429e868b0a011bb6a7881bc877f00ec11c83bf003a24d4ad183a50e1d170684c8536877f017c01d801d01ea24d411c809f0796070c0de852b0a6650e465a870f0db20e941cd86ef231a37e450e86a7128234cc8f68c01181504f697887290e4e0afc3b987d71c5604f472e4309867a29fa02fc03b00be0c24194893529e20efc0de4309879e017e01d805f0652017c01d8239013e17041848ad902de543c38781250db2041c8dc8ed88caf3e94271d00d03123742184c5c129e2017c70f803b0472027c38783cb0db21bbc379839b09c613146a685011db259246c281bd04760c2429796490562440432b8e751eca364480c8f11006229c232bcfb70bab376c0c4902286131314a7884eb238214f49748a1d0612472c03b81ed28f20352271c111258601fc4ad84e28b83017c01d801c80bf00ec11c85c1126a1c3c2ea812b258600ac014802300fe01f403b80b300be46322ead4b52eb63b6a02fcaa10412017a2e0c03b11f60e94ad181bd012353c41a2405fa86a4f4a01dc09f012208e438786ed0b8200ec02f809f1cda53c4a8081bf116a) (q (ReplayFast.packedGroup 6 0x17c4d292ef02da0ca42c08d4109f6042438392e9020e551493e938504a631d2084c03d00be0f5c1e58329134a1d7c057410785624ba404a82ec80bf0f2c1eb8392807b02bc01d803d0b1e017c922943b1a12041c078940317b60f4438687070e12044c9e1809524d20422089c0f117b600eca018c63248a34242c7943b26961b7417081130ae213dc2ed82950246086c2da82088247048c1d38800822700eca0182e1250237f4aee829502130e9c45d90ea820f02bc01e803b00be4914684858f0dba041c1e8870d0e0e1c2408480950226554467387fc822700ec9228d0911ed042601d934b18ca042401d82a90eba4efc9228d092782501413b41098ffa5542083c0af007a00ec02f92451a12163c9a586dd211e4a0421083d10e1a1c1c3848107012a1c9ca78860b2aa205ac0bf810909fe33ec03380eb1b4e18649838d0b044e0a940894107807638fc15481090eba1c9c9df964f12ae50146a4405f815e00f42c786dd0076041c2b881ed280655bc1ed870d0e120ea413c805f054216cc2d885f10852144c2d885f114d600541f58d4b006e16f4153800d094a14d4978849723da52f20f6c0af020e15bc2b8803d0b1e1b7438687070e120f6c1bd83a9047213340f684c304ca38143ae858d055a13f430a83f283db5404a78837b075208e436e803b01b226ac1489269258604ac45d807d00520f1c4e981ed123234640c48d3a8523540470f83a90b1a13ec27e83790522313c49b8bc88523592ca78803b05224ba435391c1150e0534a0985b91e4a22bc93a44cd815e00f42c7870d07b60dec4bb8239807637fc256823924d24b0c26088bb06a21aec248c1cb067718cc43940d981b25db406b4107815e00f42c786dd00764a0438687070e120f6c1d4833b2806133402f81070e36244c03c834529e212440a2c9ab0442051219dc01d0212119c6df948d0a0a0cec2614505803a53c4a46803b01b25014280c9ab0289133636e8dbf00be0dda11cc55505be49a4ace4109a5021b74aee857b0d2259d201ec0af007608e49a584cd0e1e456c01e80f1278602cc3238025012651a201ec239015e0424266870f007649148ad95bb269600f4106903911ee3b0c60d8a28807b00ec9a5803c89ef00ec922934b0bf513be9988c9a899b0f4411c4497aa7a345c0c38c10847302bc01d859f02121c3c736823922b6141211cc4cd0dea0e9408f96c883db42fc45d823912310426057870f02120f44889955082131c3c277849729e202bc01d83db074a1bd437986ef1b0a07b409592c30046042403b857b255a18ac31082dd09ed07b66c2803b211e53c436e84c72bba18842338dbf0b3e233c0f6850109ee342c9a392ac89ef03644d589cb05ca274a277c0af0e1e160c9348812892f02bc245870e89230094014976b0165122e234860d074a456c095953f258511a676d926908f9118e2c58de90b110f861f089f2888702f4006443f81ee05fa21dc6011fe904b60968d8f032e062c6bd43e59c2e060447088bb18d231440c48bca87c305ec500436781e25c32057c03b015e1662158c0292db103ce01d80f30b6217c449c40f3853e03cc942964312264e7a153cc0318b6061c62042938be20a5ca2f8351291e19ac439415b999a16246254107854e4a1402f89132c8502be01d80af07a24d2c92283d907ae056c28f851d0a42326c0b980f101f203ac42c870d0e124c1c36d810725e6089c13bc29511ed041e092810725e6089c149829519cd056e05783d707b20f4442c870d0e12056c13b803b02ca4914684934b29e200ec0a1802904120d9a13bc15b007649146848277277e03acaff938104e205ac16c83670eba53a213bc15b007649146848277056216c401d92451a121b3436d871b012a23dc01d92451a1255443fe90ec856300ec922934b056217ec9bb940506cf0aa404a88f6856305ac09280290bf608849bb42778d9a00ec9a592451a124bcc113829504ee23dc3bd812525f214f213bc03b248a34240b588f682b700ec9228d092696318c078940317b609dc2c580b3004e4c042fd8d4b02b509de01d80f1270201a45ed827728060ac4078934b06ce215c1104367a48a4d2c2fd966885c3215c1e342778d9a1b6c13b42b18e360b7413895fa84ef00ec9a592450bf2500c6318d0925e63fbc113815b098a14f420691cb08464abc281802d052a0a941588ccd004e09dca3942b1815a24ec24886a91d4a048cac38aff28be47fc57a429580763bbc1d387dc82b7162446a851902b50a163e58122815f00ec05782518e1a16720f6c51f1ce104f693e8c7481874bbc0118250815f00ec057858901860ca400e865706f60f2ca78964911262f8419f89e713c6275c4f889eb0d6a2992061c0af0b1200ec06183cb079e0ea414a870f0db61c24a01813d03da12b41a241ed9896122c1a2413da9e204ac9618be1005201f46ff83c70289030e0578589126a53c44d292c3279a37fc4a083da815f131405780c307960ca41c9858b29e24bbca808d41020e1c3c3668bfb0aea14f2061c0af098a00ec09e83cf06520e4c2c594f12a0213ec27e870f0db61b34384853d0aea4ba45fd91c100fa01dc6ff80c303da0bc41428a1d24910a16a7982e083db13ec06184fd238216fa09ec0af098a04f4194801d075253c438786db0d9a1c241338ba9088607b429e4267895a) (ReplayFast.packedGroup 6 0x32dc0918be113dd05163149379007a022c35380911b0a26ac0a282d7024627420a2c629007a022c35380910c56188c30d804f03d20514269827118de16620a2c1e90c5200f404586a723822454baa808100fa57c4b0f8413084103de0c48da8800b0f3c01e8397013202ac6a786f904ae0dec18583910796080411d8145012e32dc07b83fb008e0aec19e8443098212943e287a90f5e1dd43e48797042a4f7c1e283c105d200140f0864f251618dc6fd94b70f75051601e83a301561c1c1c8862906f6022c0a2947b17b2050c03f8204828b00f404c83a3015600741e582010e0e0e44314837b011626ac0a2826d04e20b5c02784430982089c61885070d4e29a41ef83fd040b4c1c14941459a9e274409581e9024504e6278855481ef036c06940d982724672055c03d07461c3a04cc3a1007902462b791ea807b03dc055809101b2051401e8edb296a11f201ec03d01b202ac0488145013244fc7ab8114828b00f49e580ab81220e6c01e40918122036401e916d149602ac954409981e2292a048c70f0122036401e86df0732026476d847d09d213f4384870706de51ca04cc03d0e1e09cc06c809107323d5c36f803b28060f441e583cf0e121c1c2de8723047211ac247847f086201e4102822104a6369c2ed80991002110c41b814484a7024401d80d9007a1b7ca01870f073209cc1e883cb079e1c24391823908fe10c403c820519a6088403b848f1eae16f44d5844302921294607850d0b1e14c42b68da70b1238c404c911909ae4eca11ccf570b1602e405b858f00f601e403b8027040a08840a48421135657c42fa8fef1e422744151421ba0363ebc0c38ee0828b12942968aab030e17647d58e13272a3db2048c09101b200f40a28a4b015701ec0338077015603c49f98508828b024406c803d22da4aa2048c0d9007a1b7c1cc870f07a20f2c3848707079e0ddc10d80910dbe00eca01872307320ddc139823900f2051211cc6df07320ddc98f8b612c9a0d1423e8d3f23f5086e1e7803d01b21b7c01d94030e1e1c24391839906ee0f2c1e88273017202dc03c8077004608840a1850083e71a6469f412d8b3a047c2cf40d981b203de351803d0c4e48f206cc0d9007a1b7c01d916d04e604b4922934b040a07cc930837324ca4d2411080f70d261a6418386230c164cd42fd82850bb620020f9c3d1025b00f48b686df025a49841c983730d261a6418392e903db4bbc4c5412d807a1b7c01d839b0e1e1c1c1e783cb0e1204b40f693b50e461a4c9748077255a5ac40f996490f8e592a0f9c1ed007a0e6c38783cf0e121c8c01d86df025a1c1c9da869325d201dc95696b129e209bc16c814d00fe59d48b694e905e60ad406c81111bc21be41af88af043613ec3e38379047607cc11c83c3067e1f3439c90c48473387c5438239144a153c97842399b9e06247d041f3807627244eb89f1173a07cc4f6421b914a39da0f6c0d9007a45b41cd812d0e1e0f2c38386df079e09cc0f68dab007a0e6c38783cb025a53c413986df0e0e03648b6837b00760f3c6f0811103da592410d807d044227344e886330876089c27484fd0d4e0bcc65389c705ca273a0f6d4f1007607b410d807d044227bc091c123067e0cf46b08ef503123c1a091c123068236947ea81891ee9089e45d858f0b11086e96184fd25d107b66c2865711260cfc4e8412d807a0e6c387870907960f3c139916d01b200ec00e82010722353c221812d025704ac1fd833d233504ae11482212be201e48cb8976821335c47bf40d9821200f406c816b024a0c1c1e8837281b30424a78803d0076036493089ab02532ca440240d9821253c401e86df007604a44d5870701b24ed434992e900ee4ab4b58812b0f8e088a095d4f117c1036608494f1135600ec06c412986a600f2084c03b02564d2c01e81ed28e249841109349248a1b7c8b6837324ca081434c83070c36188c99a969f01ee23fc08481290bf6176c14289d50712513207bc0f705e107b61e8812b807a0e4c00e839907361c3c1e783cb0e120e441008443025604b613793b525561a4c352812d0326141c77b858c83270074246864a825b30f415c858a8257353c01d812b22ae0fec19e82bb14fd04ae6a7812b29d20fec4568308825704ac0d481a31a6e064c6f1412b9bca34e40d782bf1ada3d5413f8311142904a61528a6311de285a091cf0b1aca062477d411393de1b0c50941099a9223fa079d561176a31840cc8bfe818741641888ee8815f1c1c387405f82f627ca01ec03b015e00f4061805f087e03cc23481092226456c96190770ad50426057803d0186017c079803b087e11a4084812d29e21c3c2c7811324d24b0c09588bb00ee008c06989aa822702542568a3c81e700f401d80c3087e017ca7880af05d6044c24593f70e1e26ac2c7870901e5044e01e82ef05d602bc061805f007610fc08494f1025a044c961812b004603444d588bb112a37fc2b5870e822700ec21f83290ae248c4a7886dd24d2444c27d84fd0e1e1c1c38480d7095a4ba414689ab282628f4463891d14190426a8093cd02120ca4177894e821305bca808329250237f409440c3807a0f6402f8393126a55bc08a405f879e00f6057803b007a017c1b38109134a49a40614109807a041c02f83cb126a512c08a410780fe02041ae405f807a02bc36e83d70796))))) (q (q (q (ReplayFast.packedGroup 6 0x31c46818ca902ae029470a41e58c4e1a8c30a8339055600f4a8d8cc719ee323c9ea827d1289064e0c184430e1d060e0c986a30b6a089c0c1800307ae099a0c1c2272afa064c666801507d6189435186150b1a16249a7856107ae2f6c19a893b007a02140f2951b1832340c66d818318a9089e0c986a30b6a089c001825304cf0cd401e820b0545094e11380032afa064c66680150d4607ac19c803d03ca546c69689611831089e0c9957d199a04ac2c4870f2a36164c6968c7118aa340c0d18226832755f437a8ccd05da064c17686270d460f2c91e82672872094a133c6270d46185413342ed800a1d22170c1eb06690ac60da9378855b0f5435182a786720a8e9c3896a85430a4c6794295802e005401b8caf054a332c11d8d108527005469a8bd123123232148c6270c2a0ab4b668a58851b0a3411f823319250a3666d823119510a162d8896712d225b4a89920484ef544c692426d84fa0a045db4267866e2022129c6950d421a6c2da868f2d1e4fa211cc1e1084a2b5a10dcc572ef25cc452c4215802a2f0463d931319ed08160528c5b01ca2ed20fec531029107ae2da93f483cb33ac67b89a31811056e0ad8a4f18d10786024804317d9077e223944a83271d540018f5682b705840af8c5c828b011c0228c20825739bcaba8c3b031e2ffa057d27d05da2ed40c88c3a81570c9c1ed4021804201a4093409b8b862402002c3d100090266036806b0bed0066225853c800b0f3c05580050b6217c401e83a1074600541f586250c4e16cc1e5870f013206ec2ca859308520d44095807904563384a1c815b03be0cb400c958f0a6a026c26b80b908d602bc633412ba9da4b5204cc03d07461c3c1e580ab000a02642c7852126f2056a057c1d107f23492055c3cf007a00141d183a1015e04ac38785950b260f2c0a2801507d6189430a830b037a056cad1832d0932303405541458b6217c400a83eb072a005c34a86a30b6a33842aa8207044a4b54278955f18d632945fe8cff186a29b466b8c8b06821f3a095c0af000a16c42f88c67291e3492057c005002e16c42f8803d07420e8c00a803707d616d418584ad2872102423582072a6e29ac09582252abe0f2c387859306a206f4ad180ab18ea16240e884d7015e2484668412b800a16d401e83a1287237fc25685b10c3a189c11282d907964a0c96a8145030204aca524145ab96166494092691eae0f92095c44709e21392057c1232b190266b1283a10d4616d419b95a5040d014eac7855f030100161e88005007a0e8c0954005807a014c19083a3000a00f404580ae800b0f3c01e8053065a0c941d1809906160014387859529da02ae0de95a3015500161e7803d00a60cb41928005074602649bc870f0e120514ad1837713560b744e990a722020afc7304145807a4de418580aa82571b6c38740ab9b0a592432b8be11126054c3ec8f651afa3dbc13f801280a702ac36d8053013200f41d1812b0b2600140c981e10289064e2c5819282570f3c0a2805301561b6c002812b03c31c24a39412b807a051402980991eae02acad180050746162c05b858f004e0094011814b13560f2c38482dd02563c844f7414581561b6c02980990e1205120c9d5d30689014e1e583cf007a0e8c00e80530156164c2c4858b0b2a1b6c00280990e121c1c1c881e1037a064c16c80cf258e00f419b830303d622d44bb41e1807a022c0f241938402353c37c819d061606f45c4819307f6048c15d87c50f5a0f120c9c6db011650140f0836d066e1d8c35283010872141c6708220825708840f0822901024a5a029c03d07460074095858900a613142cc4053807a0e8c00e83cb025616242c58099000a1c3c1e787090e0e014c02586db01161a9c1808303186618b424684430a0d04ae01e80990746001400e870f0e121b6c045856f0ae218b477b858d0886064c28340538722080436d808b05ba08142c5858900a604ac0268bf328f62f64353830117e104ae1008d4f135604ac4e8830103fa048a102c6db1a9e022c2b7858f0d4e394418089ab02550786a02862f2609025e0458e6a800b026404b931f00ee18a4ad18005007a0e8c045870f037a16543a3412d8a6653b204bc12d0c5200f41d1808b012e0c84057c091015e1a9a04bc3cb007a0e8c09680050156164c2c4858b0b2a0264b85862b0c52186c045870703c20c0418181e5037a025c5348bf107fe22d424c41e5a8fa37fc4bb41e18e0e164c2c585950b1218ac314861b007a022c19b86a7272e139c0de84991bfe51f2096c005015618ac314861b007a00741908707025a563c275849d04cd04b6315861b037a22dc13340058c4618a430d803d07460264045800506ee4c7cb4b807703c20c8409680910d4e1c1c055412d8c5618a430d8495025a1c1c27595c283c30264002931f00ee019c314861b0c4656bc01e83a3011607840558205117207941818142840b00f41d180050132188c314861b2d2e078424780ab040a4c7c03383772b4656bc4d582150796079638381e4842b00f41d1808b0d4a5324113821a83cb18a404583370d4e07942b78c310b11081604c931f00ee019c03d86230c3618a4ad7862b007a022c2ae95c1259a36748dc41e1813200143118629028b0ddc1a24005879e00f41cb8005015618a49bc8321064a0e8c04c808b0e0e1a9c0489649028a) (ReplayFast.packedGroup 6 0xec459b410f876a0ef454540f381e61cbc7b381af1c4503ce397900e818348a44c640bf853e58fa057c65f1115004e0a8801281375c545bf409981f612c2003c07f000d014e33282da8027069c009404181be49da00bc1551d3d005638481c0800f020493d4003800e000cabe8d3300820f6400b80031982014c9de80152a35005e02080030181005600a84350082000c01b86950c3a16c4387945f07ae0f4466b8cff0e1633bca918e29071a005c61a95370ce9014e02080030d2a18742aa84ef01825a8c38740078006349c34d8d4d0082005401b957d1a66001caa8958f0616005c61a80451bf60f5c66b4041800631ac04d869b0006014c0108d4d2296143404c805114d6013400b804f0082000c00a8037186a329468a8d3302a208cc1ee85c3014b20e438c4053813601a40368003277a157c029409b8136000c00a803707d631ac05280af277a05bcabe8d33086a02fc6178c05088e061407a850d0106314c11580f3186a01140a892df026903ce00185211a6102fe04d80bf088e18f4a838003017e026c057957d1a6603cc08780792b39043e00193bd0c2a16d42d98209040e04841968c7e81e7000c00a83eb2c360a4205fc0031a3d02be0018c6b014a026c00a83eb0aaa4cc49ad850d021e02fc0418447185e02ba05fc01500065ba46998435006e16c42da814d02de05d40b48c1519ae30d407f823f017e0d045f540af800602bc0798d30815f0054057899281e7000c0798c6a821f000c04d935b2dd2553c699409b802a000c34d8d4d01360d4468f8c6b1a4e34c4aa7854509b23054079869b00063534ac78181135903ce0018005185502be1f889b8813755f40018d3280a72f1404c8051009e013400185b11a66329468a8ab10135001e2d885f10d36000c6a680151a4e34ccac98c148007001c001809900d2019c028804f003e01ac34a861d0d4616d402981dd07ae0f641e8803b0666081c9c2957b2f2e24a2003c003015e014402686950d422e648a58006815f014c001801f01e655ec00280ae81e7000c04c8051009e012c02685b100a60014a3088e1037a5e5445540539146000a003cc371211000e09e957d000e043c09580032cb603cc7ab82a0800f001c08785b50256000c09b816b03ca071407983d70e3a051410392c7010256ec2c2958f00a60cbc61b85ba828b04f409b812b021e000c003957d03c20a8209bc12b0dea000c0798f57040a0794abe8007021e16d40c99567040e082c963815b010201e4115830b096e1614ac78145026d0796003810f0d2a1a8409c886f087a32cc2a041c5821e1894350857c826f005401b8d3519b2473469540f3821e348a003c00707b2001c07981370255064e5dd8293042904de00186a30b6a0f5c19a820b270e55f48f68cc719ee323c60c8c5504fa063c4a6412b821e04da079c3d1000f04ac0c980f3000e1a8c0e28c29054d07161ea80068257001c2da93d703261a8c19c812b0495064e1e780078c4e1854abe813d038a0abc0798205044e064c5dd821504da29640f5826d002a323c60c8bd327aa08d4003815723be0fbc39d41c5827a043c34a861d038a089c00183c8838b04f4abe810f0c4e185415581932b460294095951b19ee306462a81c527aa57ca09ec10f0dea04de34a861d0791043e08783d9027a55f408786a304ce093c09b80032cb63d5c1ea83332a3633dc6478a61192e2f4a09bc24f021e099c0f2813d2afa094c12a965b026e102411c825518920c2c0ad8a6b002a00dca8d82eb18e2336c68196d7014a0a3414e4267849e203a12ac2e30d460ccca8d8a610509094e1ea810e849f00f409e810f0d4616d405793d71305060e07d818283cb043c09e81e507aa30a20f2c1e50559092e1ea82a283cb1a8c2da803d01e64f5c19c4183888e093a09ec3cf021f060c087813d0392079409b80f917b61c340c0882d1d5e0d4410dc65124ae1bea0f2c183000655f437a813d0b6a0f5c0f2803d041609dca8d8a6083cb043c0c180032afa1bd409e81e11c2e0f5c30e86270d4616c42da96d106660b641038081269606e40f28c5902421f0cbc69797173d07860b580f1278652d49434183821e1874313813d02d6060cabe81e125a20f5c0dc82dd03ca1c3ca8d8593007a55bc703858883c355f40c1810f027a05ac38783d7043603c40f093810271086e30a861d0c4e1a8c2da82af1c2e162c2c9934b2a62081c16c833303ca00f4a8d41e1827a1874abe83d70e1e043c00a83eb072a060c0b586270b6216d42d980f118c62f6c9c081b908520b740f08229089a567c12a81e52a36517c01e830b040607ac1c7829519d507ae2d889d483cb16c42da82290f66336a0c1c3d1027b060c1ed957d0306043c31386152ace0aac0c981e51eae2eec10a826d129a189c30a82ab002a0fac09e41e5a8c21d220c9c6270c2a0aac00a83eb0435060e0878005002a0fac2d885f12a36331c6388bd50796340c66d815d03060e542048a6a8307029400a8037030630e462a81a324e6010c44681bb17f1060e0229332821f043c0c180030b6217c411381e483071bd4087c193030607aca9186a10d4616c42da85f103ca089c9c280f117b6326c08784630b261c3a113c6a30b6a0b8410541eb83260f6c0c181932afa548c3998a6b002a00dc2d881e503d655141258279267e04aca8d8c19198e)) (q (ReplayFast.packedGroup 6 0x1622025c70d284e2d9c025804d0c662a5457b84e51629013601d8397264a2cac1ca8a45071e41ca025c03b16ca2d9c9b58633162a522c43c88312e9e2d8a010c2fd09a5007e1d98909076601a4036855d003e142c028804d09d23d2a00fc01f114609b4275401f91460014010806b00ce015c17888a3003e46341f984eb0a12013c025804d037a0f5c1138c0107dd015e275804f00960b5c1ec970a804313dc45184eb00760e84026806707ae0f641f9830b0a16007c280870f22b64254059802100ad14061f983b30b2d0fce45184eb00761424027804b009a164c27b83d107b20f5c386825b05ae089c49783b311460e1c28288e311be0fcc46e44f7ae1613ae28488b087671424458970b00d2228c03381dd007614641d1851304b616442ca804b03921424027801f009a0f641eb82d70a0213aca5a80b307de13dc53d83b30a2e2332275c0691146019c0ee803b0a320e8c03684ea8a3301a403381dd1bde144e034806729b20772209c17b0825142e033806d096914260348067033a0774025804d135502f605e859a89d700842af84eb06691416355891e83633c0c70c81b11c7914060348067009a07740ce804b07b2089a27fc0bd0b3d13f68bb86fa89ef234c46183ab11b90ece48888e307662312275c051009a1a6444044e99196445a273d2cb0dd10b1616289be89cb0e1cba3948a89a709741c28d7706c90f061c783c0899b442484182bb21590a1e6e88db5057636a20a2c6532549028e31f865d0da24b6c43c887110f61fbc3fc91370e4245cc9529141265a1bec05182c10cfa5b8a058c287157a498c2698ae10162221c91d40b1828a2b4c26984cd15c21394561863704f220c456d8651050e2af405888d10ce65cdca2685e3076a2b72272c63708a612dc3f7922b2cf9134e2668287157a4984537814515a61c3456f9237159113361a8814515a625ac01d803d13c20f440e581791ecd0ed676992ec858f193cb59853e850f051456983b51586114c1638adf0e1a2b8425b828715b512de40e88870fca1592143c5a9058e2b7c3868ae10ca218d40a28ad308a61b543f78831295657acb3e867304ae0a1c51443b5896e0b1c56f925d028a2b4c0be82c715be142c1da8e3506f652d456642c78dc60b1a260c66717710b1e0a28ad3058e27840be814515a61b8431994950e1e21e4438856322f6549c5408ad113c25a9c5378ac904be26d225bc9e1058f00ec4b5414592d600ec4f08351039649544b582c715c21c7c25b86e10982209c9358144898325ac01d89e106a200f456687152df62b4225bc96b0076278405884b706a200f443d81cb25ba521c56f8581226a0f44a2a44b78e4225ac01d89e10f1e0d42163c03b226e0b1c4f044a5839605dc1bf8f6707a23e7224ec0eb02fd02f6386859d098a160424e9243017a444a24ed11307a24de4b8c9113000a49a449f8497895a088a1e3c59110fd04a61cd825b24c204a21bcd3791cd90db63829379078d065e7b38f9d032a065c7418d7f26f2500c382429da66a4f04366829c86470de42939350859b0c8c1b682cd206511960828465028d12561a0815127c9123e01d89548917057c40c447d861600ea234c2a91b2a1d72232c5270a360a82224c449048d118e0bd918f1c3a19fc343881f2bde183c30387be889b0ebc361916a887b0ebc579443b93de084c4e944398e7a1dd44a580c68687040c1a18132886306a415f804087d719948e541eb812a07aa1bcc29d24fd07d612183ea817f0de40fa80be8853111c2af442581be129a209c38723060974392836b103e5a52204c0051f750fe61da8381115223ac438888322a10fce31994c487df0fbc1f981911f023bec708800f1ee9089e0278227054a2302113c84507ae20420f2c22703c90fce6d78d651a7a003c6d243ef9b7606447c643eba80a3afa1f2c74317ad0f76329884687932a942f18aa886fb09ac64041eb83d60df21e3ce991be2068474143c5878a25648d7898c878b0ee44b883b312a509de13b89da826f04dc1da978713e50f0ea7683348783195478243b19ece3e740cb81951afe3a0cae8958f0e09017e0bc805e872b2bdc5b2821315290e4642790e887171314b5043898d8a171204bc17902f627d2001c003012d07d600181f486f3000c47943778006361a1b7c0030e050db6001906c86cf000cb21435d800651f21a9c003113d0d1600192be866f000c8e1432f8006458a184c00323910bbe00188b885db000c5fd42e1800659d216dc00319210b660019416859b000c27542af80062f1a156c0032b5d0a9e00182cc8547000cae142a1800656c214fc003275d0a76001947a852b000ca4042938006519a148c003287d0a36001862c850b000c353427793ba277c4eb8865139d09b612d803a84cf0f7420b4255870e1b92129c3b72cf5093e22889050fd21fcc253424b8d8625f211cc14b0292008c03b80d284671aac5974227870e0e3c51d4215a64a00ea105c027005a1194611420582f2598459241eb871625241c0894483cb2cd41c18a5c838b489c4cd41a78cce0bac05d939a8327000c36f8bc725d1061600180ed134106064c483af12f9056e069870482ab28ec58a8d1b162102de05c963f00f202da0a2c78323e504f611e92f0819703cca018c24816f574405b80b905ae0094065413793e60ebc4f7412b955e) (q (ReplayFast.packedGroup 6 0x338c1ef941519e1011e0ce822b01ce01842d785a9086e000464a82450482332463c815d10821f8c3b7876903f211f40ea4001833a039c030800104862f92000c0470b5e16ac15e82170eea1de438c87410002031a008c22b00fa01e41268c5f0882026465685af0b5a050c0a49379188a008c07e810b180e03440198cc90a32307c67a8c95086e011c069801117ca0afe0468710849b110404c8cad00c216bc2d68165190e03e41158c45057e4f0499a9379004603f40858c07006603446648519183e33d464a8437008e034c5f280e1011a4642068cc07004616ac2d482db19ea09342248c79192a0c443b682b5057a03445f242db804614342208bab0b5a16ac21b815d107e1f7c20b8ce319da0b6c240840a857f31141158165013232b42d785ab036a33745f280e1057e0f4c3a087790fc6085c64a8245088a33240ae8cf481333394676848101310bee0c38c4485f34c3467141a1834224fa121c1bb19e108fe2d785a9062207e20aec5ab0b5208fc21b85ee82b316b42d484d907ed055e0738ce5195a090c289406182b2317c0a88c2702ae301c082815d1992057c6748061029a2eac2d685ab0b5253b423294190a1a135c27a8ce32c1e337a0acc3d7199205840ac815319d2301c6138e2919e106162569283090e0612165d37918c626aa09dd34b248a059409d9334831f063c0c581951cf50ade1eb83348433131429d85410aa2108a107c219041e1c3a134c80d0a05083e450889d043227041658269133611443298635056e255417c89ad041e1fd43fc87f30fd649ac41488510cda19cc1a885a10b4a1ba42388be70a92151c140813c841f199c22886530946129c2068411137e1b2c2f285df0f4a20744148879041e25f496086c9135e164c1a8893f25b604c42d2867b03520d3217cc9c108d616542c78351127e162c4d791610fea209c25c85a4856f0adc4d685950b1e24fc4d7880b22c21fd215bc6d108a2194c31a82f9137e212420884a30fee1fcc903885106960adc33942f98da2114432986350d96198c2f2881d10f24b044d784c70b2624fc96d880b290a1aa433b87f50162464c89e825f242d0bce2f288788597509c13482cb05f20e2c366846b095a4dfc4aa82f3137d0be6165821906a227042a19195140e26ba179c97d17ee084c83f42cba84e266c4d689bf2a324b8a134c2191382266c4d385ff1371093eb53895484331c34047c2691336194c31a89c306a208644d389b92e4615b41f887e90fde1fc412791371052216c04792530b421694b29854d086108664e189b9043225342d482f3226a1864aee84510ca60b2a179c4510ca61604165c9af003e12dcb79898884331b4c22886530c8e18344d784b7043252ac4dc426987460e941cd870d06f6266c4c4894d0162270c0c083748433114432987f9106215bc8bc895483db1edc4ba4193aca6064c42841c78daa0b2a0c9c6d508ae0f72094c1c7038203ac06a401f80e204a400f8b6f06a2269c13689fd0396145c5ab401f8b6601c40c9865102521b4c1cd80b116e6007c37d8887110a220c41991d910621ffc91081ed097a181426f856516b60bcc17d82f908b6117497692591606235c53f8b0904d21c5c518877d1b9a213489785ed043107b69048193140216cc0388651003e1bec44380b102520e6c54e83bd03da294413489af278e00f408b8ed683db47649b18b5c803f064c2d9807102521b0c58080710d7e1b0c1cd81ed16160c14322801e83db01c43618b031c3a207c8a48af6832707b412d80710ca200ec6d0819301610c1625e865101622dcc5ad8af30a2a2c220f6c26d135d064e25e807116b625f209cc8d921ed04a60948071077e0e6ca5a83510ca204e45c78b4d0df62b1c4dc4139a2da2a8c038865102520efc1cd94b50b5204e437d88870fde20c434487c113aa3414b9c827b2cf904e65c885e30b6104a61cd81290db21adc26286cf050a0c1c182813926de107a09cc3050d9e498497a94de82530e6c89f83b90e1a16cc1cd94710b360e7c1cd94b525521adc386832f06e64984932812926c21a64183862329be4c342cb81391a1e064ca7081ec8b2f24fc4a18e3c87730e6ca5a870d0b6601c401d9261095a165c4be83b9220516ce1cd93728b631afc8fa4139827221841c940ad815a0e522cec1170076017c7ce8e8306fe563caa8832b13e50db660b8bf502220db22bed7632ca515ee4b78350831f3d7c0c78e908aeb00d46fd446d8b520fc423686108adf20c43f7863508e219cc04e82e3273915b6369863a88df0fc441987ef271a4594237455da2ea5c9a1b2c2fd06c90ed60358290803f007c1da4553803e2f8a2a7c01f19310df600f837c8417007c105453f803e2c8229ac01f1519060e00f818282e3007c0b84533803e341a1b7c01f06dd14b600f8aba8a53007c44d451f803e29a228ec01f1fad146e00f8bf086a7007c1a94519803e33e215cc01f0571144e00f883a8a17007c8da4509803e32aa282c01f1941140600f8b3a89ef007c64f44eb803e24b2274c01f1939134e00f8c8487e7007cacf43ef803e320a1d9c01f0fd90e5600f8c7e865f007c63b4227803e31ca041c01f18dd01b600f8c4280d7007c6194069803e30c2033c01f184500be00f802e80af007c0414051803e13ec090897a809f1ca4a2e404d81161b6c366832f053e) (ReplayFast.packedGroup 6 0x29dc2408cec802316b42d78001184e00ac60380ff005a01140198bbf010e1c4c3a9873f0e2200446718ce500c2011c02d885f188e2f5c286840f056a1ed41158211192a0884a02802518f201a411b8cad0306332202dcce5033a03446678c5e808f16b42d78001184e00ac60380ff005a01140198bbf010e1c4c3f080dd0022338c67285ab00ca1064068850d2c16317a008c00f19be00446724033801e337c03c800f19be3394201802719ca003c6588cde8057003c66f802b09ea016a015cce5001e337c0008c2719d2018c0238ced268a54ac671802b085e0174a3587e718be1d6c09a8c44805b003c66f8033180e00b40078cdf19ca00cc6038031177e01f467484850b56248c0008c270b4e391c6718d890a1e240a03ec0f5088205bc27a8be900ad01e62768cec80cb16bc2d680c880c7003c66f8001184e143428782f880bb16b42d5850f082d011e0078cdf005b13ec676400f99ca00b40078ce90b5a16a421983f508d612b2007c02d0b5a16a4672844700ba317c00783f508d656ea007cce5088e017462f817301f2015c115800f180e10d4216804719ea338c3bb817117361dbc664823f18f10176068800f180e339417d84470002309c02e8cc902ea4a9a02ecced0b5a16a40168063177e017423583f5085a338c672800f180e000461380ff27921d9c1f688b517c901760718ce50002309c0078c0701fe00dc02e842d19c601545f283ed0a45018e0ef8ce480bb0bec0008c27008a0184202863d1959003e0078cf50b5216b4016843507ee135c02dc16f08523392007c16f001e33942d485ad005a02641fb400f889605bc2d785a900c610b46728ce3076632b40078c5f008e03e43bb805717361dbc63c81f903ee0c2c13c827f079a2efa007c001184e02940078be501de32d2007c16f076632b42258001184e016c28582471992003c64a405b8b5e16ac07a8bbf24e2325415e83e5042d00b601b8001184e1f6c3ea87d70efa1cf43b3802d18be016c215806300ba10cc21a842d19d2339467a8ce300ca32b403e8c0700f203bc07a8be5177e06945eb82b5057a360464a407d8002309c02285af0b5a03fc03e8711033a069404295fd17c901e60008c270b5e16ac0b7850b048e33245a48c9480cb016c21a8cf529f6339202dc02d18be1f543a88001184e01e467480d100b6301c0b7806501ce055c6568ce5192a31140c184951991019602d8c07006e1f4403c8ce90002309c022806100ca02d4656823b045e08f411a8cc9192a33d463c8c1d064e4fca05ac001184e011403087d1006e0194115807919d2016c603816f0a26339202dc02d18be01e467487d70ece036c0168c5f0fa21d3c3ed87730002309c02d80e701c632b45df8ce505f6060c08c8cc9061633b411f8489016a31e206dc0d100f901a65d5823b045e08f411a8cc9192a33d463c960903c623c42ad8d0d063601a414240d18002309c052c19f188901e63ea80370fa200b462f8c450ea20004613804500c216bc2d68135033e040c286850f0e22338c042808d01122f945df80e901aa33741a18c95059e46646568cf501ce08f4032402d8fb61df401b8047005a135c0528ce909b2301caa880791889029667281730fb61df4023802d0133135c21440478002309c2d58433086a10b46748ce519ea338c0b980f9089205c45cd8c95199208b463c402d8fa21d3c3ea80370002309c02285af0b5a00b460380ff0b9a053c388830b00763114603818d011a2efca018be4805b1f5401b8001184e01142d785ad005a03f43888c45011a02245f28bbf2806011c678407986161f543a887db0ee60004613804500c216bc2d685a902061c44046808917ca2efcad1940304f206740fd813319ba31e419f8327199100b601b816b0fa21f540928cf1005a011e0008c27008a16bc2d681b9188a2f9408182be805b0004613804500c205fc21f80db195a019411d823519920c9c63c400199e200b40b2800119be16ac0db81fd26f24f0445f8ce3180e1434674842f04ce50cc0ac402d8002337c01b85af0b5a317c016819d008e301c67881bb17ca311402180df011a04040c387110ec9011e016819d18be000466f8bab0b5a16ac2d4810529da14346788521037604b4295853119d22f9466e8c4519c610cc06f808d04ce1f843e987d70e820fdca3f87712b52135c15a8cad192a1dfc15081f4805b317c0239379180e000466f843309b205643e8874f005900060008ce4808f33a445f8cf0800300046748169051e33b2016d45918890046a118cec8003110404c8cad00c2093462f8011005a00049bc8c0705f6011c0b38cc901a208ec0738049085e01e439681d70a1a1d2c2a2814b01fa046a03cc5ad0b5610bc052404798be4de460382fb00ae03bc62281a117c900b60198031180e2efc0b180f500ad00060008cf5086e0264656823d049a317c0ea80d08003093462f8099195a2eac0ae8001192a011c671802d03aa08ec11a8cc918f2059c0f18bbd1a1a0c241ae402d975616ac0198035124601e46038c790ba200b4166952c83ab01240ce80e700c216b42d5872d0e321dac3ef84170a1a53b4603807d85f63b7a03cc03127062efa023c3df0b96120c0234001845e0002023d6030ba607a4b00828c80230264656824d18be01e403e822b0022011c67a8449192a00040aec42f01a3)))) (q (q (ReplayFast.packedGroup 6 0x14e4a38950808702046fa80030e1e1b643c494f50cca014c367841d020a001c0418536806b0f5c01a803b07a20764021800280c3038421c83830f221052021c1b507b2010c01a81b700c23e9c01d825b0a9e0b5c06480ff951605ec54e4061836e44241e8803500761a6419a958f0d9a06dc9959102808700d401d83d100c2010c98b94968087018401a803b07a206dc021958f066a0cc43528072808701841e88035007606d40db84c500e60ccc18080430a4a03fc659833081ff00ec09a80ff1656537ca13861328621c3a07fd37f051603fc05b404383b2076c0db806107a200d401d84c500e60ccc0a0824707b206d41858e5921424304826910b220e010c07085748283131404085512e3a46ca039c241280a461c29980072e3900d601a83d700c30f440db81d92182437c03080b10007000c1e1406186160c3ca788ed6806b05041eb83d1036a06dc1ec81db1cb2428486090df00860384030828b280a41341549445006a0c3442b81bf016208a488594971bf6537c292910680c3076c0ec83d9036e06d41e88141029a437c1eb90a1029e374c05c807300c2563c04680df22110186598833500c2485a039c0b129e253a4039414fa1be0a044a6414d84b645b45338927149611d20a0c1b5036e0f6416b80c912a904d67d28dd103224372051c559014503e607c817e8267398c71b82bb1c8904be13a802e825b091412083328183382c060412b828213aa091d3792685046e2298803096d04662c084ff2b99043e2568ee4821b0aa42948208820b09c41a282d905b9040e68c8f808203410c81d8313216d03feba8870e81bb26241c289c0811b49a44d740418afe26bc06f825b01ba02c43578351129a454c43c887110f61fe42b187211336115c91b977b259e194c2b484a70b4a02340af804081bf16144e080df138626244a68641070a03fc4d68371133503fe07f893f2d4e255491b899a81ff09741c2817d23062a041b5881f0cf621ec5ee40f7a30603d643885631501037e4a6857f135e037432081c481bb16144e040db875e0bf436185fc81a3083c4ca40c9a0f2428415e8e58816b0bf412f865b0426171c46d86c7107a06ac33840ab8dae0c62053c18f0cdd02262888088814b0e94b8440998db60a7203dc45f2931000e34f8002800f01ec0034097855221a2044d56307d1021e5788383146502162628551083a3622005c08b23fa1544200800a80fb1a4c4ec407986e60c1c99a407393ca45f2034c10f0255019604586dd052a14d202fc3e100be05dc5914063961a0e1c576406192ba270202ec20f1325016e0508d74808f3cdc7ce81ad21bd005e0a1814909a2042c176400f801e500c00795a3002e0e8401d4017801e005c0239109001e005c023805b1f75011e0dc804680b7003c00b803b00b60c2c02381b91e9e0f641eb8060808f00ecad195d10c92011a02dd5a32ba219244dd8047926a558c022c2eb01565c92019c2932ac500c62619562802f500c0074013840a016a007c00f002610241944013802606e400b4013808e1274007804726f23c046be8f65065200c4185832d064a3dbc7c88033008a361413f80131f49011616791d48067003c023832900620c947c8832d1ede0c2c9bc8f011ef20d0411b8f6502a23ec494182b516720432018c047001e00c4011812500fe22947d84031801e57f47d840179f76003e01983d1008e003c9bc81bb175d003e01983d1001e17541e58017000a3772007c00f00660f4402383cb2c920174007803307a2011c5e7806509c60f3c5758d8503e605bc0818be12c9237b43ec875906161e6401d812500620ad416a82d305d209e472a94e90de601a4146827f25623752018c0232cde52fa00bc033079e003c01983d1008e0194022964902a6040c5f084e31bda1d5c3a9873500ba02240c48e7700c601a4018833f1b0a2bacacc801708d6015480c406381de0cb447c94e915d609e4aa580a7202a11ac258405d846e08ec03488f91b0900ce023832901d60ac4019803b02fd00ce185805d001e00cc16781f480bb0f5c194400f801e0f5c023807d001e0ac4031830b07b200ce44b805d006606444af90dc80c70f44007c07d008e0ca403983252c92003c19e84e2801f018c039804700fa0ca41968069064a592411b8321179e0c2c03c80652b1e021400785d502c20d543d487ab0eea1dbc08693d9079e361413f8286810b53b40234079825e00140e04063808e01f419483252c920cb4034823706164de45f0806500c601e203ec04729e201f40398be100ca040c042814d02da5924091823117de1d643d883572c910216023807d024a02140778e76810b008c01d80d280fb011c01d849c80f3011c6e88189093a4032039c0f71fb901a67e681891b3d01966b581891e21017602e8d6a80c7040c19f815324da37b2030d0ad0fb2434202ec1911e69016e04b8a02808f007402383d10e4e21540c88d56808f3a046be8111013a066439383d1003900ce6b58db51afa37443ec8dc0805b03c45ed402baba2568c3248479054e558a008c3030665003e293829e800333b4672800101a2317c07c800f19be1104a1540018002309c0158c0701fe0044674806300e61d4c2d685af0002309c0158c0701fe00b40228713001e337c67284412a222efc0438ced17ca1204257401199ca00445f2800f19be) (q (ReplayFast.packedGroup 6 0x12f459b817b07461ac494c882100ae1e1c4178a5e80af1c340388b3705fa1b5c40d882126ea1e1c5d38843155e483c175847f1c7d00b63868071166e0024509804301620e8c1a8802d02f62e548898b530dae2c3c17e8ba316f218d435883f110ba2e9c2808b79170e2db436484da805b1c345a98071166e0024509804301620e8c1a88b0f005a2abc0528a5f016e0e0c02d402d8c6a1b5c32a825f10861eec3dc87ff174616a4a558d05089e2e549099113170e4b945bc4009801205dc3868351033a010c05881cb04b62cdc32881370e01002638683510012067408c804301625d4c0e583a30db200b41d880570de215c402f825b1ebe01a417582a72c7e0de44d5405f808602c41d180092ea606743868119005a015c378835103963d741d8808b0db23d6402f82ef04b626ac7af940300d204dc6b689330502297a02fc02d008602c41d183da80af0b4466a402d8e1a00240ce8119008602c4ba983a307b20f5c12d8057033a4914add84ef033a3e5c7c18f8f1f423ebc0b08069056a017c6bc9403005a0e9a02fc0e50502362a004c19d008602c41d1801f00be01cc04097510106065c1ec9245269613bc1eb8f891f723e4c11d816106b21ebc7d984810912321c7d68d7f001210cc7514083833a0942040c35100e6007c0ce805f0396161c7b292452b763ec2039c70d033a007c02f804301620e8ca5a80bd00af06740cb92452b763eca021c351061600ec01e8073003e017c02b8fbb0dea3e741bf89f321fa010ca5a8b1080e70c2c01e8073073613da039c30b007a00ec1a8870d023239a403989f313fa284c1bf904b13fe4714256872a80e70c2c01e8351094a2c6c59b811720962c7c447810e80af0c2c01e803b06a200e42528a00808700ec02f80b11f3a0dfc58d859d164500e600f8b22806b083c4c84025804a1c3c1e880070076009401a915b296a266c4e189a7049612cc4d74035800e00ec02e402580061654b5381290b2a009425686cd0e1a509c00380b107ae0f4400181d9004e008c10c81250b1a3902012c00700765a9c4aa8003006a1b346ec870d0b2a509cb53800307b2076c0138025043252c42c48bad1c72282a01ac5952d4e04a2003c3d707a2000c0ec81db000e1b6c2ca96a7284e1b3401a8219004e04a201ac08b05460cd4352854103e214ea003c30b07ae143400181c9033a1c3c1a880070b225d4c2568039161e19445798635006a137201cc70f000e5d4c256859106160f5c286800307b206747948035a1963d2c01a9102800f072412d800706a200644e18b69166e15745ca4019877e086a005cb5d162a113457b40078e1e096c00583510db2022c1eb83d100060f640ec81db0392067436782a306620cd459886a5000e501400c80570abe342410180392e3619340dc804318021c02021cf21010e155a00cc6cf083a00642ee40078d9e000c33280390a661074003853c8073080c9dc400b8e1e0f441e3801f0e1e002c1e894b50db2000c1ec81db0c8e58d401c80b301260d9c15582030cd2021429940398c8e0f441ec931d05a2022c1eb91691c7e0aa413582030a6600e409084fb072a106c28e4039a3fa0ff4086400b81020f4438794b5098a0c2c1eb800303b2076c0e4819d0172025c0218331066a002c34c80572b7601cc11580391e4228c201cd0ef07062c440508d531b9e36f401c8d6680870f4438781c9296a020404b887f03b602e4088804301b2020c0e4863501c2294c51f855d148d038618583d707a2143400183d90392067405080e107062c9c916967c81c3370c6b18db9006a36b206ccb8b14ae364c5968b0503360bf41c1825d0ec1010e1a881c907b2000c1e883d70e1e0204a5a809706160674262850d0b4a010c41284f1226e14ec35e926e812f164404b80d9167a2d1428b835081b316441a885a5104a44dc8eb926f0cfe28c4bc08b00812f164404183510b4a20a441387ef2442025c58c8a4719762d7a04bd20b08a2294caf78a3e81072c4c59f8b470aba2d2a040c3d10e1e52d402e4053860207fa021cf4f221243448568035867e054c06c4003800606d41ec8043006a06dc1e883d702660b5c4aa803b04b62a2c0ce8081140e03fc0418052810304cc54589550076067404b80810e1d025e0998053075e2a7c0bd80839ef60cf47c9405394f205ec0298e18810314d443f958e80c334647b982c31c19014e7bd8f891f3a08bc0304003836a0f6402182d7006a06dc0ec813312aa00ec1e883d70005010e1e881b707b2076c021940500a6509c9a682291656215c13980b129e21c34154808280a7010ca028035036e0f640ec81db00a608a4110824501020f1401d812d06621a7c352809700060044a4b8d99288a328c92582ac812f50141988a1901c20a0a040d2652dea188c13a8ca3028d014ea02885704e60aa49444043806a06d40db83d903b2076c0ce804300ae091c60f824101025a9c029803b0662563c1ec828b01c20c2ca7a870f2862342427d8097020a06446eb41059ee238647f18f8881c307843874053843a0904145926100a6038417f812c81c302c4a7886b30f3609f4a8c905c810306d41459261006a06dc1ec81d929da051c0018023016257ec040870d010707ac3cd408180760a0c0294043836a0a2c1ec9261006a06dc0ec83d7008600ec05894f129d246843cd83631311) (ReplayFast.packedGroup 6 0x2cd2081c00713610406003897e81ff001c4ce40fd800e1622072c0071725038e0038b2481c3001c4e240df800e2e9206cc0071619035e0038aac81a7001c1d440cd800e2b52064c0070b1902f60038ac4816f001c5bb4023816e03cc195819d017a008c045809b002e1b3403b85a30e1502f6079819d280602e459480d68173001c93081eb05d611a205bc0b721bd008e079819d28060cac9bc8393017203b49248e21004603040a1807f29f2440a05cc0f3033a500c195937907260f6c97d80230216034c1b980ef0182440a05bcf9d03464012059c0070b15029ebc7880726ad029635c8350814304045714097a79e28c2049d1f310f220c43fc8633298245e4341892a811f083c4c7408784925082042c5730a11020e1be931e810309cc097923c80c30184081407382fa450c43891f30cf219ec435856680e3083c5a040678052008c033406fa58226ba02fcb8d1401007e49f801f007a017c12d89f280bf017c4e5800714220d4449f801f007a002c037949510f21fbc4f7863309ca104c4e98a012d7627fc4fd86b9241627f493489f880bf001c508893f003e00f4005806f292a21e43fc800513de18cc99289f309ca274c260828b0c9202ec4fc814513f5007e0038a11003e284c089805f2e01007e0038a11127e01c44e593d110f220c400f89ef000e284449f807113964f4443c937f0d7a1b2c3668a0f13fe16ac327807301624dac4f982fd082657ac3568a01089e28b44fe4073a6fe1b2c5078007142224fc03889cb27a221e4419912f141901c649f8007142218cc038937f05d61c6c13286cb2972500c50782a90c9e0dec1d080b110025192038c9ef13a613944f993250732496c0589427106a0e34507843b20e501be1c783870399017e3558a0c80b71b9c37486790cf6180c037836a80af05f45b7404b908a1e52021c133019100e6025899a806f23240d8402d8cce1c8a00cc299049232fa005c0070e1d0026003858b00821622003c70d000e270c00c8009000e0d444a6860d134e002c82589ac8017001c386800b0012160c08f40198012001c386827912fa006449f83bb274a221c44191d9229a023c4c997530c8a160c689839b13361bdc9b1869325da255200cc019000e002438685cf00150066003824b12fa1b4c0048561135a5bbc44280192ea6023405889a7097622444dc401f8c6e274c25089fa8033001c386800b811e264a004c00b0012007c00381808017001c48d40098e1a001c4e1801f000e00244d7800700160e944c48993296a269c4be84550d6226e2005c00b1c3a207c8a480071335002e1308883229a001c4d38d131326037cba840098ca20d4431a80091c3a046c22997831c6616dc40f87f1006e10d498184b708e215942d087011062027434180e302be5ce468282e3047a095c13d93b322d222f2004c9af000f0d4401680070016002400f805b00ae010c00c888711121c845638039106252845c785eb121e1944b9c82790b4a074c0e8813d25ce2d7202bcb4508c62c42021c009001600b41a88019158e002c0048007008602c41d1803900ae294200cd1e517661a02004c00b000e00b4004804301621c3400c89f900be272c32889ef02264794443888310624534b9c95f505ca0d8202fd09513fa044c8f288870fde2834b9189fa8033002c003802d0ca2010c05883a306a2096c00c8647212a0294038961900be2bb45458b1b246a412c4438b1f10620094a5097390bc20b8c1ad8b2f14ea08842378b330c464dda02fc0b106a2096c03886350ca21b4c02f80b104b601c432891e9110e20c4b9c82e3263a01cc04081c90e01020605383db29da1ef491981bc80e71644012921302560702038cb1115e62d0454886c305fa20549fe818b22aa2d0c2c880250382563c053405f95f629fc12f805f08da2c2202fc45115ed006602180b104b6002c003802d00322bb436191e502aa221a00cc351005a194400380430162096c00c800b0746015c02f91010b0229248258a4d2e9600942b5405f800e12b202bc0a10706370cae990d880332c445798eb91481002e386800b008602c41d1802d000e006412d8c01014a02dc02b8025095a15aa02bc057163e0ebc57e40579d5e0d4432896ef2096079c27e88830392150c8a6852d0b02292458d95f515f5006609b936b1605002e00f8007005a19441a88019001618d42298ac7096e49bc8eb87ef106219fc33e967d2e725e04682809d05c6095c8b48a30803300b44318038801710f45884007805a002402180b12ea6007c0038a0113e611344f74007808602c4ba89753003e161401683510e1a002c00c81c9000e300402b84631636455458f405796de45545bd40198032015a02dc8e708c6242a02bc04301620e8c02d97508033002c00c9563008602c4ba885852b1e06f200cc019008602c41d1856a8033010c05897510b0a002cac78dff024e008ca1281bc8017010c05897512ea6007c2c28645005a00241d183510e1a1b6402b800b0e62016cac78045233e06f4ad180cd0ad6120423b8dff196a12d48cb9439054e049c21594a9021200a407e8207044a00645438d431e3e074c0e896af121a358c0c48ef880b70e4c244811480af010c05897512ea6007c2c2802d06a20724003800b0e62145c5bd402d8e1a2e8c3868b0f008602c4016975300e22e54ba8858516f2))) (q (ReplayFast.packedGroup 6 0x20c09a864902b1020e030849301060a342108133029a4634297815c82670a2c155940502ba0504099910282bb0e4402382a513d10566230820b248a101c24c4135ae1a14140a68134825b500c92288a5025904d60238158825b1414030849d1ab1043602c819d01fa13540aa814b065504261c98060818b18acb8940ad870a304a042c82110fa2822032c0652b9a021451640a780760182052c4a3081a0e2a04dd22124d65dd4900405ba3ba016a030c061135902367dd81a322110186030808d138500be324931d015a00ba046c11703021b048f2888324d64ca44dc406192fa045c030893f026226241d682fd011a24fc28689af02fa0f9c04d8efa811b1584030893f022e0d44053820f132602344d3409b86f60e0404d80b080c3266c08b83510d72018402e977d134d01864d7811700c21aac4dc409f80124372049c1191eb9018631994c50126093c4d6404b807200868b68020807301841a88039003e072c02580a50c660da400f4061820a00e400f80d900960d440d9810e809700e4010916d003e29fc06b8a8b070e35dc99e403980420b8c01d804b01ae18cc01c9325151601840848a95291621e4418966d0bc259a41e4406194fe2a2c06b8aaf18021b0c2e4403980764c9406b80391515012e010800b042a0184082810f01b20d441d5804b039200942ae800d01ca164c88391030ff604b2025c2e300760e841ed81090096027c01882a9064e11ca04fc03b01160b8c04f832711da3134239956f032a46b204fc6db288a37640e1870706ee06f2030c00b0042085401d82e3074203141ed81090096027c1ce810d055255bc8d6818b00c104361a88387064e31340ca80a4813f0084171803b02120e841ed803105520c9c1c9404b80760e8417183db009600c4154832708e60aec04f410987420f6c36d808b269a501436595e905520ddcab181bc818b008410a83510392029401cc387007102962d2882724d64ca4597403983920cec1a8402180160d44003803914922534089802100be0dbc058803b26d205a400f4021800e253408986330042286a01cc007129a00e400f8351022618cc0b494828073001c0898633129a286c01d825b004328ec2728a30800f002c01c835f00420b9413c80a50d96001c1c183c10269001e1af897d000e0b12052c03906be008412c82e50c6e02944be800713360eac2be8364814b00e40108383078200e41af802104b20b9431b827901b204d41d58cc306c900e601083510072025c062899b162a096c052803b003d031617286372ca6214c93580c5022e262435c915300be269c1b780b0818b0b9431b965310a21e14429926b244209e4bb380c511ea03640728b7126f6007a062c105029e1ba201cc039020a0f044c440398d9a096417286370aa6029400f84e9007657a42ca8039135e0b1c4df40a5816202944cd8109007a509a052c25905ca18dcb2980c510a62144935878522a6029416441098c6e266c0878af716ca0e3c374923904a502961db80d880430084545895500be035c1a88637071e1ba443d87210212025c0528a9906de00ec248801e8213017c1a8855300761e3c00f402194fe035c1a8863700420eb400f8a9512aa522c43c88710fde158c905972715222a74bbe94b115321ae404b402186be008206dc08b0645008606b8a7f00422a2a04bc9ad02da00ec06d81092c4e00149278096821305b454d8097021a036c0b6821516e229345ac923716f5036e0868b1f070e036c54d810910e245ec94a8afc81b704340b68351163e0e1c4838903012e2d6406d8b7b22fe164c34b86cb170619640ae8853067618cc68085e70566074c0e884e7047a4ecc26b812e81b72d640868b1f070e5c9c40f887b01b505b60b6835082e30e1c19d416d93fe04240b4c87b0e421e3a0aed26b021a036e94d8b80812f04345c38097163e0e1c06d8afc812f00ec086815d110649ac04b415d970e1e2c9b58a9a8213043404bd3291701017e1a8805f021228c40b4897d01b20e3c04b887110f6158c390815d16022dc43c789ee82bb5d9c57b41098d324e8202fc70702da1a649d0810902e20dec1cb83d10c861ba443c86fd0a0a1a6491e93b502d21b2c36686bd02ba03cc13b82f50d5e017a0b8c69906e505b634c86bd0d9605a408493a116e21c1c1368009221205b4976925912aa5d5484184cd067a0c7a0b7c5550af6433a0b6c37b072e02c417a86af0dce2e344d741098e0e045c136869902d24ed40848131039605b41db80d682db1a2c7a08099201d05ae0ae923c82d31b3434c93a1149a05a40b593d110f21bf441986cb0d9a2bf45c1816d15364dac058912f170105b6b068b8082d71b344d641698d9a04320b1c3031d4d0586006800a82bb09bc9934159927e05fc41185350129055e2a2881681bb03f4a6480b2800f001c06e4155800e187a031c00700c5054e00382688027001c00940d1800e0342026c0070099053e00381e4829b001c0f54147800e2b020a2c007136d050600389568123001c048413d800e1e3209bc0071ca902560038094826b001c778412f800e15da096c0070d7504ae003851e8253001ca0f4121800e517a08fc00712c9016600380588237001cb7d4119800e598208bc007138104560038ba08227001c52e4111800e2d42087c00716cd04360038b848213001c5084105800e) (q (ReplayFast.packedGroup 6 0xf400d40138082006c09e8011003e047c00d8013006a49a402f863506f61e3c41487ef0ff245cc405809d0172050201ac011003600f40324013823e004400d8067006a004c0e4806d028e145c09e406d802249149a5801b007a509c2fc81211f7d019e0338ea90199019e1c6837f01c5004e00f817702f2004c1c68ab88083006c01e804080bf2c441c3837f01790106008801f007e004400f804100a353c41954041984a006a01fd40301e500d61a8801b0022007c248801b0022007c51192cf027900ae07b949480372624058801b0392045c1a8882b1e45006e08b801b06a2262405882f70022007c357838107f218cc9b3893110f221dc43888310f3a45ec65e802b114e083c4cf89971a02594c11e926913525dec439854b0a9a073c97880ad0346527a015c0b11312004400f893112aa5aec030401b80222624058803f006a262400f801b008200ac04f80092006068c7cd40419312007c08c809301fe040c7ca81a90ca6115c25392d329f900fe4c480b10022007c1bd80d3003600ac08c80ff020600fc3fa914d25d60eb4080403f88ae194c9a984a7034e2552015c20f0db64d9c498887910e225543fc856322f61c6c3338a81017626644c886530522113c253401b803e006c50280e11366460c07a936680370bdc1fc81190239004601d8061002202c4069898900160dec028825f140e045c3199367124a21e44ba89b512f1004600d803b06a2004401540358702045a015c035005600ec0338018805700ec08b802b0076266c01f803b138500fe05886af007626243db80a300760184a588972805700ec4c4802b016100d601d8989016201842ca8591005700ac4cf81ed01fd00ae033898905ee067401a80e107b60d3c0578101075e1b0c0158349068e5c1c7fe908d02a208bc5394035833a00d44d984570d5e0bdc1ed834f010a4d9c3cf8871062e158c2b49149007e02cc801909701ce536a01fc31503de0bdc4de863911ca25544a686492e4900d64fb87b712f100b600381128043002c006c02d001a00844aa825b06a202c44e980d7071a1242016d261249e4dac01e800d127e110c1e8802d140e009c644857b24d2125a016d24f26d600f41cc8009276a1a4c02f83cf0cce00fca7480b1001a24fc1e5844307a21b7c2cc802d02462f82016c2e117c23b547018017034637fc7d8400d80be1b7c5b8806d0cce4dacb53803b01620034020802d007e033c930916d276a0dec1e5800929d21a4c09580351d360b842bd80c302dd01061e783d5008101b6010825b091d00d601d8dd9006a03440478145041e0dc45a14041802200ec02080a1179901ae04d91e280430ad4010405b87a201e2015c3af005501661db80b480a7132c0b1404587420112028d6a7004a0e84247404f88ae0e1c0bd805b2bdd010602f836e80571e843d1914d110a185c30494d0804b00942ca8018804f5c549da401b807604a200cd427002a07040e180192d4e3764366813f140e558c309801b098a009c6ca806d0aa2170404480b30191009e00d80150032376430981c32d4e558c503802707b603b400882f11b3612d41c9803b0652014c02880b2804f00540e180192d4e006c36d9427140e376430986212ac61b34015808b053e0c741c984f9001235cc013402b80762ca40838009096a009e24d977e803700540e0958f002a00646ec86210c26070cb5395630726016445b977e803300540e1801900360424ab18e390d3203a40e09427014e0cd419c816707aa394ca5c8031263d006e43380148033017c99c40158046007a008c3d9001600645b894710a7e5bd40138041002202cc07e800900d6146c26483ff27420d4c04186930cc6127c213801529da0372008c0192dea14fca38801b00d6004407d943901061a9423d4011803251c4b7a801b00d614fc013800b00be01c41f183ff055e02840588011009e4964043802a802301dcac283d5002101c6bb485d680370064b7a853f00162dc401a9261011e12b468e910101a218cc4aa8661003601c40e382c12271006e4aa9101004e017ca38836f016201ec09280770e9a035400d407ba1da3b8c72083132a06414a020c0190a7e002c5b885951bb2133cb8186210106448c05980fd001201ec036401980ba002c030859507aa5a9cb818dd9008203c400880192c662eb2078c00b00c2165402c804180c20f642ca96a71bb2184cb8195e90d9a1314078804100da154429b8089038503c62f88fec8193448c29b80fb232d01ee262841b00f50286b7a96f7024e589c99291bc8023004405892c3014100ae1ea80a080230f541988011024e01fc199958f07b200ac19482ff29f24402015c3d917c200ac0de801e80571a7c007802b05fe440202cc0fd02aa01641f78060812b0e2425f8874810737cca7c4067804a0182032d24526960f4403381652b1e07741f980eb00ca442409c8e651f7606bc49f406787a24914032800b09de38b46fb94270d9a5ad2032c15501fa141403080590d221a7434b829501921184033820b07b2020c078812d104602541eb80648107055407e850500c20164348869d0d2e0a5419b816101921184033820b0d4a49141ec970d066a020ca25812d029a13cc02388ba825b0df43d3408380b21a94348869d0d2e0a54b86833502aa0cdc07e80c908c204b4282816100ce082c9a5924507b2) (ReplayFast.packedGroup 6 0x1c00283d100160034008808b000a000400180988003002c00080090b260014006801107ae003cbbe84ad21de3d2c88190cb067e018a007c593025e022c36d86a50d2e131c14a82b68013002c000800d0022022c36d800507ae00243528697098e0a5419a4009800a002c00683d900220f5c00786990e0e0cd424e80f921de0024854400f800a002c0008a07012e003400f83d926964914008808b0db60a140078d0900c604c47948f211e9600248d991db260d003e0ce92451a123802004c04b0516053a002c00b0026007c004803d0116001400786db0e121c1c00a8393280602fc4d582ef07b5005636d801f01164de404889ab050a0c741ed81850445004e00580090b260002004c021001e0044004800b0382509c00c81c30796004c00a89770402353ca1c80ef00ea32d41fd8297067a562200ad4ed06420132009c6db2b465744018847f0065003e007801f00120014194893528060b2a007c0130652001400781c28027005c01d801500160064009859529da06f4ad195d10c92011200bc935003a005600281c30036568a003c00b0002002c00680612ee60172000c001003e00540068351002e001c4d781cb02e1001e00f800702fa01cc015837b070e01744aa86490981005e3198b2313122c540e5806a800f05f4012802a8003000400b8b9116ba001c04b8ebd0129001e00b96a7000e008c52840178002005400b96a7000e009c0118a44804f18cc5ef80270a860d44319809b2e91009e22b96a7122e165431983510136009c3fa80a516e9009e22b850d0c66026c3fa882710a601ac25184250b4259b4024840d085e057c2f4838b11fa4eca00bc015001a005a000c015001a57a40008017812e18cc00b80608003000433186cb002a00345918027070e26ba013cb4516ba18cc17986e8804b0e1c4ae4001abd2025c00a8633001a0094030814f0dd221c42b1800106e254a458a4001801a57a4030801506a218cc012814f0dd221ec390887910621fe43c0819d284e00140008b2314a2242c4878b5d000e0974329833b2ca659b415a82892bd6139c17385e1091611643b18741081a031c2544025abd2025c00a8633001a01841a8801716462d741c386530d722dbc15980290071005e00b94c5009e08ca00bcb1516c61aac12a401581ca005400b8027004a0d4408795e9012e00340828157016e00a406b825f022e045402585a90c62064a014d5e90cc61b2c00686db05224dfc37f821f0e360ed400881bb00a5009e00681050226005c072810f08ae194c01295e9012e045c0bd80a92a51009608780e506a2115c012801e802f005407286db06a2005c00f80270cce00a4148844f004900a607280df0242003408281130c6e043c22b966d0dd62142013c017003e035c006810501be048402c80d8804b424408b4017802e18c408a401781ca043c06f800d020a005c06b86672d4e12ac04b401788ae037c2d580ab10a20484b36401581ca044400a801f021e005c06f85f3012e5a9c01680238036009200bc015003e043c08880e5001a041436586632bd2025c2f2881d1d1601ba00ac11101ca005c00a80de802f0444072800d020a0d4432785ab02fa18d422991e121fa20743f788311a0a57acb3e97390cda097c13185e92959005600681050d96198c08785e5103a4e2a009c5952ac61382004c017003e03cc00480170051002600a801101164a340098009004e005c9bc8041003e262403080232686448c39b802f00aa14dc7238fbb0dda015a017d40311661a14385800a80470184008808b016603f42628507053e120417f910280131a5c34c80150022022c00b8041003e008c017806105da030400d8009221100be00b801f01e600a6a01801326f23092013c0150022022c009928d0645005600b801f01e6005400980271095005600a8029098a005c00993790082007c137923d01e600fc34985250a0e45c41f580b3091a0ae200ac0150036005c00993790082007c01780cb001100be00b801f06da00344a191088053005c020801f01fa02348124015802a005e009805b00264a34032816502764d2c9228011002e0fcc1ec9379003e05240a180290216532c11282d7008625540348c6c802f022c00b401380a2004c1ec934b008e00d400880530082007c1eb803701d6127464d8335066245c403e80b307fe00bc1064035806a011c00f8013006e03ac24e8c9b0e8a14e49ee8080806b00340289261003e008c01b8035100901461e88012808f010400f806501fa0a6a020c041145a019400f810d0af101060208013008e010400f823901e5011e282806700210106028804108ce082c36e801f26960f6403292452bfe141400884d300be21b45e194cb008e00a411280c500d2440a02fc4672bfe4f0401b801e80a3119c02f8051003e0b7c430815a80a318ac02880679786002a02fc6dd0a0a036c0084041a5620102023d3790c56052c0a1927f023601fc0238051802213dc113916d026d011e230808b2936054a020c46120ee007c96880f2807f2e5c0b5403581d6007c03b81490b3e00da00dc3a107320042009c32b0382007a008c011003e004c00d8035007d006e009801b0022007c01a80511849004e01a801307a23e7400d8011003e437c02381af29e2393ca018822806b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37550 : (runProg 6 (evenMask 217) (s37550,get4 s37550 0) p37550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h40 h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37550 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,Z7448,(R u1 Z4 1)⟩,⟨Z895,(R (R Z5033 u60 60) u124 124),Z895,Z895⟩,⟨Z1749,Z6114,Z1749,Z1749⟩,⟨(R u53 Z2724 53),(R Z6911 u40 40),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3881,(R Z7621 u40 40),(R u68 Z173 68)⟩,⟨Z1090,(R Z5220 u91 91),Z1090,Z1090⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,⟨(R u57 Z2922 57),(R (R Z7064 u46 46) u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4604,(R (R (R Z7783 u40 40) u46 46) u95 95),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5485 u60 60) u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,(R (R Z6589 u47 47) u95 95),Z2183,Z2183⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7184 u46 46) u77 77),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4812 u78 78) u91 91),Z621,Z621⟩,⟨Z1507,(R (R (R Z5804 u60 60) u114 114) u124 124),Z1507,Z1507⟩,⟨Z2380,(R Z6777 u77 77),Z2380,Z2380⟩,⟨Z3531,(R (R Z7334 u77 77) u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7477 u40 40),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),(R Z5077 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1813 u103 103),Z6182,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),Z6941,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,(R (R (R Z4039 u60 60) u78 78) u124 124),(R (R Z7657 u47 47) u95 95),Z248⟩,⟨Z1119,(R (R (R Z5295 u60 60) u112 112) u124 124),Z1119,Z1119⟩,⟨Z1990,(R Z6426 u40 40),Z1990,Z1990⟩,⟨(R u121 Z2942 121),(R Z7086 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z476,(R Z4686 u114 114),(R Z7835 u40 40),Z476⟩,⟨Z1320,Z5557,Z1320,Z1320⟩,⟨Z2222,(R (R Z6661 u40 40) u47 47),Z2222,Z2222⟩,⟨Z3337,(R Z7221 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z707,(R Z4859 u78 78),Z707,Z707⟩,⟨(R u96 Z1537 96),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R Z6803 u47 47),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3574,(R (R (R Z7364 u40 40) u77 77) u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7525 u40 40),Z88⟩,⟨(R u68 Z999 68),(R (R Z5135 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z6246 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6977,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z291,(R Z4196 u91 91),(R (R Z7702 u47 47) u95 95),Z291⟩,⟨Z1143,Z5339,Z1143,Z1143⟩,⟨(R u57 Z2097 57),(R Z6478 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3011 57),(R Z7124 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z532,(R Z4749 u78 78),Z532,Z532⟩,⟨Z1349,(R (R Z5669 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2241,(R Z6732 u77 77),Z2241,Z2241⟩,⟨Z3385,(R (R Z7262 u47 47) u95 95),Z3385,Z3385⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R (R (R Z4901 u60 60) u78 78) u124 124),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨(R Z1575 u32 32),Z5990,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2613,(R Z6835 u46 46),Z2613,Z2613⟩,⟨Z3599,Z7398,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,Z7568,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),Z5192,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z6310,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),(R (R Z7023 u40 40) u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4390,(R Z7739 u95 95),(R u4 Z340 4)⟩,⟨(R Z1181 u95 95),(R (R Z5416 u60 60) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2163,Z6538,Z2163,Z2163⟩,⟨Z3158,(R Z7158 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),(R Z4789 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1449,(R (R (R (R Z5735 u60 60) u103 103) u112 112) u124 124),Z1449,Z1449⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3456,(R (R Z7301 u40 40) u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4949 u60 60) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z6054,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6881 u47 47),Z2666,Z2666⟩,⟨Z3644,Z7423,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R (R Z7455 u40 40) u95 95),(R u1 Z9 1)⟩,⟨(R Z914 u114 114),(R Z5040 u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1763 u114 114),Z6130,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2729 53),(R Z6917 u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3885,(R Z7639 u46 46),(R u1 Z180 1)⟩,⟨Z1100,(R Z5229 u114 114),Z1100,Z1100⟩,⟨Z1965,Z6382,Z1965,Z1965⟩,⟨(R u57 Z2929 57),Z7069,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4612 u60 60) u124 124),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2187,Z6610,Z2187,Z2187⟩,⟨(R u128 Z3245 128),Z7191,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z654,(R (R (R Z4823 u60 60) u78 78) u124 124),Z654,Z654⟩,⟨Z1517,(R (R (R Z5820 u60 60) u112 112) u124 124),Z1517,Z1517⟩,⟨(R (R Z2397 u78 78) u112 112),Z6783,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3539,(R (R Z7340 u47 47) u77 77),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,Z7499,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z5085 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1817 u103 103),Z6194,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6953 u40 40),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z254,Z4066,(R (R Z7675 u40 40) u47 47),Z254⟩,⟨Z1123,(R (R Z5304 u60 60) u124 124),Z1123,Z1123⟩,⟨(R (R Z2002 u40 40) u47 47),Z6442,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2946,Z7093,Z2946,Z2946⟩⟩,⟨⟨Z490,(R (R Z4700 u60 60) u124 124),(R (R Z7843 u46 46) u47 47),Z490⟩,⟨Z1329,(R (R (R Z5569 u60 60) u112 112) u124 124),Z1329,Z1329⟩,⟨Z2226,(R Z6677 u47 47),Z2226,Z2226⟩,⟨Z3352,Z7238,Z3352,Z3352⟩⟩,⟨⟨Z713,(R Z4867 u78 78),Z713,Z713⟩,⟨(R Z1551 u78 78),(R (R Z5872 u60 60) u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6814 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,(R (R Z7368 u77 77) u95 95),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R (R Z7533 u40 40) u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5154 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R Z6258 u77 77) u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z6992 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z303,(R (R Z4242 u60 60) u124 124),(R (R Z7719 u40 40) u46 46),Z303⟩,⟨Z1153,(R (R (R Z5370 u60 60) u103 103) u124 124),Z1153,Z1153⟩,⟨(R u121 Z2117 121),Z6493,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3015 57),(R Z7131 u40 40),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4754 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1364,(R (R (R Z5690 u60 60) u112 112) u124 124),Z1364,Z1364⟩,⟨Z2249,Z6736,Z2249,Z2249⟩,⟨Z3415,(R (R Z7279 u40 40) u46 46),Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z4906 u91 91),Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z6006 u40 40),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2639,(R Z6844 u46 46),Z2639,Z2639⟩,⟨Z3606,(R Z7402 u95 95),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,Z7578,(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z5199,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u103 103),Z6330,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7038,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4410 u60 60) u124 124),(R Z7751 u47 47),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R (R Z5424 u91 91) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2169,Z6549,Z2169,Z2169⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7163 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4794 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,(R (R (R Z5751 u60 60) u103 103) u124 124),Z1471,Z1471⟩,⟨(R (R Z2319 u46 46) u47 47),Z6759,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3471,(R Z7305 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R Z4957 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z6066 u95 95),Z1706,Z1706⟩,⟨(R u56 Z2673 56),Z6888,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3671,Z7429,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R Z7459 u95 95),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5054 u60 60) u124 124),Z922,Z922⟩,⟨Z1782,(R Z6146 u40 40),Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R (R Z6923 u77 77) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4006 u78 78) u103 103),Z7645,(R u65 Z202 65)⟩,⟨Z1107,(R (R Z5255 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1969,Z6402,Z1969,Z1969⟩,⟨(R u121 Z2933 121),(R Z7073 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,Z4648,(R Z7806 u40 40),Z440⟩,⟨Z1302,(R (R Z5529 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2204,(R Z6630 u40 40),Z2204,Z2204⟩,⟨Z3317,(R Z7198 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z660,(R Z4841 u78 78),Z660,Z660⟩,⟨(R Z1521 u32 32),(R (R Z5829 u60 60) u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2440,(R Z6789 u46 46),Z2440,Z2440⟩,⟨Z3545,(R (R Z7349 u46 46) u77 77),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R Z7508 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z6210 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6964,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4112 u60 60) u124 124),(R Z7685 u47 47),(R Z275 u78 78)⟩,⟨Z1127,Z5312,Z1127,Z1127⟩,⟨(R (R Z2079 u103 103) u120 120),Z6456,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2954 57),Z7108,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,(R (R Z4726 u60 60) u124 124),Z512,Z512⟩,⟨Z1335,(R Z5576 u114 114),Z1335,Z1335⟩,⟨Z2233,(R (R Z6690 u46 46) u47 47),Z2233,Z2233⟩,⟨Z3359,(R Z7248 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z4881 u78 78),Z722,Z722⟩,⟨Z1567,Z5962,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6823 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R (R (R Z7384 u40 40) u46 46) u77 77),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R Z7542 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5169 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R Z6274 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6999,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z328,(R (R Z4304 u60 60) u124 124),(R (R Z7727 u46 46) u47 47),Z328⟩,⟨Z1165,(R (R Z5387 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7135,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4767 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1396,(R (R Z5705 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2270,Z6740,Z2270,Z2270⟩,⟨Z3422,(R Z7288 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z771,(R Z4922 u91 91),Z771,Z771⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6018 u47 47),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2648,(R (R Z6852 u46 46) u95 95),Z2648,Z2648⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R Z7591 u40 40),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z5206,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6342,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u56 (R Z2882 u40 40) 56),(R Z7053 u77 77),(R u56 (R Z2882 u40 40) 56),(R u56 (R Z2882 u40 40) 56)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4502 u60 60) u124 124),(R Z7757 u40 40),(R u68 Z371 68)⟩,⟨(R Z1231 u120 120),(R Z5430 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2175,(R Z6557 u47 47),Z2175,Z2175⟩,⟨(R u128 Z3198 128),(R Z7170 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4799 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1495 u95 95),(R (R (R Z5771 u60 60) u112 112) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2323,(R Z6767 u77 77),Z2323,Z2323⟩,⟨Z3493,(R (R Z7317 u47 47) u77 77),Z3493,Z3493⟩⟩,⟨⟨Z879,(R Z4964 u91 91),Z879,Z879⟩,⟨Z1729,(R Z6078 u40 40),Z1729,Z1729⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6898 u47 47),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3677,Z7436,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7470 u46 46),(R u65 Z20 65)⟩,⟨Z941,Z5059,Z941,Z941⟩,⟨Z1791,Z6162,Z1791,Z1791⟩,⟨(R u117 Z2740 117),(R (R Z6929 u47 47) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4028 u78 78) u114 114),(R Z7649 u47 47),(R u65 Z214 65)⟩,⟨Z1114,(R (R Z5274 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1973,(R Z6414 u95 95),Z1973,Z1973⟩,⟨(R u121 Z2938 121),(R Z7079 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z461,(R (R (R Z4664 u60 60) u112 112) u124 124),(R Z7821 u40 40),Z461⟩,⟨Z1313,(R Z5541 u103 103),Z1313,Z1313⟩,⟨Z2216,Z6646,Z2216,Z2216⟩,⟨Z3327,Z7205,Z3327,Z3327⟩⟩,⟨⟨Z669,(R (R Z4851 u78 78) u103 103),Z669,Z669⟩,⟨(R u96 Z1528 96),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6796,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3550,(R Z7357 u77 77),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R Z7516 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z5108 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6226,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6969,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4166 u114 114),(R Z7694 u47 47),(R Z280 u78 78)⟩,⟨Z1132,Z5332,Z1132,Z1132⟩,⟨Z2083,(R Z6469 u40 40),Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z7118,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z518,(R (R Z4736 u78 78) u91 91),Z518,Z518⟩,⟨Z1339,Z5586,Z1339,Z1339⟩,⟨Z2237,Z6716,Z2237,Z2237⟩,⟨Z3376,Z7255,Z3376,Z3376⟩⟩,⟨⟨Z740,(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),Z740,Z740⟩,⟨Z1571,Z5978,Z1571,Z1571⟩,⟨Z2576,Z6829,Z2576,Z2576⟩,⟨Z3593,(R (R Z7389 u47 47) u77 77),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3830,(R Z7557 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5180 u60 60) u114 114) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1887 53),Z6298,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2818 53),(R (R Z7006 u47 47) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4362 u91 91),(R (R Z7735 u40 40) u95 95),(R Z333 u103 103)⟩,⟨(R Z1177 u95 95),(R Z5401 u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2151,(R Z6522 u47 47),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7143 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4783 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5722 u60 60) u103 103) u124 124),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6745 u47 47),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3428,(R Z7295 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z790 96),Z4938,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6038 u77 77),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2660,(R Z6872 u40 40),Z2660,Z2660⟩,⟨Z3637,(R Z7417 u40 40),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R (R Z7602 u47 47) u95 95),(R u68 Z169 68)⟩,⟨Z1076,(R Z5214 u91 91),Z1076,Z1076⟩,⟨Z1954,Z6361,Z1954,Z1954⟩,⟨(R u57 Z2917 57),(R Z7058 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4542 u60 60) u103 103) u124 124),(R Z7764 u46 46),(R u68 Z378 68)⟩,⟨(R u57 Z1244 57),(R Z5465 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2179,(R Z6570 u95 95),Z2179,Z2179⟩,⟨Z3211,(R Z7178 u77 77),Z3211,Z3211⟩⟩,⟨⟨Z603,(R (R Z4805 u78 78) u91 91),Z603,Z603⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R Z5787 u60 60) u124 124),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R Z2345 u77 77),(R (R Z6773 u40 40) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3501,(R (R Z7328 u46 46) u77 77),Z3501,Z3501⟩⟩,⟨⟨Z888,(R (R Z4999 u60 60) u124 124),Z888,Z888⟩,⟨Z1738,Z6094,Z1738,Z1738⟩,⟨(R (R Z2717 u120 120) u124 124),Z6904,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3684,(R Z7441 u47 47),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7449 u46 46),(R u1 Z5 1)⟩,⟨Z901,Z5034,Z901,Z901⟩,⟨Z1760,Z6122,Z1760,Z1760⟩,⟨(R u53 Z2725 53),(R Z6913 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3882,(R (R Z7627 u46 46) u47 47),(R u68 Z174 68)⟩,⟨Z1093,(R Z5224 u103 103),Z1093,Z1093⟩,⟨Z1962,(R Z6377 u40 40),Z1962,Z1962⟩,⟨(R u57 Z2926 57),(R (R Z7065 u47 47) u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4609 u60 60) u124 124),(R (R (R Z7784 u40 40) u47 47) u95 95),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5491 u60 60) u91 91) u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2184,(R Z6594 u95 95),Z2184,Z2184⟩,⟨(R Z3237 u47 47),(R (R Z7185 u47 47) u77 77),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z624,(R Z4814 u78 78),Z624,Z624⟩,⟨Z1508,(R (R Z5808 u60 60) u124 124),Z1508,Z1508⟩,⟨Z2382,Z6780,Z2382,Z2382⟩,⟨Z3534,(R (R Z7337 u40 40) u77 77),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7479 u46 46),(R u65 Z28 65)⟩,⟨Z966,Z5079,Z966,Z966⟩,⟨(R Z1814 u103 103),Z6186,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),(R Z6943 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z7661 u40 40),Z249⟩,⟨Z1120,(R Z5297 u112 112),Z1120,Z1120⟩,⟨(R (R Z1998 u40 40) u47 47),Z6430,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u121 Z2943 121),Z7087,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z482,(R (R Z4697 u60 60) u124 124),(R (R (R Z7837 u40 40) u46 46) u47 47),Z482⟩,⟨Z1322,(R (R Z5563 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2223,(R (R Z6662 u40 40) u47 47),Z2223,Z2223⟩,⟨Z3339,Z7228,Z3339,Z3339⟩⟩,⟨⟨Z708,(R (R Z4862 u78 78) u114 114),Z708,Z708⟩,⟨(R u96 Z1539 96),(R (R (R Z5861 u60 60) u114 114) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6808,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3575,(R (R Z7365 u77 77) u95 95),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3795,(R Z7527 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5140 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z6250 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z6978 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z296,(R Z4212 u103 103),(R Z7703 u95 95),Z296⟩,⟨Z1146,(R (R Z5360 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u57 Z2099 57),(R Z6480 u46 46),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3012 57),Z7126,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4750 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,(R (R Z5677 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨Z3388,(R Z7263 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R (R (R Z4902 u60 60) u78 78) u124 124),(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨(R Z1577 u32 32),(R Z5994 u95 95),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2623,(R Z6839 u95 95),Z2623,Z2623⟩,⟨Z3601,Z7399,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R Z7574 u46 46),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z5193 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6318,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R Z7025 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4392,(R Z7742 u40 40),(R u4 Z345 4)⟩,⟨Z1182,Z5417,Z1182,Z1182⟩,⟨Z2164,Z6541,Z2164,Z2164⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7159 u40 40) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4791 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),Z1450,Z1450⟩,⟨Z2313,Z6754,Z2313,Z2313⟩,⟨Z3462,(R Z7302 u77 77),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z840 65),(R Z4952 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z6058,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2667 56),(R Z6885 u77 77),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,Z7424,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R Z7456 u95 95),(R u1 Z10 1)⟩,⟨(R Z915 u114 114),(R Z5042 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1764 u114 114),(R Z6134 u95 95),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2731 53),(R Z6919 u77 77),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3886,Z7641,(R u1 Z181 1)⟩,⟨Z1101,(R (R Z5232 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1966,(R Z6386 u46 46),Z1966,Z1966⟩,⟨(R u121 Z2930 121),Z7070,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4637 u60 60) u124 124),(R (R Z7794 u47 47) u95 95),(R u65 Z427 65)⟩,⟨Z1288,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1288,Z1288⟩,⟨Z2188,(R Z6614 u46 46),Z2188,Z2188⟩,⟨(R Z3263 u95 95),(R Z7193 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z655,(R Z4824 u78 78),Z655,Z655⟩,⟨Z1518,(R Z5822 u112 112),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6784 u95 95),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3540,(R Z7343 u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7501,(R u65 Z32 65)⟩,⟨Z970,Z5086,Z970,Z970⟩,⟨Z1818,(R Z6198 u95 95),Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z6955 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z258,Z4104,(R Z7676 u40 40),Z258⟩,⟨Z1124,Z5306,Z1124,Z1124⟩,⟨(R Z2003 u47 47),Z6450,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2951 57),Z7097,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4702,(R (R Z7849 u46 46) u47 47),(R Z491 u78 78)⟩,⟨Z1330,(R Z5570 u112 112),Z1330,Z1330⟩,⟨Z2228,(R Z6678 u47 47),Z2228,Z2228⟩,⟨Z3353,(R Z7242 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z716,(R Z4871 u78 78),Z716,Z716⟩,⟨Z1564,Z5914,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6818,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,(R (R Z7371 u40 40) u77 77),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R (R Z7535 u46 46) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5159 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z6262 u77 77),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6995 u40 40),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z310,Z4246,(R (R Z7720 u40 40) u47 47),Z310⟩,⟨Z1155,(R Z5371 u103 103),Z1155,Z1155⟩,⟨(R u121 Z2119 121),Z6494,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3036 121),Z7132,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4763 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1365,(R Z5692 u112 112),Z1365,Z1365⟩,⟨Z2253,Z6737,Z2253,Z2253⟩,⟨Z3417,(R (R Z7280 u40 40) u47 47),Z3417,Z3417⟩⟩,⟨⟨Z762,(R (R Z4918 u60 60) u124 124),Z762,Z762⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6010,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2645,(R Z6845 u47 47),Z2645,Z2645⟩,⟨Z3609,(R Z7405 u40 40),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R Z7582 u40 40),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z5200,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z6334 u46 46),Z1924,Z1924⟩,⟨(R u56 Z2872 56),Z7042,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R Z7754 u40 40),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),(R (R Z5425 u91 91) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2171,Z6550,Z2171,Z2171⟩,⟨(R Z3183 u46 46),(R Z7164 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,(R (R Z5758 u60 60) u124 124),Z1472,Z1472⟩,⟨(R Z2320 u46 46),(R Z6760 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3472,(R Z7310 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R Z4958 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R u56 Z2678 56),Z6890,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3672,(R Z7430 u46 46),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R Z7462 u40 40),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5055 u60 60) u124 124),Z935,Z935⟩,⟨Z1787,Z6150,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R (R Z6926 u40 40) u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4011 u78 78),(R Z7646 u40 40),(R u65 Z207 65)⟩,⟨Z1108,(R Z5263 u103 103),Z1108,Z1108⟩,⟨Z1970,Z6406,Z1970,Z1970⟩,⟨(R u121 Z2934 121),(R Z7076 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z446,(R (R (R Z4661 u60 60) u112 112) u124 124),(R (R Z7812 u46 46) u47 47),Z446⟩,⟨Z1305,Z5531,Z1305,Z1305⟩,⟨(R Z2210 u47 47),Z6634,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3319,(R Z7199 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z663,(R (R (R Z4846 u60 60) u78 78) u124 124),Z663,Z663⟩,⟨(R Z1522 u32 32),(R (R Z5835 u60 60) u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2443,(R Z6790 u47 47),Z2443,Z2443⟩,⟨Z3546,(R (R Z7350 u47 47) u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R Z7509 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5101 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6214,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6965 u40 40),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z276 u78 78),Z4122,(R Z7688 u95 95),(R Z276 u78 78)⟩,⟨Z1128,(R Z5313 u91 91),Z1128,Z1128⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6458 u95 95),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2955 57),(R Z7112 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z514,Z4730,Z514,Z514⟩,⟨Z1336,(R (R Z5578 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2234,(R Z6694 u46 46),Z2234,Z2234⟩,⟨Z3372,(R Z7251 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R Z729 u47 47),(R Z4882 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1568,(R Z5966 u77 77),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6824,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3587,(R (R (R Z7385 u40 40) u47 47) u77 77),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3827,(R (R Z7553 u40 40) u46 46),(R u4 Z143 4)⟩,⟨(R u68 Z1016 68),Z5171,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R (R Z6278 u46 46) u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7003 u40 40) u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4328 u91 91) u103 103),(R Z7728 u46 46),(R Z329 u103 103)⟩,⟨Z1167,(R (R Z5394 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u121 Z2126 121),(R Z6510 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7139 u40 40) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4769 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1397,(R (R Z5706 u60 60) u124 124),Z1397,Z1397⟩,⟨Z2272,(R Z6742 u40 40),Z2272,Z2272⟩,⟨Z3424,(R Z7290 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z773,(R (R Z4934 u60 60) u124 124),Z773,Z773⟩,⟨(R u96 Z1649 96),Z6022,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,(R (R Z6853 u47 47) u95 95),Z2649,Z2649⟩,⟨Z3620,Z7413,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R Z7594 u47 47),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z5207,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z6350,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z7055 u77 77),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4503 u60 60) u124 124),(R Z7759 u46 46),(R u68 Z372 68)⟩,⟨Z1235,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1235,Z1235⟩,⟨Z2176,(R Z6558 u47 47),Z2176,Z2176⟩,⟨(R u128 Z3199 128),(R Z7173 u77 77),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4801 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1496 u77 77) u95 95),(R (R (R Z5776 u60 60) u114 114) u124 124),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2326,(R Z6768 u77 77),Z2326,Z2326⟩,⟨Z3495,(R Z7320 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z882,(R (R Z4976 u60 60) u124 124),Z882,Z882⟩,⟨Z1734,Z6082,Z1734,Z1734⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6899,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3680,(R Z7438 u40 40),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7474 u40 40),(R u65 Z21 65)⟩,⟨Z942,(R (R Z5070 u60 60) u124 124),Z942,Z942⟩,⟨Z1793,(R Z6170 u77 77),Z1793,Z1793⟩,⟨(R u117 Z2741 117),Z6933,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4032 u78 78),Z7650,(R Z225 u77 77)⟩,⟨Z1115,(R (R Z5282 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1974,Z6418,Z1974,Z1974⟩,⟨(R u121 Z2939 121),Z7080,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,(R (R (R Z4682 u60 60) u114 114) u124 124),(R Z7828 u46 46),Z462⟩,⟨Z1316,(R (R Z5548 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2219,(R Z6654 u40 40),Z2219,Z2219⟩,⟨Z3331,(R Z7209 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1530 96),(R (R (R Z5850 u60 60) u112 112) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2450 u112 112),Z6798,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3563,(R (R Z7358 u46 46) u77 77),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R Z7518 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5112 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z6234 u77 77),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z6972,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R (R Z4178 u60 60) u124 124),Z7695,Z281⟩,⟨Z1134,(R Z5333 u112 112),Z1134,Z1134⟩,⟨(R u57 Z2086 57),(R Z6470 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2982 121),(R Z7119 u95 95),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z520,(R Z4737 u78 78),Z520,Z520⟩,⟨Z1340,(R Z5655 u103 103),Z1340,Z1340⟩,⟨Z2238,Z6718,Z2238,Z2238⟩,⟨Z3378,(R (R Z7259 u40 40) u95 95),Z3378,Z3378⟩⟩,⟨⟨Z749,(R (R Z4892 u78 78) u114 114),Z749,Z749⟩,⟨Z1572,Z5982,Z1572,Z1572⟩,⟨Z2581,(R Z6830 u95 95),Z2581,Z2581⟩,⟨Z3594,(R (R (R Z7392 u46 46) u47 47) u77 77),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3831,(R Z7562 u46 46),(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R (R Z5184 u60 60) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1888 53),Z6302,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),Z7009,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R Z4368 u91 91),(R Z7736 u95 95),Z334⟩,⟨Z1178,(R (R (R Z5405 u60 60) u114 114) u124 124),Z1178,Z1178⟩,⟨(R Z2157 u46 46),Z6526,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7146 u40 40),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4784 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),(R (R Z5726 u103 103) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2292 u124 124),Z6746,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3430,(R Z7296 u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z792 96),(R Z4941 u103 103),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6042,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2661,(R Z6874 u46 46),Z2661,Z2661⟩,⟨Z3639,Z7418,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R Z7603 u95 95),(R u68 Z170 68)⟩,⟨Z1079,(R (R Z5215 u91 91) u112 112),Z1079,Z1079⟩,⟨Z1955,Z6362,Z1955,Z1955⟩,⟨(R u57 Z2918 57),(R (R Z7059 u77 77) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4543 u60 60) u103 103) u124 124),(R Z7766 u47 47),(R u68 Z379 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,(R (R Z6578 u40 40) u95 95),Z2180,Z2180⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7179 u77 77) u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4808 u78 78) u91 91),Z609,Z609⟩,⟨Z1500,(R (R Z5793 u60 60) u124 124),Z1500,Z1500⟩,⟨(R Z2346 u77 77),(R Z6774 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3503,(R (R Z7329 u47 47) u77 77),Z3503,Z3503⟩⟩,⟨⟨Z889,(R (R (R Z5009 u60 60) u103 103) u124 124),Z889,Z889⟩,⟨Z1739,Z6102,Z1739,Z1739⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6905,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3686,Z7442,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R Z7450 u47 47),(R u1 Z6 1)⟩,⟨Z911,Z5035,Z911,Z911⟩,⟨(R Z1761 u114 114),Z6126,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2726 53),(R Z6914 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3883,Z7633,Z175⟩,⟨Z1098,Z5227,Z1098,Z1098⟩,⟨Z1963,(R Z6378 u40 40),Z1963,Z1963⟩,⟨(R u57 Z2927 57),(R Z7066 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4610 u60 60) u124 124),(R (R Z7785 u40 40) u95 95),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5493 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z6602,Z2185,Z2185⟩,⟨(R u128 Z3242 128),(R Z7186 u77 77),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z625,(R (R Z4819 u78 78) u112 112),Z625,Z625⟩,⟨Z1509,(R (R Z5814 u60 60) u124 124),Z1509,Z1509⟩,⟨Z2391,Z6781,Z2391,Z2391⟩,⟨Z3536,(R Z7338 u77 77),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7483 u46 46) u47 47),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),Z5080,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z6190,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z6944,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,(R Z4042 u78 78),(R Z7663 u46 46),Z250⟩,⟨Z1121,(R (R (R Z5300 u60 60) u114 114) u124 124),Z1121,Z1121⟩,⟨(R Z2000 u40 40),(R Z6434 u46 46),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2944 121),(R Z7089 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4698 u60 60) u124 124),(R (R Z7838 u40 40) u46 46),(R Z487 u78 78)⟩,⟨Z1326,Z5564,Z1326,Z1326⟩,⟨Z2224,(R Z6666 u40 40),Z2224,Z2224⟩,⟨Z3341,(R Z7229 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z710,(R Z4863 u78 78),Z710,Z710⟩,⟨(R u96 Z1541 96),(R (R Z5866 u60 60) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z6809 u95 95),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3577,(R (R (R Z7366 u46 46) u77 77) u95 95),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,(R Z7528 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5145 u60 60) u103 103) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z6253 u77 77),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R Z6979 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z301,Z4224,(R Z7706 u40 40),Z301⟩,⟨Z1151,Z5361,Z1151,Z1151⟩,⟨(R u121 Z2112 121),(R Z6482 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3013 57),(R Z7128 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z541,(R Z4752 u78 78),Z541,Z541⟩,⟨Z1362,(R (R Z5684 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2243,Z6734,Z2243,Z2243⟩,⟨Z3412,(R Z7272 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R Z756 u95 95),(R Z4903 u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1578 u32 32),Z5998,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2634,(R Z6842 u40 40),Z2634,Z2634⟩,⟨Z3602,Z7400,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R Z7575 u47 47),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),Z5194,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z6322,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4398 u114 114),(R Z7745 u47 47),(R u4 Z346 4)⟩,⟨(R u56 Z1186 56),(R Z5419 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2166,(R Z6545 u40 40),Z2166,Z2166⟩,⟨(R Z3180 u64 64),(R (R Z7160 u40 40) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4792 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R (R (R Z5744 u60 60) u103 103) u124 124),Z1469,Z1469⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6755 u95 95),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3469,(R (R Z7303 u46 46) u77 77),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4954 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6061,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6886,Z2670,Z2670⟩,⟨Z3647,(R Z7425 u95 95),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R (R Z7457 u46 46) u95 95),(R u1 Z11 1)⟩,⟨(R Z916 u114 114),(R (R (R Z5044 u60 60) u114 114) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6920 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3975 u78 78),(R Z7643 u95 95),(R u1 Z186 1)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨Z1967,(R Z6390 u47 47),Z1967,Z1967⟩,⟨(R u121 Z2931 121),Z7071,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4638 u60 60) u124 124),(R Z7797 u40 40),(R u65 Z428 65)⟩,⟨Z1299,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1299,Z1299⟩,⟨Z2189,(R Z6618 u47 47),Z2189,Z2189⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7196 u40 40),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z657,(R Z4825 u78 78),Z657,Z657⟩,⟨Z1519,(R Z5823 u114 114),Z1519,Z1519⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6787 u40 40),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3542,(R (R Z7344 u77 77) u95 95),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7502,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z5087,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6202,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6957,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z264,(R (R Z4110 u60 60) u124 124),(R (R Z7682 u46 46) u47 47),Z264⟩,⟨Z1125,(R (R Z5310 u60 60) u124 124),Z1125,Z1125⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6453,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2952 57),(R Z7098 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4722 u60 60) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1331,(R Z5571 u112 112),Z1331,Z1331⟩,⟨Z2230,Z6682,Z2230,Z2230⟩,⟨Z3355,(R Z7244 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z717,(R (R (R Z4873 u60 60) u78 78) u124 124),Z717,Z717⟩,⟨Z1565,Z5954,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6819,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3583,(R (R Z7374 u47 47) u77 77),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3808,(R (R Z7536 u47 47) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5162 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,(R Z6266 u77 77),Z1865,Z1865⟩,⟨Z2806,(R Z6997 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z315,Z4252,(R Z7721 u40 40),Z315⟩,⟨Z1158,(R (R Z5379 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u121 Z2121 121),(R Z6498 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),(R Z7133 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,(R (R (R Z4765 u60 60) u78 78) u124 124),Z546,Z546⟩,⟨Z1367,(R (R (R Z5695 u60 60) u114 114) u124 124),Z1367,Z1367⟩,⟨Z2255,Z6738,Z2255,Z2255⟩,⟨Z3418,(R Z7281 u40 40),Z3418,Z3418⟩⟩,⟨⟨Z765,Z4919,Z765,Z765⟩,⟨(R u96 Z1646 96),(R Z6014 u46 46),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,Z6846,Z2646,Z2646⟩,⟨Z3610,(R Z7407 u46 46),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,Z7586,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),Z5203,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6336 u46 46),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),(R Z7047 u40 40),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4420,(R (R Z7755 u40 40) u46 46),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2173,(R Z6553 u46 46),Z2173,Z2173⟩,⟨(R u128 Z3196 128),(R (R Z7167 u46 46) u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4797 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5760,Z1473,Z1473⟩,⟨(R Z2321 u47 47),(R Z6764 u77 77),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3488,(R (R Z7314 u40 40) u77 77),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4960 u91 91) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z6074,Z1723,Z1723⟩,⟨(R u56 Z2679 56),(R Z6892 u95 95),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3674,Z7432,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R Z7464 u46 46),(R u1 Z17 1)⟩,⟨Z938,Z5057,Z938,Z938⟩,⟨Z1788,(R Z6154 u46 46),Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z6927 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4016 u78 78),Z7647,(R u65 Z208 65)⟩,⟨Z1110,(R (R (R Z5265 u60 60) u103 103) u124 124),Z1110,Z1110⟩,⟨Z1971,Z6409,Z1971,Z1971⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z452,(R (R (R Z4662 u60 60) u112 112) u124 124),(R Z7813 u46 46),Z452⟩,⟨Z1310,(R (R (R Z5539 u60 60) u103 103) u124 124),Z1310,Z1310⟩,⟨(R Z2212 u47 47),(R Z6638 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3321,Z7200,Z3321,Z3321⟩⟩,⟨⟨Z664,(R Z4847 u78 78),Z664,Z664⟩,⟨(R Z1526 u32 32),(R (R Z5836 u60 60) u124 124),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2446,Z6791,Z2446,Z2446⟩,⟨Z3547,(R (R Z7353 u77 77) u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,Z7510,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z5104 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R Z6218 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6967 u46 46),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z277,Z4124,(R Z7691 u40 40),Z277⟩,⟨Z1129,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1129,Z1129⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6462,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2956 57),(R Z7114 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z515,(R Z4734 u78 78),Z515,Z515⟩,⟨Z1337,(R (R Z5584 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2235,(R Z6702 u47 47),Z2235,Z2235⟩,⟨Z3373,(R Z7253 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z736,(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),Z736,Z736⟩,⟨Z1569,Z5970,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6825 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R (R Z7386 u40 40) u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3828,(R (R Z7554 u40 40) u47 47),(R u4 Z144 4)⟩,⟨Z1018,(R (R (R Z5175 u60 60) u112 112) u124 124),Z1018,Z1018⟩,⟨(R u53 Z1883 53),(R Z6286 u77 77),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7004 u95 95),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4358 u60 60) u91 91) u124 124),(R Z7733 u95 95),(R Z330 u103 103)⟩,⟨Z1174,Z5395,Z1174,Z1174⟩,⟨(R u121 Z2128 121),Z6514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7141 u46 46) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R Z5709 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6743,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3425,(R Z7293 u77 77),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u32 32),Z4935,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6030,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2658,(R (R Z6870 u40 40) u46 46),Z2658,Z2658⟩,⟨Z3632,(R Z7414 u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R (R Z7599 u40 40) u95 95),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z5208 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6354,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2914 57),(R Z7056 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4506,(R Z7760 u47 47),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5458 u91 91) u103 103) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z6561,Z2177,Z2177⟩,⟨(R u128 Z3200 128),(R Z7175 u77 77),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1497 u77 77) u95 95),(R (R Z5780 u60 60) u124 124),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2342,(R Z6769 u77 77),Z2342,Z2342⟩,⟨Z3498,(R (R Z7323 u77 77) u95 95),Z3498,Z3498⟩⟩,⟨⟨Z885,Z4977,Z885,Z885⟩,⟨Z1735,(R Z6086 u46 46),Z1735,Z1735⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6901 u77 77),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3682,Z7439,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R (R Z7475 u40 40) u46 46),(R u65 Z22 65)⟩,⟨Z950,Z5072,Z950,Z950⟩,⟨Z1799,Z6174,Z1799,Z1799⟩,⟨(R u117 Z2742 117),(R Z6937 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,(R (R (R Z4037 u60 60) u78 78) u124 124),(R (R Z7654 u40 40) u95 95),Z228⟩,⟨Z1116,(R (R Z5289 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,⟨(R u121 Z2940 121),Z7083,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,(R (R (R Z4683 u60 60) u114 114) u124 124),(R (R Z7833 u40 40) u46 46),Z464⟩,⟨Z1317,Z5550,Z1317,Z1317⟩,⟨Z2220,(R (R Z6657 u40 40) u46 46),Z2220,Z2220⟩,⟨Z3333,Z7217,Z3333,Z3333⟩⟩,⟨⟨Z705,(R (R Z4857 u78 78) u103 103),Z705,Z705⟩,⟨Z1533,(R (R (R Z5851 u60 60) u112 112) u124 124),Z1533,Z1533⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6800 u40 40),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3566,(R (R Z7359 u47 47) u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3792,Z7520,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5113,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z6238 u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z6973 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z289,(R (R Z4179 u60 60) u124 124),(R (R Z7699 u40 40) u95 95),Z289⟩,⟨Z1135,(R (R Z5337 u60 60) u124 124),Z1135,Z1135⟩,⟨(R u57 Z2089 57),(R Z6471 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,(R Z7122 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z523,(R Z4746 u78 78),Z523,Z523⟩,⟨Z1346,(R (R (R Z5660 u60 60) u103 103) u124 124),Z1346,Z1346⟩,⟨Z2239,(R Z6722 u95 95),Z2239,Z2239⟩,⟨Z3382,(R Z7260 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R (R Z4893 u78 78) u114 114),(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨Z2582,(R Z6833 u40 40),Z2582,Z2582⟩,⟨Z3595,(R (R Z7393 u46 46) u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3832,(R Z7564 u47 47),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R Z5190 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z6306,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),(R Z7012 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4380 u103 103),(R (R Z7737 u46 46) u95 95),(R u4 Z335 4)⟩,⟨(R Z1179 u95 95),(R (R Z5409 u60 60) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2159 u46 46),(R Z6533 u95 95),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7150,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4785 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6748 u77 77),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3441,(R Z7297 u77 77),Z3441,Z3441⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4943,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z6878 u46 46) u47 47),Z2663,Z2663⟩,⟨Z3641,(R Z7419 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R (R Z7619 u40 40) u46 46),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z5216 u91 91) u114 114),Z1087,Z1087⟩,⟨Z1957,(R Z6366 u95 95),Z1957,Z1957⟩,⟨(R u57 Z2920 57),(R (R Z7062 u40 40) u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R (R Z4577 u60 60) u124 124),(R (R Z7770 u40 40) u95 95),Z387⟩,⟨(R u57 Z1248 57),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2181,(R Z6582 u95 95),Z2181,Z2181⟩,⟨(R Z3233 u64 64),(R (R Z7182 u40 40) u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z615,(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),Z615,Z615⟩,⟨Z1505,(R (R (R Z5799 u60 60) u112 112) u124 124),Z1505,Z1505⟩,⟨(R Z2347 u77 77),(R (R Z6775 u46 46) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3505,(R Z7332 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z890,(R (R Z5018 u60 60) u124 124),Z890,Z890⟩,⟨Z1740,(R Z6106 u77 77),Z1740,Z1740⟩,⟨(R u53 Z2721 53),(R Z6908 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3708,(R Z7444 u95 95),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,Z7451,(R u1 Z8 1)⟩,⟨(R Z913 u114 114),(R (R (R Z5039 u60 60) u112 112) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1762 u114 114),Z6129,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2728 53),Z6915,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3884,(R Z7637 u40 40),(R u1 Z176 1)⟩,⟨Z1099,(R Z5228 u112 112),Z1099,Z1099⟩,⟨Z1964,(R Z6379 u40 40),Z1964,Z1964⟩,⟨(R u57 Z2928 57),Z7068,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4611 u60 60) u124 124),(R (R Z7788 u47 47) u95 95),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5494 u91 91) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z6606 u40 40),Z2186,Z2186⟩,⟨(R u128 Z3243 128),Z7189,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z653,(R (R Z4820 u78 78) u114 114),Z653,Z653⟩,⟨Z1510,(R (R Z5815 u60 60) u124 124),Z1510,Z1510⟩,⟨(R (R Z2396 u78 78) u112 112),Z6782,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3538,(R (R Z7339 u46 46) u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7484 u46 46),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),Z5083,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1816 u103 103),Z6193,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2748 117),Z6952,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,(R Z4047 u78 78),(R (R Z7674 u40 40) u46 46),Z251⟩,⟨Z1122,(R Z5302 u114 114),Z1122,Z1122⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6438 u47 47),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u121 Z2945 121),(R Z7091 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4699 u60 60) u124 124),(R (R Z7840 u40 40) u47 47),(R Z488 u78 78)⟩,⟨Z1328,Z5565,Z1328,Z1328⟩,⟨Z2225,(R Z6674 u46 46),Z2225,Z2225⟩,⟨Z3351,(R Z7232 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z711,(R (R (R Z4865 u60 60) u78 78) u124 124),Z711,Z711⟩,⟨Z1544,(R (R Z5867 u60 60) u124 124),Z1544,Z1544⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6813,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3579,(R (R (R Z7367 u47 47) u77 77) u95 95),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,Z7529,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5147 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z6254 u77 77),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z6989 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z302,(R (R Z4241 u60 60) u124 124),(R Z7712 u40 40),Z302⟩,⟨Z1152,(R Z5365 u103 103),Z1152,Z1152⟩,⟨(R u121 Z2115 121),Z6486,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3014 57),Z7129,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4753 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,Z5686,Z1363,Z1363⟩,⟨Z2247,Z6735,Z2247,Z2247⟩,⟨Z3413,(R Z7275 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),Z4905,(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨(R u96 Z1643 96),Z6002,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2635,Z6843,Z2635,Z2635⟩,⟨Z3603,Z7401,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3841,Z7576,(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z5197 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z6326 u40 40),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),(R Z7034 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4409 u60 60) u124 124),(R Z7748 u40 40),(R u4 Z351 4)⟩,⟨(R u56 Z1195 56),(R Z5423 u91 91),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2167,(R Z6546 u40 40),Z2167,Z2167⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7161 u40 40),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4793 u78 78) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,(R (R (R Z5750 u60 60) u103 103) u124 124),Z1470,Z1470⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6758 u40 40),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3470,(R (R Z7304 u47 47) u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R Z4956 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6062,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2672 56),Z6887,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3651,(R Z7428 u40 40),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R (R Z7458 u47 47) u95 95),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5048 u60 60) u124 124),Z917,Z917⟩,⟨Z1770,Z6142,Z1770,Z1770⟩,⟨(R u53 Z2735 53),(R Z6921 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z3994 u78 78),Z7644,(R u1 Z187 1)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨Z1968,Z6394,Z1968,Z1968⟩,⟨(R u121 Z2932 121),Z7072,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4639 u60 60) u124 124),(R Z7803 u40 40),(R Z436 u77 77)⟩,⟨Z1300,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1300,Z1300⟩,⟨Z2198,Z6622,Z2198,Z2198⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z7197,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨Z658,(R (R Z4838 u78 78) u103 103),Z658,Z658⟩,⟨Z1520,(R (R (R Z5825 u60 60) u114 114) u124 124),Z1520,Z1520⟩,⟨Z2439,Z6788,Z2439,Z2439⟩,⟨Z3543,(R (R Z7347 u40 40) u77 77),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R Z7506 u40 40),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z5088 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z6206,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z6961,Z2753,Z2753⟩⟩,⟨⟨Z270,(R (R Z4111 u60 60) u124 124),(R Z7683 u46 46),Z270⟩,⟨Z1126,(R (R Z5311 u60 60) u124 124),Z1126,Z1126⟩,⟨(R (R Z2078 u103 103) u112 112),Z6454,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),Z7107,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R (R Z4724 u60 60) u124 124),Z493,Z493⟩,⟨Z1334,(R (R (R Z5574 u60 60) u114 114) u124 124),Z1334,Z1334⟩,⟨Z2232,(R (R Z6689 u46 46) u47 47),Z2232,Z2232⟩,⟨Z3357,(R Z7245 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z719,(R (R (R Z4880 u60 60) u78 78) u124 124),Z719,Z719⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6820 u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,(R (R Z7383 u40 40) u77 77),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R Z7540 u40 40),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z5163,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,(R (R Z6270 u40 40) u77 77),Z1871,Z1871⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6998 u47 47),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z321,(R (R Z4302 u60 60) u124 124),(R Z7723 u46 46),Z321⟩,⟨Z1161,Z5381,Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z6502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),(R Z7134 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4766 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R Z5699 u60 60) u124 124),Z1394,Z1394⟩,⟨(R Z2266 u60 60),(R Z6739 u95 95),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3420,(R (R Z7287 u46 46) u47 47),Z3420,Z3420⟩⟩,⟨⟨Z767,Z4921,Z767,Z767⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6016 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2647,(R (R Z6850 u40 40) u95 95),Z2647,Z2647⟩,⟨Z3611,Z7409,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R Z7588 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z5205 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6338 u47 47),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R u56 Z2881 56) u64 64),Z7051,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4501 u60 60) u124 124),(R (R Z7756 u40 40) u47 47),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R Z5429 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2174,(R Z6554 u46 46),Z2174,Z2174⟩,⟨(R u128 Z3197 128),(R Z7168 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4798 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,(R (R Z5765 u60 60) u124 124),Z1478,Z1478⟩,⟨Z2322,(R Z6766 u77 77),Z2322,Z2322⟩,⟨Z3489,(R (R Z7316 u46 46) u77 77),Z3489,Z3489⟩⟩,⟨⟨Z864,(R (R (R Z4963 u60 60) u91 91) u124 124),Z864,Z864⟩,⟨Z1726,(R Z6077 u40 40),Z1726,Z1726⟩,⟨(R Z2690 u60 60),(R Z6895 u40 40),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3675,Z7434,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7468 u40 40),(R u1 Z18 1)⟩,⟨Z940,(R Z5058 u91 91),Z940,Z940⟩,⟨Z1789,(R Z6158 u47 47),Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R (R Z6928 u46 46) u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4018 u78 78),(R Z7648 u46 46),(R u65 Z213 65)⟩,⟨Z1113,(R Z5267 u103 103),Z1113,Z1113⟩,⟨Z1972,Z6410,Z1972,Z1972⟩,⟨(R u121 Z2937 121),(R Z7078 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,(R (R (R Z4663 u60 60) u112 112) u124 124),(R (R Z7820 u40 40) u47 47),Z459⟩,⟨Z1311,(R Z5540 u103 103),Z1311,Z1311⟩,⟨(R Z2215 u47 47),(R Z6642 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3325,Z7204,Z3325,Z3325⟩⟩,⟨⟨Z666,(R Z4848 u78 78),Z666,Z666⟩,⟨(R u96 Z1527 96),(R (R (R (R Z5840 u60 60) u112 112) u114 114) u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6794,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3548,(R (R Z7356 u40 40) u77 77),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R Z7513 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z5107,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z6222 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6968 u47 47),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R Z279 u78 78),Z4126,(R Z7693 u46 46),(R Z279 u78 78)⟩,⟨Z1130,(R Z5329 u103 103),Z1130,Z1130⟩,⟨(R (R Z2082 u112 112) u120 120),Z6466,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2978 121),Z7116,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z517,(R Z4735 u78 78),Z517,Z517⟩,⟨Z1338,(R (R Z5585 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2236,(R Z6715 u77 77),Z2236,Z2236⟩,⟨Z3375,(R Z7254 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z738,(R (R Z4887 u78 78) u112 112),Z738,Z738⟩,⟨Z1570,Z5974,Z1570,Z1570⟩,⟨Z2572,(R Z6826 u47 47),Z2572,Z2572⟩,⟨Z3591,(R (R Z7388 u46 46) u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3829,(R Z7555 u40 40),(R u4 Z145 4)⟩,⟨Z1023,(R Z5177 u112 112),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6294,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R (R Z7005 u46 46) u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4359 u60 60) u91 91) u124 124),(R Z7734 u95 95),(R Z332 u103 103)⟩,⟨(R Z1176 u95 95),(R (R (R Z5400 u60 60) u112 112) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2136,(R Z6518 u46 46),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7142 u47 47) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4782 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z5714 u60 60) u103 103) u124 124),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2290 u112 112),(R Z6744 u46 46),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3427,(R Z7294 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R Z784 u32 32),(R Z4937 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6034,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2659,(R (R Z6871 u40 40) u47 47),Z2659,Z2659⟩,⟨Z3633,Z7416,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R (R Z7601 u46 46) u95 95),(R u68 Z168 68)⟩,⟨Z1070,(R Z5212 u91 91),Z1070,Z1070⟩,⟨Z1952,Z6358,Z1952,Z1952⟩,⟨(R u57 Z2916 57),(R Z7057 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4541 u60 60) u103 103) u124 124),(R (R Z7763 u46 46) u47 47),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2178,Z6562,Z2178,Z2178⟩,⟨Z3209,(R Z7176 u77 77),Z3209,Z3209⟩⟩,⟨⟨Z602,(R (R Z4804 u78 78) u91 91),Z602,Z602⟩,⟨(R Z1498 u77 77),(R (R Z5786 u60 60) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2344 u77 77),(R (R Z6770 u77 77) u95 95),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3500,(R Z7327 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z887,Z4978,Z887,Z887⟩,⟨Z1736,(R Z6090 u47 47),Z1736,Z1736⟩,⟨(R (R Z2716 u114 114) u124 124),Z6902,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3683,(R Z7440 u46 46),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R (R Z7476 u40 40) u47 47),(R u65 Z24 65)⟩,⟨Z956,Z5074,Z956,Z956⟩,⟨Z1805,Z6178,Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R Z6940 u40 40),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z243,(R (R (R Z4038 u60 60) u78 78) u124 124),(R (R Z7656 u46 46) u95 95),Z243⟩,⟨Z1118,Z5291,Z1118,Z1118⟩,⟨Z1976,(R Z6425 u40 40),Z1976,Z1976⟩,⟨(R u121 Z2941 121),Z7085,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z466,(R (R (R Z4684 u60 60) u114 114) u124 124),(R (R Z7834 u40 40) u47 47),Z466⟩,⟨Z1319,(R (R Z5556 u60 60) u124 124),Z1319,Z1319⟩,⟨Z2221,(R (R Z6658 u40 40) u46 46),Z2221,Z2221⟩,⟨Z3335,Z7220,Z3335,Z3335⟩⟩,⟨⟨Z706,(R (R Z4858 u78 78) u103 103),Z706,Z706⟩,⟨Z1535,(R (R (R Z5854 u60 60) u114 114) u124 124),Z1535,Z1535⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6802 u46 46),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3570,(R Z7360 u77 77),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3793,(R Z7522 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5114,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6242 u77 77),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z6976 u40 40),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,Z4182,(R (R Z7701 u46 46) u95 95),Z290⟩,⟨Z1137,Z5338,Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),Z7123,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z526,(R (R (R Z4748 u60 60) u78 78) u124 124),Z526,Z526⟩,⟨Z1347,(R Z5662 u103 103),Z1347,Z1347⟩,⟨Z2240,(R Z6725 u40 40),Z2240,Z2240⟩,⟨Z3384,(R (R Z7261 u46 46) u95 95),Z3384,Z3384⟩⟩,⟨⟨(R Z753 u77 77),(R (R (R Z4895 u60 60) u78 78) u124 124),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R Z1574 u32 32),Z5989,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2585,Z6834,Z2585,Z2585⟩,⟨Z3596,(R (R Z7395 u47 47) u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,Z7567,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R Z5191 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z6309,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z7020,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4388,(R (R Z7738 u47 47) u95 95),(R u4 Z339 4)⟩,⟨(R Z1180 u95 95),(R (R Z5415 u60 60) u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2161 u46 46),Z6537,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7156,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4787 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R Z5731 u103 103),Z1447,Z1447⟩,⟨(R (R Z2294 u112 112) u124 124),Z6749,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3445,(R (R Z7298 u77 77) u95 95),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),Z4947,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6050,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6879 u46 46),Z2665,Z2665⟩,⟨Z3642,Z7421,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R (R Z7620 u40 40) u47 47),(R u68 Z172 68)⟩,⟨Z1088,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1088,Z1088⟩,⟨Z1959,Z6370,Z1959,Z1959⟩,⟨(R u57 Z2921 57),(R Z7063 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4578 u60 60) u124 124),(R (R Z7782 u40 40) u95 95),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5482 u91 91) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2182,(R (R Z6586 u46 46) u95 95),Z2182,Z2182⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7183 u77 77),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z619,(R (R Z4811 u78 78) u91 91),Z619,Z619⟩,⟨Z1506,(R Z5802 u114 114),Z1506,Z1506⟩,⟨Z2379,(R (R Z6776 u47 47) u77 77),Z2379,Z2379⟩,⟨Z3530,(R Z7333 u77 77),Z3530,Z3530⟩⟩,⟨⟨Z892,(R (R Z5026 u60 60) u124 124),Z892,Z892⟩,⟨Z1743,Z6110,Z1743,Z1743⟩,⟨(R u53 Z2722 53),Z6910,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3710,(R Z7447 u40 40),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37550 ok37550)
