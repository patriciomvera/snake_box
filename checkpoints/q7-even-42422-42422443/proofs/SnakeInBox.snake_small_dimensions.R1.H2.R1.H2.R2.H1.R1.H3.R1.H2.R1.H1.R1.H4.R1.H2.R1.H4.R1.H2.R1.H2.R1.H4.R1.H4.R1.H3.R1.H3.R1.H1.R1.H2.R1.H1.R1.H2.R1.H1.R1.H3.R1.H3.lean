import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23610 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12080685108) (lf 103365233573926) (lf 155655)) (node (lf 12416589993) (lf 1035923578652311580) (lf 12416589993) (lf 12416589993)) (node (lf 123709085556937) (lf 9150512901047276126260) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 693635713119502356) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 98964972421172) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 136347495596060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930329) (lf 1135024762163740726) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072827) (lf 1802339) (lf 2072827) (lf 2072827))) (node (node (lf 83418980732527781374738436) (lf 1035930177802911802) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4765294659) (lf 15033172022) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1144027568740614220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 91268994875406) (lf 3375413) (lf 3375413))) (node (node (lf 270363) (lf 125353251864666) (lf 270363) (lf 270363)) (node (lf 13893197963) (lf 1035923578652377134) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 139654620708948) (lf 7584194637) (lf 7584194637)) (node (lf 3359079) (lf 91269531746326) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 1089626) (lf 127555697705016) (lf 1597587)) (node (lf 11142328842871013457934) (lf 102258474139676) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6107619411) (lf 1035926877187555380) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 1022408385213284378) (lf 8389566517) (lf 8389566517))) (node (node (lf 5301985295) (lf 1026919680013271092) (lf 5301985295) (lf 5301985295)) (node (lf 66524279119913) (lf 17046388764) (lf 66524279119913) (lf 66524279119913)) (node (lf 794715) (lf 139654083772470) (lf 794715) (lf 794715)) (node (lf 140204511772910) (lf 7969669056758351577100) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1677910037) (lf 112159112249420) (lf 1677910037) (lf 1677910037)) (node (lf 918844288368394372) (lf 13690945612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 963883575726997582) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 127552879132686) (lf 3473723) (lf 3473723))) (node (node (lf 123156108083344) (lf 1035953267547095140) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306155323533) (lf 927837186387722286) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 1144050659156230230) (lf 7449731119) (lf 7449731119)) (node (lf 3391859) (lf 6936696432321592819738) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 810743599364210734) (lf 990906280519008326) (lf 1237127)) (node (lf 1369121227842846736) (lf 963872580610506780) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5839052823) (lf 918836583665713206) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 1022420480646676518) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 117653515976709) (lf 3288604689) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 1135043453861691420) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890896033) (lf 102260621869114) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260685) (lf 990893082486964236) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 1135020364721520718) (lf 12416458905) (lf 12416458905)) (node (lf 8486466157489772093574) (lf 16643981396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579048063144) (lf 1144037464479629390) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457357) (lf 990882087907393556) (lf 3457357) (lf 3457357))) (node (node (lf 810740302977712260) (lf 139653412872294) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 43435743043599) (lf 1135002771931217966) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225344864161882050265136) (lf 139654889177178) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3473789) (lf 990900780007997466) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1253521) (lf 963865986829303854) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 139651667558428) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1008919572671742006) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496542763149099064) (lf 1022425979681292348) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812111379) (lf 918836587625283642) (lf 1812111379) (lf 1812111379)) (node (lf 2089147) (lf 102266661453876) (lf 2089147) (lf 2089147)) (node (lf 1876069) (lf 139650459713594) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 5903633721598635327502) (lf 3195173) (lf 3195173))) (node (node (lf 102264984453258) (lf 17046741076) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027399365) (lf 17047535718) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 139652338729044) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 1044956069761974292) (lf 3277145) (lf 3277145))) (node (node (lf 3288670247) (lf 14362001436) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434573) (lf 1035926877187260468) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 9298276032309361573990) (lf 958547) (lf 958547)) (node (lf 112159112134684) (lf 114359947362336) (lf 112159112134684) (lf 112159112134684))))) (node (node (node (node (lf 1138821) (lf 12482723845) (lf 101166881374256) (lf 1138821)) (node (lf 3959808043) (lf 139649654046748) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353737) (lf 98962086985780) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056371) (lf 1022418280415428628) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 918833288956182580) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 1008923970718318620) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117012018962432152) (lf 131948912263222) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711436586065756268) (lf 16846225512) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 1116994971229945914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624729795) (lf 112162668904506) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1144031966787190860) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 103363622961166) (lf 3522869) (lf 3522869))) (node (node (lf 1812127759) (lf 136347495645189) (lf 1812127759) (lf 1812127759)) (node (lf 44535388872717) (lf 139649654112302) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 1080981565830021206) (lf 16175177957) (lf 16175177957)) (node (lf 3539303) (lf 990895282181341206) (lf 3539303) (lf 3539303)))) (node (node (node (lf 172037) (lf 15435874309) (lf 114361826410556) (lf 172037)) (node (lf 11879702699) (lf 117653515976732) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369477) (lf 1144037462734798900) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582645) (lf 972862188551864346) (lf 16980582645) (lf 16980582645))) (node (node (lf 927820697673220230) (lf 1080962875676033076) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11511308765289616048152) (lf 139653009899548) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107619407) (lf 7896125300132025040954) (lf 6107619407) (lf 6107619407)) (node (lf 3482023) (lf 6789095450437302304780) (lf 3482023) (lf 3482023))) (node (node (lf 3825410069) (lf 139651668025420) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878649892996) (lf 17047322700) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642313) (lf 139651801841742) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 5903651739295679725588) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1135032458745249797) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 9298086850338686091310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 1135030259721961562) (lf 16175194287) (lf 16175194287)) (node (lf 3252619) (lf 87971265249306) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598023) (lf 95666571755566) (lf 127556637229126) (lf 598023)) (node (lf 16174686377) (lf 1080966172666970140) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 102260621656118) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 1022435873809694758) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715087) (lf 125353251864630) (lf 10805715087) (lf 10805715087)) (node (lf 9224218816401005428890) (lf 11677384750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709823844512) (lf 963872580879171642) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277077) (lf 990899679556829196) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 117653516222469) (lf 3959660571) (lf 3959660571)) (node (lf 5973286983) (lf 17047404630) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052578913616040) (lf 9298194954321929224270) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211601) (lf 990893083023835156) (lf 3211601) (lf 3211601))) (node (node (lf 1026919682362613892) (lf 1135043454465704056) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912858300559) (lf 9298185929530488422446) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 1144046261780742240) (lf 132507057856721) (lf 132507057856721)) (node (lf 1105925) (lf 990910675612794906) (lf 1105925) (lf 1105925)))) (node (node (node (lf 1646745) (lf 1026916381478387758) (lf 1646745) (lf 1646745)) (node (lf 33538930286629) (lf 1008919572671741980) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865737) (lf 1117005965339246646) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641107641) (lf 16845865020) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 102263507550266) (lf 12013707411) (lf 12013707411)) (node (lf 1548473) (lf 117659824472116) (lf 1548473) (lf 1548473)) (node (lf 107598678076771388835266596) (lf 8855464078357723643962) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326245) (lf 990874390923231246) (lf 3326245) (lf 3326245))) (node (node (lf 15944730714125) (lf 1026938369496236039) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077641) (lf 810743596478529582) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 1035951066443415636) (lf 2056431) (lf 2056431)) (node (lf 3440987) (lf 6493947550754970746902) (lf 3440987) (lf 3440987))) (node (node (lf 3825541157) (lf 15435874332) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192721) (lf 8264979113515059462196) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 1144050660901060720) (lf 974899) (lf 974899)) (node (lf 117656670355484) (lf 6936723459416915230756) (lf 117656670355484) (lf 117656670355484))))) (node (node (node (node (lf 1138823) (lf 13825064965) (lf 114361021104176) (lf 1138823)) (node (lf 12550758539) (lf 98961684070428) (lf 12550758539) (lf 12550758539)) (node (lf 8855378520966094717072) (lf 963869282344288308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056518695862450) (lf 1022408384944848918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000833945388945089052676) (lf 98964972666932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512781245968695318) (lf 1117010363385823260) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103322218701) (lf 1135030259721961526) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 5903624713299868942348) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838921751) (lf 139650459451397) (lf 5838921751) (lf 5838921751)) (node (lf 55531042021443) (lf 12482986042) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 9150611993433217990732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 107761669537806) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 17046388741) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 8264979110216524578862) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 8855446079352376918102) (lf 15906676941) (lf 15906676941)) (node (lf 3506539) (lf 990906277297782806) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1220741) (lf 16643981317) (lf 14765490236) (lf 1220741)) (node (lf 131403519221903) (lf 126450682740764) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974708232082422267924) (lf 1144039661758087220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 1022420480244023328) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 139650056749061) (lf 1187857) (lf 1187857)) (node (lf 136901614280857) (lf 1135032458745249820) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843297) (lf 927843783860142138) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8559982881516640485388) (lf 3178761) (lf 3178761))) (node (node (lf 5973155865) (lf 1026933973664432206) (lf 5973155865) (lf 5973155865)) (node (lf 98531217821735768226848774) (lf 125358150811726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 1008919572671840334) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 8559982885914686996500) (lf 3260741) (lf 3260741))) (node (node (lf 8338730055520019054755) (lf 139653278654564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854107422429315212) (lf 1026916379263664174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 139653278367834) (lf 17114718415) (lf 17114718415)) (node (lf 3449251) (lf 6936804518712649908250) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 918829990421299246) (lf 1044956074325377112) (lf 1187975)) (node (lf 3691421747) (lf 112155823800348) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1116994970222805046) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295513) (lf 1022420481317765168) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879456909) (lf 138546787041285) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860061) (lf 117659421818926) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 9298122885732774887482) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 990910674673270796) (lf 3211543) (lf 3211543))) (node (node (lf 6107127827) (lf 125353251864660) (lf 6107127827) (lf 6107127827)) (node (lf 7047028805) (lf 16643981402) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 1144046260572782670) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 7305793440084505690132) (lf 3424597) (lf 3424597))) (node (node (lf 88858040197222780681601030) (lf 139654889177095) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1071971074416656582) (lf 1144052855495163950) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367919587536) (lf 1144040764490956900) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 1105948) (lf 127553684439066) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1812045835) (lf 1116988374025961518) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593337364) (lf 1135020364117164060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584074776) (lf 123151745450038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521802424) (lf 16845946950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 963872580610506759) (lf 14161207443) (lf 14161207443)) (node (lf 1515681) (lf 131953475846196) (lf 1515681) (lf 1515681)) (node (lf 134705543946405) (lf 1144040761672384570) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440943) (lf 84671925010446) (lf 3440943) (lf 3440943))) (node (node (lf 33537319477269) (lf 1080981567373705302) (lf 33537319477269) (lf 33537319477269)) (node (lf 6107537483) (lf 9297969756748374245422) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 1117018059967332436) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 8559982887014198624278) (lf 3318163) (lf 3318163))) (node (node (lf 7046897705) (lf 2080796) (lf 7046897705) (lf 7046897705)) (node (lf 114912858317001) (lf 1144016572013559860) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 1130485979371716622) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 126452897726492) (lf 103365099356196) (lf 126452897726492) (lf 126452897726492))))) (node (node (node (node (lf 1204363) (lf 1106004) (lf 103366441533496) (lf 1204363)) (node (lf 26941189316623) (lf 1035926877187244060) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 9150548929844295155764) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 1130512368188047382) (lf 8121131093) (lf 8121131093))) (node (node (lf 918813498284261508) (lf 98962086723589) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772813337) (lf 126450683035676) (lf 31339772813337) (lf 31339772813337)) (node (lf 16913244364) (lf 1135032458745249846) (lf 16913244364) (lf 16913244364)) (node (lf 1139548161054703804) (lf 990873291277369356) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 963853893275631750) (lf 112155823800325) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1144040762880344140) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309881) (lf 114358739402766) (lf 3309881) (lf 3309881))) (node (node (lf 53328528777233) (lf 1026943867054456839) (lf 53328528777233) (lf 53328528777233)) (node (lf 130306155323589) (lf 9297996778346138517550) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 9150666042126304673878) (lf 7584211023) (lf 7584211023)) (node (lf 3441009) (lf 127553416003606) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 2080901) (lf 8560226106682844512324) (lf 188423)) (node (lf 8781442908838841073806) (lf 17046093852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 9298239976024551850036) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1022418281489170468) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957263) (lf 102263507337270) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 139653412601884) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 9150512904345811009594) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 7969714092754625363980) (lf 3293449) (lf 3293449))) (node (node (lf 14563877015) (lf 1080977169192976462) (lf 14563877015) (lf 14563877015)) (node (lf 127008023109831) (lf 737364) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 139651801890894) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 990879888884105236) (lf 3211591) (lf 3211591))) (node (node (lf 10773132748219717271556) (lf 1135033558995271782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535523106831) (lf 1144031964773924910) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 1135039055815114842) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375485) (lf 990895282449776666) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1187973) (lf 95663149137925) (lf 1187973) (lf 1187973)) (node (lf 92484965266054652776169490) (lf 1035940071326973980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076770979996205891734) (lf 139651667558454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 1130512370469748792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14027202705) (lf 17046093831) (lf 14027202705) (lf 14027202705)) (node (lf 139100906021045) (lf 136351119769646) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 1035930175722438714) (lf 1876195) (lf 1876195)) (node (lf 3440925) (lf 127552744914956) (lf 3440925) (lf 3440925))) (node (node (lf 10403070090) (lf 131950455947348) (lf 10403070090) (lf 10403070090)) (node (lf 13490512069) (lf 17047486560) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 117653784674388) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 107762072190996) (lf 3424599) (lf 3424599))) (node (node (lf 1035923583082487942) (lf 12482723868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071971074416623758) (lf 98961684086836) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367650955440) (lf 1144050660095754340) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 98964972404764) (lf 7969840204539308245024) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 11476770955) (lf 1135002772669693998) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 123151745450012) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 1008923970718318646) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056315) (lf 120960775381080) (lf 2056315) (lf 2056315))) (node (node (lf 46731190509587) (lf 1008908580172857402) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025441) (lf 12482723894) (lf 12685025441) (lf 12685025441)) (node (lf 9003074083391570215076) (lf 1144050657277182010) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 990879888481452046) (lf 3244337) (lf 3244337))) (node (node (lf 10478020867438799962132) (lf 1135024762768031830) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13893214411) (lf 963865983540707374) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 1117024657037197396) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391845) (lf 990879889018322966) (lf 3391845) (lf 3391845))) (node (node (lf 15637749927) (lf 95663149137948) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573321) (lf 9298077846437966217268) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 936826794463068174) (lf 2007251) (lf 2007251)) (node (lf 17046741020) (lf 96768163708966) (lf 17046741020) (lf 17046741020)))))) (node (node (node (node (node (lf 548871) (lf 442373) (lf 8560172046994641551398) (lf 548871)) (node (lf 15637815465) (lf 1080959575597105180) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353741) (lf 9298086853637220974644) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 1022401787740766228) (lf 2023603) (lf 2023603))) (node (node (lf 11476885643) (lf 837768490630152197) (lf 11476885643) (lf 11476885643)) (node (lf 9002839869819446395028) (lf 138546787287068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 139652338729014) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089211) (lf 1859804) (lf 2089211) (lf 2089211))) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 13356277955) (lf 15301640246) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 963882476215369804) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391797) (lf 96766553096206) (lf 3391797) (lf 3391797))) (node (node (lf 2214780943) (lf 126452897726554) (lf 2214780943) (lf 2214780943)) (node (lf 927853687049044106) (lf 1080959575597170734) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 139654889177172) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 96767089967126) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 1106010) (lf 107764756545596) (lf 1597603)) (node (lf 11142328842871013425166) (lf 112155286749212) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14430134467) (lf 1080962874132348980) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 828747000475746330) (lf 7852564565) (lf 7852564565))) (node (node (lf 113811198713999) (lf 1026919677798285319) (lf 113811198713999) (lf 113811198713999)) (node (lf 11511025036863824265240) (lf 1026943867054456860) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510272591) (lf 1135043453861691446) (lf 6510272591) (lf 6510272591)) (node (lf 3162371) (lf 990874390789013516) (lf 3162371) (lf 3162371))) (node (node (lf 3825410071) (lf 1026932871938015237) (lf 3825410071) (lf 3825410071)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1035941170838667342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 5903633724897170210836) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 1080989262411497477) (lf 2617548835) (lf 2617548835)) (node (lf 121509793800333) (lf 8486430111093989425198) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1144052858179518550) (lf 16175194343) (lf 16175194343)) (node (lf 3424627) (lf 7969714100451206758426) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 95661135872005) (lf 114362497499206) (lf 1368199)) (node (lf 11216124826914795094032) (lf 102260621656092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511405016791359471638) (lf 927843783054671926) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 1022425978204897318) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 117656670355510) (lf 5436088337) (lf 5436088337)) (node (lf 11585104749883086422042) (lf 139654620708892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 1026922976333430842) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 7969840193544191967244) (lf 3178773) (lf 3178773))) (node (node (lf 14563942553) (lf 139651802243150) (lf 14563942553) (lf 14563942553)) (node (lf 1646665) (lf 2080852) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 9150611994532729618510) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 90169885884436) (lf 3490125) (lf 3490125))) (node (node (lf 1026913085091496068) (lf 1135039056419192944) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302181903) (lf 8855446057362144362542) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510795824) (lf 1144039664710877280) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506557) (lf 108861986488346) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384593) (lf 95666437832750) (lf 1384593) (lf 1384593)) (node (lf 837768498751226002) (lf 113255335444508) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426882133) (lf 1026933971449659446) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 138003474776124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422773267) (lf 927843783054671877) (lf 3422773267) (lf 3422773267)) (node (lf 2089135) (lf 112162266251316) (lf 2089135) (lf 2089135)) (node (lf 57731139018789) (lf 8412724206189379584058) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 6789077437138304417806) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 17046757460) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564270277) (lf 17047617648) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 126450683035732) (lf 1941707) (lf 1941707)) (node (lf 3342681) (lf 14765162516) (lf 3342681) (lf 3342681))) (node (node (lf 3825541159) (lf 737308) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 139650056765492) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 1144050660229972070) (lf 958515) (lf 958515)) (node (lf 113254932381701) (lf 118757993938976) (lf 113254932381701) (lf 113254932381701))))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 103365904662576) (lf 1204357)) (node (lf 12550791339) (lf 98959670804508) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353681) (lf 1035926877187506228) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 1022420479438716948) (lf 1859795) (lf 1859795))) (node (node (lf 42333143932939) (lf 927840484519739397) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772796951) (lf 1026938369496236060) (lf 31339772796951) (lf 31339772796951)) (node (lf 9150593986187843141784) (lf 136347495645238) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347516) (lf 5903597691702104670220) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 98966046916740) (lf 1135009369000722437) (lf 98966046916740) (lf 98966046916740)) (node (lf 14161600707) (lf 113262180548666) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1035940071327088716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408183) (lf 7305793436785970806798) (lf 3408183) (lf 3408183))) (node (node (lf 221207) (lf 136348368306266) (lf 221207) (lf 221207)) (node (lf 12249124497688531386436) (lf 7600896323561772761134) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980517101) (lf 1117010363385856086) (lf 16980517101) (lf 16980517101)) (node (lf 3309929) (lf 103364159832086) (lf 3309929) (lf 3309929)))) (node (node (node (lf 303109) (lf 15436128358) (lf 990910677894496316) (lf 303109)) (node (lf 97318524510351) (lf 6040240156) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 8486529193584326639668) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 120956614631450) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 1116991672560844852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622761) (lf 1035953265466703900) (lf 12416622761) (lf 12416622761)) (node (lf 745559) (lf 918836584605384762) (lf 745559) (lf 745559)) (node (lf 3514795) (lf 6936669403027247153164) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 113255335444485) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 13825114190) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 8855401038958056620110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 6789095454835348815892) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 1135032459483644004) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 1144027566727348270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 139653009899610) (lf 17114718439) (lf 17114718439)) (node (lf 3375481) (lf 90170288537626) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598057) (lf 837765192095219717) (lf 118761215164496) (lf 598057)) (node (lf 16174686353) (lf 1116994970222805020) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 1008908577555300406) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 11140882470) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456911) (lf 131950321729590) (lf 11879456911) (lf 11879456911)) (node (lf 1548349) (lf 102266258800686) (lf 1548349) (lf 1548349)) (node (lf 123709823778976) (lf 8265105217603160948794) (lf 123709823778976) (lf 123709823778976)) (node (lf 3293461) (lf 8560172032700990390284) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 8926216276) (lf 6107144219) (lf 6107144219)) (node (lf 7047028807) (lf 15033172058) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1144040763014561870) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 101165002326036) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 139654620708869) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 1144039661355434030) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856689) (lf 1144050659827318880) (lf 132507057856689) (lf 132507057856689)) (node (lf 8926167047) (lf 118757591285786) (lf 8926167047) (lf 8926167047)))) (node (node (node (lf 1646761) (lf 1035923580733145134) (lf 1646761) (lf 1646761)) (node (lf 33538930286613) (lf 1035941170838618140) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865689) (lf 1135020364117164086) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 1044942873944719428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 102263641767994) (lf 14161191059) (lf 14161191059)) (node (lf 1548465) (lf 12080332852) (lf 1548465) (lf 1548465)) (node (lf 130307766132933) (lf 9150611983537613340730) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 82472901722126) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025429) (lf 1035945570965700694) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638143177) (lf 8264952088618760306734) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 1080987063388209236) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 7674539171474529533974) (lf 3473755) (lf 3473755))) (node (node (lf 7046766629) (lf 16107044892) (lf 7046766629) (lf 7046766629)) (node (lf 101553310987325458780586000) (lf 8412553066105004310580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 1144052859924349040) (lf 811091) (lf 811091)) (node (lf 8926216220) (lf 96768029491236) (lf 8926216220) (lf 8926216220))))) (node (node (node (node (lf 1204359) (lf 13825515598) (lf 118759067680816) (lf 1204359)) (node (lf 1433647) (lf 963869282075574300) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 8412679166894570913844) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 1130494776001740822) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 98961684070407) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512780695877238806) (lf 1135024762163740700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 138553499295948) (lf 1035953265466703926) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 6051198665889813790732) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84023517546404981246148614) (lf 139650460065850) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042054213) (lf 123157785346106) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 1144039663368699980) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211577) (lf 990900779202691086) (lf 3211577) (lf 3211577))) (node (node (lf 2214830105) (lf 17046741082) (lf 2214830105) (lf 2214830105)) (node (lf 112713566560397) (lf 8412553062806469427246) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1144037465016500310) (lf 16980484301) (lf 16980484301)) (node (lf 3285391) (lf 114359276273686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1351813) (lf 16644087928) (lf 127555966140476) (lf 1351813)) (node (lf 96218744414351) (lf 131948911968284) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308434414017740820) (lf 8855473082258443518004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 10738229280) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973581) (lf 139650057412660) (lf 1140973581) (lf 1140973581)) (node (lf 16711622825) (lf 139653278367772) (lf 16711622825) (lf 16711622825)) (node (lf 6510288977) (lf 8265069188806141919290) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 84671790792716) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 1035941172919189582) (lf 10268893333) (lf 10268893333)) (node (lf 127008023060679) (lf 136353267253326) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 1035941170838716494) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 84672327663636) (lf 3293509) (lf 3293509))) (node (node (lf 1351717) (lf 1080990363332509798) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 1080959575597416494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 1135033558256894042) (lf 17114718383) (lf 17114718383)) (node (lf 3473785) (lf 990893083426488346) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253511) (lf 927837185984806917) (lf 14765719640) (lf 1253511)) (node (lf 3959857203) (lf 963882476215304220) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068102) (lf 1135009369000722486) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440164409) (lf 1130512369932877872) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14026940557) (lf 138547391594550) (lf 14026940557) (lf 14026940557)) (node (lf 68723570810909) (lf 11677679662) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 1144031965579231290) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 118756651761676) (lf 3227927) (lf 3227927))) (node (node (lf 6107127819) (lf 125351037140999) (lf 6107127819) (lf 6107127819)) (node (lf 5973352521) (lf 2080858) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 9298276019115222040654) (lf 909355) (lf 909355)) (node (lf 3473749) (lf 7969876226739257507860) (lf 3473749) (lf 3473749))) (node (node (lf 783718705347707014) (lf 11677319196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 936862535504150670) (lf 837768490630168628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085498367919587504) (lf 9298240002412830916708) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 95666437472284) (lf 91270202834976) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 2885787659) (lf 1116988374160179246) (lf 2885787659) (lf 2885787659)) (node (lf 93091568025196665124454420) (lf 139651801792540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297449857048) (lf 125351037141046) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9187586568371679461560) (lf 13959454800) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013756563) (lf 963872583899070522) (lf 12013756563) (lf 12013756563)) (node (lf 1450145) (lf 136351522422836) (lf 1450145) (lf 1450145)) (node (lf 9003074085041039229124) (lf 9298239979323086733370) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 6125039686479826386958) (lf 3457327) (lf 3457327))) (node (node (lf 33537319477261) (lf 1117010363385823237) (lf 33537319477261) (lf 33537319477261)) (node (lf 6107553867) (lf 1144013273075974190) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 1135032458745249876) (lf 2056395) (lf 2056395)) (node (lf 3490145) (lf 84672461881366) (lf 3490145) (lf 3490145))) (node (node (lf 11342766245) (lf 95661135872028) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573325) (lf 918833286070501428) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 1130494775464869902) (lf 2023669) (lf 2023669)) (node (lf 131950321729564) (lf 118758262374436) (lf 131950321729564) (lf 131950321729564))))) (node (node (node (node (lf 1335435) (lf 14362386518) (lf 118759604551736) (lf 1335435)) (node (lf 25841409253391) (lf 1080962874132037660) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107603027) (lf 9298122882434240004148) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 10067140630) (lf 8121131061) (lf 8121131061))) (node (node (lf 112159649513604) (lf 98964972716084) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279136309) (lf 131948912263196) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295948) (lf 139653278367798) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 8559955859918876213260) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 117657945956486) (lf 112159112200268) (lf 117657945956486) (lf 117657945956486)) (node (lf 97926681115941660810297348) (lf 138550948364346) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 1144046260438564940) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 990910674807488526) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164750401552) (lf 1117015860944044039) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724033677) (lf 1144016571610906670) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 9298239994716249522262) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 6125039693076896153626) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 2080775) (lf 8560262135479863541828) (lf 319495)) (node (lf 1450033) (lf 918836583665713180) (lf 1450033) (lf 1450033)) (node (lf 5973401671) (lf 1144046258827952180) (lf 5973401671) (lf 5973401671)) (node (lf 8121147447) (lf 1022420480512458788) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 102263641554998) (lf 2214731789) (lf 2214731789)) (node (lf 11585104750433446281258) (lf 1117024657037197340) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1585320401054597152) (lf 9298086856935755857978) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 990879888347234316) (lf 3326217) (lf 3326217))) (node (node (lf 10805780629) (lf 1080977169327194190) (lf 10805780629) (lf 10805780629)) (node (lf 7896134315035445444742) (lf 15033172052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 8486511193479468286030) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342663) (lf 87970862596116) (lf 3342663) (lf 3342663))) (node (node (lf 10773348921001831055364) (lf 139653412601861) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449747535) (lf 1008901980485795886) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 139654083772506) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391869) (lf 103364428267546) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1253509) (lf 95666572001326) (lf 1253509) (lf 1253509)) (node (lf 12550840499) (lf 1080976068271767580) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270018969750) (lf 113255335444534) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466033208) (lf 12348842040) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7674638256168252850316) (lf 17046757430) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 138550143057966) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 1080966172667232314) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 5903624714399380570126) (lf 3490077) (lf 3490077))) (node (node (lf 12483518610) (lf 136347495596039) (lf 12483518610) (lf 12483518610)) (node (lf 14027399367) (lf 126459138850916) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 1080981565829988436) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178841) (lf 108861583835156) (lf 3178841) (lf 3178841))) (node (node (lf 1035923583015338118) (lf 13690830876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071970524325265550) (lf 963869282075590708) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085497268139327664) (lf 1144052859119042660) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 98959536390151) (lf 990895282852429856) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 13624254603) (lf 139649654046725) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 125351037141020) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 1026938369496236086) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024123) (lf 14496325720) (lf 1024123) (lf 1024123))) (node (node (lf 46731190542357) (lf 1026922976333217797) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416589985) (lf 13690830902) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 1144052856300470330) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 87970459942926) (lf 3309873) (lf 3309873))) (node (node (lf 10478020865789331144716) (lf 139652338728967) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758980291) (lf 95663551856686) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1135039055815114836) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 8560009908611962896406) (lf 3424613) (lf 3424613))) (node (node (lf 11879653541) (lf 963865983540641820) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353743) (lf 1144026467618357300) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 15234875406) (lf 2007219) (lf 2007219)) (node (lf 11677319173) (lf 101166210285606) (lf 11677319173) (lf 11677319173)))))) (node (node (node (node (node (lf 548875) (lf 1089590) (lf 14765309990) (lf 548875)) (node (lf 15637881001) (lf 1116988373152940060) (lf 15637881001) (lf 15637881001)) (node (lf 123709085556881) (lf 1144027567130001460) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1022407285298987028) (lf 2056419) (lf 2056419))) (node (node (lf 13624369291) (lf 837768495663366196) (lf 13624369291) (lf 13624369291)) (node (lf 9002857884217955877012) (lf 17046339612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 123151745499190) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 2056412) (lf 2056379) (lf 2056379))) (node (node (lf 810731505810817156) (lf 1080966174210916410) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624713411) (lf 16643981366) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 139651667624012) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 6936804512115580141582) (lf 3424565) (lf 3424565))) (node (node (lf 270359) (lf 131948912263173) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 1116988373153005614) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1026938369496268886) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 6936804516513626652694) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 15301640197) (lf 990900782289698876) (lf 7158066364012550996100)) (node (lf 11142328842320922066958) (lf 113254932594716) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 1116991671688183860) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1022418280818081818) (lf 7852564533) (lf 7852564533))) (node (node (lf 113811198697611) (lf 1035926879268028468) (lf 113811198697611) (lf 113811198697611)) (node (lf 94300641405253634983526424) (lf 1035951066443415580) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 794711) (lf 139654620708918) (lf 794711) (lf 794711)) (node (lf 3260675) (lf 82472767504396) (lf 3260675) (lf 3260675))) (node (node (lf 5972893719) (lf 1035940073407561804) (lf 5972893719) (lf 5972893719)) (node (lf 1026930679425286276) (lf 136353133035596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 1080977167783460942) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 7969669061156398088212) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 1117018060839911524) (lf 2885984291) (lf 2885984291)) (node (lf 130305886822541) (lf 8855364992568851546158) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 1026943867054456922) (lf 17114734831) (lf 17114734831)) (node (lf 3473779) (lf 990879889286758426) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 95666437537838) (lf 118760544075846) (lf 1630343)) (node (lf 1369155862660448272) (lf 1008908577555300380) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748167) (lf 102260219002934) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 1130512369261789222) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 8926216246) (lf 5436219409) (lf 5436219409)) (node (lf 12685107379) (lf 139654889177116) (lf 12685107379) (lf 12685107379)) (node (lf 123709823844560) (lf 1080966172667183162) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195157) (lf 990895281510252556) (lf 3195157) (lf 3195157))) (node (node (lf 14564139161) (lf 139651801792519) (lf 14564139161) (lf 14564139161)) (node (lf 4899528773) (lf 14362034262) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 1144039663502917710) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440975) (lf 7305658332095684329492) (lf 3440975) (lf 3440975))) (node (node (lf 8412526037914533249156) (lf 1135039056553410672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364581849158054887438) (lf 9298167915131978907694) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192074417) (lf 9298194964217533874272) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539325) (lf 990906277566218266) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646737) (lf 1008901982968873006) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 963883575726948380) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1035941170838618166) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 1044959920737026108) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659219) (lf 927843786745823290) (lf 10134659219) (lf 10134659219)) (node (lf 17114292399) (lf 113261777895476) (lf 17114292399) (lf 17114292399)) (node (lf 107598678076773038304280644) (lf 8855446063959214129210) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 6936651389728249266190) (lf 3260709) (lf 3260709))) (node (node (lf 18143888236557) (lf 117656670388310) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012101) (lf 17047683192) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 136347495645268) (lf 1941675) (lf 1941675)) (node (lf 3359067) (lf 127553281785876) (lf 3359067) (lf 3359067))) (node (node (lf 7046766631) (lf 15033171996) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434513) (lf 7527109350565335220276) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 1144052859253260390) (lf 974947) (lf 974947)) (node (lf 113258757996572) (lf 14765260832) (lf 113258757996572) (lf 113258757996572))))) (node (node (node (node (lf 1335429) (lf 13690830853) (lf 8560172052492199690288) (lf 1335429)) (node (lf 11745452171) (lf 837768490630152220) (lf 11745452171) (lf 11745452171)) (node (lf 8855446076609906966728) (lf 1080962874132299828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859763) (lf 16845537300) (lf 1859763) (lf 1859763))) (node (node (lf 42333143965709) (lf 927840488210939956) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772698647) (lf 1035945568885194780) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454455960) (lf 138546787336246) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065756220) (lf 78074720927756) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 98966248267908) (lf 1135009369605242938) (lf 98966248267908) (lf 98966248267908)) (node (lf 8338874188302428700867) (lf 12482936890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 139651667673164) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424567) (lf 7674728318260832927758) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 138546787336197) (lf 221199) (lf 221199)) (node (lf 12249124496039062568972) (lf 7896044228741662457902) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 1135024762163773526) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 990900779739562006) (lf 3359083) (lf 3359083)))) (node (node (node (lf 565253) (lf 16107044869) (lf 118759872987196) (lf 565253)) (node (lf 11879702695) (lf 123151745204252) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623812) (lf 8855464075059188760628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712114357) (lf 10335576090) (lf 16712114357) (lf 16712114357))) (node (node (lf 927837190414786694) (lf 1116991671687872519) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622837) (lf 1080989262411497500) (lf 16711622837) (lf 16711622837)) (node (lf 745551) (lf 1144026468021010490) (lf 745551) (lf 745551)) (node (lf 3547567) (lf 7969687071156861091852) (lf 3547567) (lf 3547567))) (node (node (lf 3825475609) (lf 963883579015348302) (lf 3825475609) (lf 3825475609)) (node (lf 56630687948871) (lf 117661569302606) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 9298122896727891165262) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 6936669407425293664276) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 139653278367749) (lf 11476983971) (lf 11476983971)) (node (lf 8707800064226900869260) (lf 95663552102446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1035953265466703962) (lf 16040911055) (lf 16040911055)) (node (lf 3408249) (lf 91269800181786) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605869320014184452) (lf 837765197128482862) (lf 14765654096) (lf 79791760605869320014184452)) (node (lf 1080961229026295952) (lf 139650459451420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 1026922976333217846) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 15235072038) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940559) (lf 131950455947318) (lf 14026940559) (lf 14026940559)) (node (lf 33539064504349) (lf 112161863598126) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709555343520) (lf 8486466146488078221370) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326229) (lf 990900779068473356) (lf 3326229) (lf 3326229))) (node (node (lf 32437539397643) (lf 123154228576340) (lf 32437539397643) (lf 32437539397643)) (node (lf 5436416069) (lf 15301640282) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 9150666037728258162766) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 990895282047123476) (lf 3342673) (lf 3342673))) (node (node (lf 56628003282983) (lf 139654620708871) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912858267791) (lf 1144040760867078190) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057660081) (lf 9150621013826612281444) (lf 132507057660081) (lf 132507057660081)) (node (lf 229381) (lf 1044956070164627482) (lf 229381) (lf 229381)))) (node (node (node (lf 7379454317793767374980) (lf 1080959575597105157) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 1080977167783411740) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 139651801792566) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933528) (lf 16845930564) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403111059) (lf 963872580610506757) (lf 10403111059) (lf 10403111059)) (node (lf 1548449) (lf 125356405981236) (lf 1548449) (lf 1548449)) (node (lf 134705812644037) (lf 9298185936127558189114) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359023) (lf 5903651735997144842254) (lf 3359023) (lf 3359023))) (node (node (lf 33537051025421) (lf 1080981565829988357) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663051) (lf 8412526041208705155118) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 139653009899604) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 7969687076654419230742) (lf 3490139) (lf 3490139))) (node (node (lf 3825606697) (lf 16643981340) (lf 3825606697) (lf 3825606697)) (node (lf 101553901283135817486237712) (lf 8855274923874838855732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1144052860461219960) (lf 811059) (lf 811059)) (node (lf 9060433948) (lf 990893084097576996) (lf 9060433948) (lf 9060433948))))) (node (node (node (node (lf 1335431) (lf 688133) (lf 14765391920) (lf 1335431)) (node (lf 26941189349415) (lf 98962086723612) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609906933904) (lf 8486466143189543338036) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389599349) (lf 1130500273559961622) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887797112474236461060) (lf 963869282075574277) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1515577) (lf 139652338728988) (lf 1515577) (lf 1515577)) (node (lf 15034196172) (lf 1080989262411497526) (lf 15034196172) (lf 15034196172)) (node (lf 139104664395965) (lf 6789068428839538032652) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118207768879251) (lf 139650460082234) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 9150621000632472748108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227961) (lf 108861181181966) (lf 3227961) (lf 3227961))) (node (node (lf 6509830173) (lf 17046388743) (lf 6509830173) (lf 6509830173)) (node (lf 121509793849485) (lf 8855274920576303972398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 9150611998930776129622) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 118757322850326) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1613957) (lf 16912523388) (lf 7674737355146901635140) (lf 1613957)) (node (lf 11745452175) (lf 136347495350300) (lf 11745452175) (lf 11745452175)) (node (lf 12544308436063486509076) (lf 9298194940028278063156) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 15235022880) (lf 2023543) (lf 2023543))) (node (node (lf 2214731791) (lf 139650056749063) (lf 2214731791) (lf 2214731791)) (node (lf 16711622809) (lf 1117019159478976540) (lf 16711622809) (lf 16711622809)) (node (lf 6510288929) (lf 8486430117691059191866) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 6789122472035066576908) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 1035941173053407310) (lf 10805780631) (lf 10805780631)) (node (lf 118211393151171) (lf 17047339086) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803301) (lf 1080977167783510094) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 6789122476433113088020) (lf 3342661) (lf 3342661))) (node (node (lf 55528894275619) (lf 1117019160485757030) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 139649654358062) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 139653412601946) (lf 16040714415) (lf 16040714415)) (node (lf 3187075) (lf 101165404979226) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384583) (lf 927837189676056622) (lf 127557845188696) (lf 1384583)) (node (lf 3959873587) (lf 1008918473160097820) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 927853678659469366) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66527500640313) (lf 16845766704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11879587985) (lf 17046093829) (lf 11879587985) (lf 11879587985)) (node (lf 12685107381) (lf 123156980039726) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 1008908577555562554) (lf 811075) (lf 811075)) (node (lf 3293463) (lf 1044956069225103372) (lf 3293463) (lf 3293463))) (node (node (lf 6107389979) (lf 126452763508820) (lf 6107389979) (lf 6107389979)) (node (lf 7047094345) (lf 136354475212896) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 1144050658619359310) (lf 811083) (lf 811083)) (node (lf 3490133) (lf 990899680093700116) (lf 3490133) (lf 3490133))) (node (node (lf 8486285992611741450374) (lf 12080021532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781587041621250719886) (lf 918833285130797108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8892402629997261095088) (lf 1144046262049177700) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 95666571690012) (lf 96767761055776) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 9597722763) (lf 1135002771930857477) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 117653516222492) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622509769) (lf 17046339638) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531562716496056) (lf 15235416144) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 102263641817146) (lf 14161240211) (lf 14161240211)) (node (lf 12685090993) (lf 138550545711156) (lf 12685090993) (lf 12685090993)) (node (lf 9003074085041039229092) (lf 1144046259230605370) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 6789122473134578204686) (lf 3522863) (lf 3522863))) (node (node (lf 33537050976269) (lf 1117010363385823239) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107521091) (lf 837765192095285294) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 139653278367828) (lf 2056363) (lf 2056363)) (node (lf 3514795) (lf 6789122477532624715798) (lf 3514795) (lf 3514795))) (node (node (lf 11879653543) (lf 837765192095219740) (lf 11879653543) (lf 11879653543)) (node (lf 132505178595533) (lf 8486421107193269551156) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056437) (lf 1022420479036063758) (lf 2056437) (lf 2056437)) (node (lf 138546786828293) (lf 1044956070835716132) (lf 138546786828293) (lf 138546786828293))))) (node (node (node (node (lf 1597579) (lf 14362402902) (lf 1044956072177893432) (lf 1597579)) (node (lf 11142049619144025096206) (lf 1116991671687872540) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 5704933443) (lf 1144031965176578100) (lf 5704933443) (lf 5704933443)) (node (lf 8389566565) (lf 16845553686) (lf 8389566565) (lf 8389566565))) (node (node (lf 112159850864772) (lf 1008905281503756340) (lf 112159850864772) (lf 112159850864772)) (node (lf 66524279136297) (lf 136347495645212) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510305367) (lf 139653412601910) (lf 6510305367) (lf 6510305367)) (node (lf 1139548160517701820) (lf 81373255860236) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 117657878806662) (lf 963882479369502796) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926681115943860034904068) (lf 17047175226) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498697) (lf 1144050658485141580) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391803) (lf 118756785979406) (lf 3391803) (lf 3391803))) (node (node (lf 15100813465) (lf 1135030260326170720) (lf 15100813465) (lf 15100813465)) (node (lf 130306960662733) (lf 9150503890549486485550) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 1144046261109653590) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 6493974574551758274586) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 2080903) (lf 14765555780) (lf 581639)) (node (lf 62125695688745) (lf 927843783054671900) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401623) (lf 1144050656874528820) (lf 5973401623) (lf 5973401623)) (node (lf 7986798679) (lf 972867686110003236) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 113254932594693) (lf 3288473613) (lf 3288473613)) (node (lf 11585104750433446281242) (lf 1135039055815114780) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890961617) (lf 1144027567532654650) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 87970325725196) (lf 3195149) (lf 3195149))) (node (node (lf 12416393365) (lf 1117005965339246597) (lf 12416393365) (lf 12416393365)) (node (lf 8486430125394151096454) (lf 15435874388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 8855446074954330406990) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 7231862348601457147924) (lf 3375437) (lf 3375437))) (node (node (lf 88255274414891845003001860) (lf 139653412855910) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436465167) (lf 1080959575597465646) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510992464) (lf 1135043453861691482) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3416479) (lf 990899680496353306) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 963865983540641797) (lf 1384581) (lf 1384581)) (node (lf 12148170915) (lf 1117004865827602460) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 963883575726948406) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643491687329514818043960) (lf 15235219512) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 918836583665713157) (lf 1204243) (lf 1204243)) (node (lf 138551150198964) (lf 17047076910) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 1116994970223067194) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 8559955861018387841038) (lf 3522845) (lf 3522845))) (node (node (lf 12483518602) (lf 138547391594580) (lf 12483518602) (lf 12483518602)) (node (lf 14564270279) (lf 138553766936676) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 1117010363385823316) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 114359142055956) (lf 3211609) (lf 3211609))) (node (node (lf 1384489) (lf 13825064988) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 98962086740020) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 9298240003512342544486) (lf 974965) (lf 974965)) (node (lf 98965106622492) (lf 103364830920736) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 10403045515) (lf 139649654759470) (lf 10403045515) (lf 10403045515)) (node (lf 6936804533563976614036) (lf 126450682986524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043033) (lf 1080981565829988406) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007707) (lf 15235481688) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 1026922978548154426) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442483872) (lf 688182) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731273252903) (lf 927853679062138956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195187) (lf 90169483231246) (lf 3195187) (lf 3195187))) (node (node (lf 2214813719) (lf 139652339130454) (lf 2214813719) (lf 2214813719)) (node (lf 13758980235) (lf 1008901980485500974) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 139654083772500) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 87970996813846) (lf 3457381) (lf 3457381))) (node (node (lf 12416524453) (lf 95663551791132) (lf 12416524453) (lf 12416524453)) (node (lf 123709085573265) (lf 927840484922605620) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056439) (lf 16845488142) (lf 2056439) (lf 2056439)) (node (lf 11678031918) (lf 7231970444888118886438) (lf 11678031918) (lf 11678031918)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1105974) (lf 127554489745446) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1135002771930857500) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 963869282075836468) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 1022408384810631188) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 918833285130780677) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 117653784674332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570648) (lf 125351037190198) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 15571116136) (lf 2072701) (lf 2072701))) (node (node (lf 83572884127876) (lf 1116994971095728186) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 2080822) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 963882476483821644) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 101164599672846) (lf 3506485) (lf 3506485))) (node (node (lf 270351) (lf 131950321729626) (lf 270351) (lf 270351)) (node (lf 44535388921869) (lf 1135002771930923054) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 1035945568885227606) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 101165136543766) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106501) (lf 15301910628) (lf 108864268189756) (lf 106501)) (node (lf 97318524510375) (lf 5637586972) (lf 97318524510375) (lf 97318524510375)) (node (lf 117661905731730) (lf 139650057060404) (lf 117661905731730) (lf 117661905731730)) (node (lf 7852433461) (lf 1022420479841370138) (lf 7852433461) (lf 7852433461))) (node (node (lf 783705509597364358) (lf 1080962875541815348) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511308765289750265880) (lf 1080987063388209180) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794703) (lf 139654889177142) (lf 794703) (lf 794703)) (node (lf 3416479) (lf 5903651734897633214476) (lf 3416479) (lf 3416479))) (node (node (lf 2214797333) (lf 1080976069681348684) (lf 2214797333) (lf 2214797333)) (node (lf 1026932878448541828) (lf 138552156323916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 1117005965339295822) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 82473304375316) (lf 3350935) (lf 3350935))) (node (node (lf 3422855203) (lf 1117018059967332359) (lf 3422855203) (lf 3422855203)) (node (lf 130306960629901) (lf 9150512897748741242926) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 1080987063388209242) (lf 16175194319) (lf 16175194319)) (node (lf 3506547) (lf 8560009910810986151962) (lf 3506547) (lf 3506547)))) (node (node (node (lf 204807) (lf 95661135872007) (lf 14765572166) (lf 204807)) (node (lf 16174686383) (lf 1026922976333217820) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 963872580610506806) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 936839988602601510) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 125351036895237) (lf 9731956877) (lf 9731956877)) (node (lf 12685107355) (lf 98967723868206) (lf 12685107355) (lf 12685107355)) (node (lf 1013430876934635680) (lf 1116994970223018042) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227925) (lf 103363488743436) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 139651802259534) (lf 1269787) (lf 1269787)) (node (lf 5436416071) (lf 125358687682646) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579047833768) (lf 9150621001731984375886) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457359) (lf 96766955749396) (lf 3457359) (lf 3457359))) (node (node (lf 1026919682161262724) (lf 139654083772423) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912858300615) (lf 9150611976940543574062) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 9298240000213807661152) (lf 132507191877809) (lf 132507191877809)) (node (lf 3383707) (lf 114359544709146) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384601) (lf 1026916379263352837) (lf 1384601) (lf 1384601)) (node (lf 31339638579237) (lf 113255738097692) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 1080977167783411766) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238713) (lf 15235252284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 927843786880041018) (lf 10403094675) (lf 10403094675)) (node (lf 17047175342) (lf 12080283700) (lf 17047175342) (lf 17047175342)) (node (lf 107598678076773038304280612) (lf 1144037463137452090) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 7305586271203111387150) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477275) (lf 1026938369496236037) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564335817) (lf 17047715964) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 17046388820) (lf 1958115) (lf 1958115)) (node (lf 3391835) (lf 5903651740395191353366) (lf 3391835) (lf 3391835))) (node (node (lf 3288670245) (lf 15301640220) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 837768492777685044) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 9298276037806919712880) (lf 974931) (lf 974931)) (node (lf 117653515763717) (lf 127554087092256) (lf 117653515763717) (lf 117653515763717))))) (node (node (node (node (lf 1597573) (lf 13691297868) (lf 107763951239216) (lf 1597573)) (node (lf 12550758563) (lf 927840484519739420) (lf 12550758563) (lf 12550758563)) (node (lf 8265082710607389065360) (lf 139650057011252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 1022401787874983958) (lf 1728691) (lf 1728691))) (node (node (lf 9887580933094851559428) (lf 98961684070405) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512781245968695334) (lf 1080981565829988380) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696388194831515674) (lf 17046388790) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 5682263784414951669772) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1237015) (lf 1135009369739460666) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 117660227125306) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 8486529206778466173004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 8560172033800502018062) (lf 3473719) (lf 3473719))) (node (node (lf 188431) (lf 138547391594586) (lf 188431) (lf 188431)) (node (lf 121510062301387) (lf 837765194242801710) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 139652338761814) (lf 16980484325) (lf 16980484325)) (node (lf 3457387) (lf 8560181045397803286550) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155205) (lf 16107217008) (lf 1044956072446328892) (lf 1155205)) (node (lf 11879702671) (lf 125351036895260) (lf 11879702671) (lf 11879702671)) (node (lf 12544308436063486623764) (lf 9298185932829023305780) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 16845586458) (lf 16980549861) (lf 16980549861))) (node (node (lf 927837190347636870) (lf 1135006070465789957) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 136901614280873) (lf 1117018059967332380) (lf 136901614280873) (lf 136901614280873)) (node (lf 712783) (lf 927843783457488954) (lf 712783) (lf 712783)) (node (lf 3383707) (lf 990876589812301836) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 1026933971449659397) (lf 5972959257) (lf 5972959257)) (node (lf 98530627489893313900199942) (lf 13825163342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1144031966921408590) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 990876590349172756) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 139653278638180) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 1008901980485746734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 1117018059967332442) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 96767358402586) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1106053) (lf 837765197262700590) (lf 127557308317776) (lf 1106053)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1080966172666970166) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 16845684774) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 136348368306230) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860085) (lf 11677630510) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013430876934635680) (lf 8855401027962940342330) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162391) (lf 114358605185036) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 125351037140997) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973286981) (lf 16107044954) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 9298239990318203011150) (lf 892971) (lf 892971)) (node (lf 3375445) (lf 103364025614356) (lf 3375445) (lf 3375445))) (node (node (lf 56628540203047) (lf 139654889177093) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 1144050656471875630) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 9298194966416557129828) (lf 132506789224625) (lf 132506789224625)) (node (lf 1089564) (lf 14765211674) (lf 1089564) (lf 1089564)))) (node (node (node (lf 1006739467) (lf 1080959577006932014) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 1117005965339246620) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 6040485942) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521933496) (lf 15235334214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 963872583764852794) (lf 12013723795) (lf 12013723795)) (node (lf 1515697) (lf 126455917625396) (lf 1515697) (lf 1515697)) (node (lf 128108474179749) (lf 1144039662160740410) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 990876589946519566) (lf 3408175) (lf 3408175))) (node (node (lf 18143888187405) (lf 1080981567239487574) (lf 18143888187405) (lf 18143888187405)) (node (lf 5302231115) (lf 9150395804158429397038) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1080989262411497556) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 990876590483390486) (lf 3539291) (lf 3539291))) (node (node (lf 7046832169) (lf 16912449564) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461298454544) (lf 9297996781644673400884) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 138003474382860) (lf 679987) (lf 679987)) (node (lf 126452763508764) (lf 101166076067876) (lf 126452763508764) (lf 126452763508764))))) (node (node (node (node (lf 1597575) (lf 1089620) (lf 990895284463042616) (lf 1597575)) (node (lf 26941189349391) (lf 1026919677798285340) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609772716176) (lf 8855401024664405458996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131109) (lf 1022420479572934678) (lf 8121131109) (lf 8121131109))) (node (node (lf 79174300680324) (lf 963869285229969460) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339772813353) (lf 123151745499164) (lf 31339772813353) (lf 31339772813353)) (node (lf 16913268957) (lf 1117018059967332406) (lf 16913268957) (lf 16913268957)) (node (lf 1139548161054703836) (lf 6936642381429482881036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 83573018345606) (lf 927853682350473292) (lf 83573018345606) (lf 83573018345606)) (node (lf 97926090784102505085681668) (lf 131953878499386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 9298194953222417596492) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 990906276760911886) (lf 3277113) (lf 3277113))) (node (node (lf 6509830161) (lf 17046757466) (lf 6509830161) (lf 6509830161)) (node (lf 121510062301381) (lf 9150422825756193669166) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 1144039664039788630) (lf 7584211047) (lf 7584211047)) (node (lf 3408241) (lf 14765178902) (lf 3408241) (lf 3408241)))) (node (node (node (lf 122887) (lf 2080773) (lf 990900782826569796) (lf 122887)) (node (lf 11745419407) (lf 138546787041308) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1144040761269731380) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 16845635616) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473615) (lf 102258474139653) (lf 3288473615) (lf 3288473615)) (node (lf 1116994424494424216) (lf 1135033558256893980) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510223393) (lf 8855364999165921312826) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 6936696424625011425292) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 1080977167783411717) (lf 12416393367) (lf 12416393367)) (node (lf 127008023044291) (lf 14362001492) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 1135020364117262414) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 6936696429023057936404) (lf 3162439) (lf 3162439))) (node (node (lf 55528894308389) (lf 1135033558861054054) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 8855401021365870575662) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1117024657037197402) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 7969840201240773361690) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646727) (lf 927837189810274350) (lf 15571058792) (lf 1646727)) (node (lf 3691405347) (lf 1026932871938015260) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068054) (lf 112156226453558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 1022420481854636088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027071633) (lf 17046741046) (lf 14027071633) (lf 14027071633)) (node (lf 16980091067) (lf 125356003328046) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 1026922976333479994) (lf 811043) (lf 811043)) (node (lf 3375389) (lf 14765096972) (lf 3375389) (lf 3375389))) (node (node (lf 102264984453258) (lf 126452897726548) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047159881) (lf 138553498501216) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 1144052857642647630) (lf 811051) (lf 811051)) (node (lf 3539285) (lf 8560172037099036901396) (lf 3539285) (lf 3539285))) (node (node (lf 1035920284480454790) (lf 442396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071971074416656526) (lf 927840484519755828) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1085498367919390896) (lf 9298276031209849946212) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 98959536390149) (lf 990893083829141536) (lf 98959536390149) (lf 98959536390149)))) (node (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025317) (lf 6040485916) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930391) (lf 117653784674358) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 16846028880) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1220629) (lf 1008908580038639674) (lf 1220629) (lf 1220629)) (node (lf 12685090977) (lf 17047126068) (lf 12685090977) (lf 12685090977)) (node (lf 9003056068993060733092) (lf 9298276008120105762874) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 6936696425724523053070) (lf 3211569) (lf 3211569))) (node (node (lf 10477894764999764770828) (lf 1135024762163740677) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6107521035) (lf 927837185984872494) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 139653412601940) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 6936696430122569564182) (lf 3375461) (lf 3375461))) (node (node (lf 12416524455) (lf 927837185984806940) (lf 12416524455) (lf 12416524455)) (node (lf 114912858316945) (lf 9150503893848021368884) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 1130512367651176462) (lf 2007267) (lf 2007267)) (node (lf 17045880837) (lf 14765293604) (lf 17045880837) (lf 17045880837))))) (node (node (node (node (lf 1335443) (lf 737285) (lf 14765457464) (lf 1335443)) (node (lf 11142328842871013457958) (lf 139650056749084) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5704933395) (lf 1008905279020679220) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 1022407285701640218) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 1026919677798285317) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 138546787336220) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305359) (lf 1135039055815114806) (lf 6510305359) (lf 6510305359)) (node (lf 9335178535360133824700) (lf 5903633720499123699724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253401) (lf 112156226453509) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 13690896460) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 1144052857508429900) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 14765113358) (lf 3440955) (lf 3440955))) (node (node (lf 15100813457) (lf 139653010219104) (lf 15100813457) (lf 15100813457)) (node (lf 121510062301325) (lf 1144026467215704110) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 9298276023513268551766) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 6789122479731647971354) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1171591) (lf 810743593928343557) (lf 127556503011396) (lf 1171591)) (node (lf 62125695688721) (lf 102260219002908) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 1144052855897817140) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 16845668388) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 5637586949) (lf 5435957261) (lf 5435957261)) (node (lf 11585104750433446215706) (lf 139654083772444) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890961569) (lf 963872580610719802) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 96766418878476) (lf 3244301) (lf 3244301))) (node (node (lf 14563877013) (lf 1135020364117164037) (lf 14563877013) (lf 14563877013)) (node (lf 8486466154191170060422) (lf 16107044948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 9298167932724164952142) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440973) (lf 7305649324896429572116) (lf 3440973) (lf 3440973))) (node (node (lf 125906229469349) (lf 139653412601863) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302214727) (lf 1116988373153300526) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992432) (lf 139654620708954) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3441021) (lf 107762474844186) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1646725) (lf 963865986695086126) (lf 1646725) (lf 1646725)) (node (lf 12148170899) (lf 1135019264605519900) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 113255738097718) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 16845832248) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1543675923) (lf 918836587491065914) (lf 1543675923) (lf 1543675923)) (node (lf 1532079) (lf 12080037940) (lf 1532079) (lf 1532079)) (node (lf 1859747) (lf 1135009369000984634) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 81373390077966) (lf 3244321) (lf 3244321))) (node (node (lf 102264984453258) (lf 17046339589) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638012103) (lf 17047519332) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 1135024762163740756) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 118757188632596) (lf 3227993) (lf 3227993))) (node (node (lf 2751782949) (lf 688156) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 1008905279020384308) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 1144046262183395430) (lf 958563) (lf 958563)) (node (lf 102263507337244) (lf 990906277968871456) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 11476787339) (lf 139649654775854) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 131948912214044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 1117010363385823286) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007675) (lf 16846094424) (lf 1007675) (lf 1007675))) (node (node (lf 83417800140907063963435012) (lf 1026922978682372154) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1597507) (lf 737334) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 9150512914241415659596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277107) (lf 7674593210272011567118) (lf 3277107) (lf 3277107))) (node (node (lf 2214813711) (lf 125351037190149) (lf 2214813711) (lf 2214813711)) (node (lf 13893198019) (lf 1026916379263418414) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 1135043453861691476) (lf 8389533805) (lf 8389533805)) (node (lf 3506533) (lf 7305658333195195957270) (lf 3506533) (lf 3506533))) (node (node (lf 15637749925) (lf 1008901980485435420) (lf 15637749925) (lf 15637749925)) (node (lf 132505178595473) (lf 927840485325258804) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 675621314609987604) (lf 2023651) (lf 2023651)) (node (lf 12080021509) (lf 990895283255083046) (lf 12080021509) (lf 12080021509)))))))
set_option maxRecDepth 524288 in
private def p23610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14bc28b84e10cf2182430285750b6e193c73b8e37018610ec335824b00da11f409c813f1c1a00a43af8e71068e384c12381c908e642040d84e138c3a160c2688283050206cc16584e70d1637de3bd87b10f7d1d7e706802901860cfc01183031cda0d3412384739c3a00e472f812d03aa393c14681e3054d10ee73b85f50bfa035471b80c30c9e19c473f8353025e12e41f7874b0f521d7c2398471086e10ec19f8021060639b42158e0d027a041a21dc43b1ce137ce09b806c9be30ed44d88441109215a42eb89ab0bfa17d412590d920fa19c423e848121e903566e180d50ce11b3e3da86ce90c3120403640d582820352424c5690ae600fc02283d5109219ac4308df31be11e863de87a10be137ce73b8e71077237f26f8c607008201142fe8459125a39fc21f8e7090c3010470e484980821a0c46d8e1d10920a3472f48498086393a220c9b1135621242fe85f5088219c42e7907d1cfe395430385fd0aea15a4020803f0086011470e8dfd1c9e08e47388459043210fc43049af8eba1b163db86c490af2bdc1678b1c8dbf013404786bd0d65066e36f819a88831104424c40b080e26ba220c66b0b9e14f42ba856921f212041fd847721de422c020803f008608e46f984411c2a37c470c82190786215a220c03f109211046fb48499be62124220c4411c25212602185690aea00fc11c8e5310923962709c68312f937ce021803f008237cc7098e4508820f0c49650f9935e0fd487c8569007e15d402182390082397c72a8e1d1bfa393c424c28d0432212287cc06d08fa43d634190f521ef43dc24e849f1a5d43de6a084a91b2543d63418dab0d06128e6c784a31a7143ce09c8116a1e30cfc1ed50ef890243b6205806ca1d31a0c5b350e58f621c3286ec6250f471ec43d185f08e071ef43814e898f521d7a71fd0a90e411af63db86bc9b87050c06ac0d500d926c61ff89ab0ad2174c2e889b1006600d47448e3f09c639b2576c2cf100126c606c85f50bfa19bc10089b10d0618142b4806d2122011428889c11d12393c27e8e7087ff26ac30285fd0ad217d46e183ff0a6a174c2e884f30cde13d410080d9006a01b400a8201055a07024d5c5fd0ad217d429d85d106ce19b21ffc9ab07fe1a1486e8e69055a2c541678aeca1bb1a0c6ed4b5d81ae01b24d5cdc307fe17f42fa866f0a7a14ec73490dd13560b3c5ae50dd8ad21a1447f88fd21d2439403649ab8c1215a42fa8aed050200c486e89ab00da4364872c5d701ae0bf286ec2d113cd370e1ff86090bfa17d44d885351cd20ad43388e5f027e0a04706826b15d926c62fe85f50cda051433749af89263a121ffc5fd0bea439433883ff0902125c74243ff8d0643742fa85fd21ca19bc29e853b21be36c44d889af0ce215a487690d91b86175c1ff849f1a8943b634189b1135e15a424090df21b2102c2eb50eb8e9e10ba874c8ff11fa4362873d0630e154396156868505b91ade02686b70ec1438687086b4a1c71d7c870c7a90e951b8e3d486e2a1bf26bc4d8806ca1bb17f42b485f50a6a174c17a866ea1b70334036415d828a01b20adc15d0032056a86cc24b049201b2392c7250e521dba865c64121951d663d88758a1af051410090d581b201b2869c7290e49434638790a98f3a1e1a2adc55b21521c82867c67f04aa0aea866c4130f7139be1968e6ea197044414950c9865a13fa863c07d02b11a662c58698a18b0fd41ea50c386ca01b2860c6b700991c563d487148e331dc438c50bf8a12151285ec58d0ba142ee2d485d68f1f1e3c2ad47bb8b4a1a823b9c64b0d411a9e35387ba8ecb1f1c3b246ab80ca01a40d044878d561dca241c0ed0239116e2418069090d115622d860108a942e61c0837f004914162698504a16f136c2d683390c9a1452349c61f0d251e360fc81f309e91abe357878d0ab51db6355876c8ecf1ef43b350b586fa0dec01250b38a3214023a0c79d0e811c7624885930d391bd62df87bb0f7a1e5a354c6ed0f8e1e521e0c4d30e3a1c8435386a90dde1e0c3c782250a0a0f042ad46ad8d5a1bd2858c501215f1bc43c2c7b10f0942b6104821ea157156c3b590a98f3a1e3a853c20904aa0b0a852c7650f8e1ee2851c79d0de50a9e153804d0e2e1ade3c986b6a1430c0c19e4287806607cc0d481c484fb09f42fd828681d703ac0748610a13f00c4316810ca13b180c3078452a13700c409e806ca11f14241af908ea13306a40e181c10c660a0284bc1a9038542562d6909386f215e2847c043211d424602181f700d904160738104a10f421c120508f83ae008c19f508d85be2c72845c04506be01b2844cfe70b763f8204bc02f012d421e37b86e18f6e1b82842c1f3008606a40eb5083845a420602181f503b11cde3da87368d231abc3dc8690a0ff1a042c7862f0d3141f615982b500d941ee1b4806ca0f341e434887b90d5e1c6c3cf82bb0aae17c283cc54b0a9e17c415d90778f461ec438f507581ca042a839c06109091e463a1855b0d561e42209c7c70e3510362068065082541c62c98494a0df096c142506d8eca106c18a86af0e9e10b2835c4d909e541a61568280a0cf0d8c336506582aa0b0a34dc6810d35418e3de871ca0c3094c15d505f8d021a6282ec6150b0e1a2a82dc2550581416618183590c560c9256cc67d02aa0afa2a0c20915b114fe29f806b0a81) (q (ReplayFast.packedGroup 6 0x44762c9905ea23716c43b9511981ae0682153c1ed054d445e0fd81c8a22b18a433751138406150a883c7510ed1441619e90e18042045a864c0ed022d426630c84670cad091635986fb048941e622a8453084a045a832c51709c9416e31585429eff0c542724e5584120b0a3e3c6430f7b16c435047b7819602b21e9c56b07a51ed6181833e8f631a8c35247af88c6195a1e0c5a107811ea601e91068f4f19ec83c47a5807e44123cfc01121c11e76019909889e71364279477d89a61df23cdc63d21911e4e33f90648f1f18047bf471b82e21c6a3c0c67f1ca9140e2698502857f19fc15f44e589a2139207fc02901fd13fe26984fe837700ac0dd41bd805606f20dcc02b03710c660168318862f00b418b431b805a0c6a049c0270125023e013808e8123009c0484095804e0252089c0390225040e014810283a300ec0e8431d805a0c72080c02902011de633f905a865f00f41974331807a0cc2280c4d30a011dd63de87788d771f1c35d47318f8e1e02003c793000d1cbe3c987308dcb1e4c37246c18f261b02394c7a90e5d1b4e3d486d28d8f1ea436347118e521c42384c7290e111b7639486dc8eab1dd43aa47438eea1d0a36dc7750db51e2e3ce878e8ef71e743cd47718f621eba382c7b10e091d463d887508e6b1ec43bd47278e4e1cd23b1c7270ec51d36393874c8e771c9c39d472d8ee21e2a37dc7710df51b9e3b886e68d731edc35c46ff8f6e1cb2351c7b50d4517c63d385f08dfb1e942f846bb8f3e17c212cc6ff04b11ae637e8258809b1aec02646b38d720132358c6b300991a96358804c800f1a9400350b38b2e134c85942bb8cfe0aea161c67f05850af633f82bc858319fc16046898cf61a22347c67b0d1d417633d905c891f19f424744e789a2139a274c4d109d10c260228308878f01141e350f3808243ca2fec62d0bf919e626d8678a0c30fd48304eab8b1a3aaa72fc58d1cbd035634080d48d331a0434c47bb8d061eea3b9c6830ee5444606880968f1b13643c650a1808a4282241c04109051c76340871ca12f07cc84b508f83f2423a082c0310209443e03b809683a7010c0e941d5808607520ebc04303ad076e02181da867f011419f433d808a0cf219dc04506750d0602283408d431a0c35041d9808607620e1c0330385026e017809a8363137c0d8430d89ba0c32085c0310215041e0188106815700fc05540af807e02ba28ac4db0a2941d601890748233010408c411d8082047208dc041023502b601f80ac814f00fc05340a9807e02a204cc02f01310276017809c821300c408441178082045a086c031021913d626c84f489ef136427b451389b6144a288c4db0a21143e26d850e838300cc0e041c9806607220e2c0330389071e01981c6864700d41914321806a0c82193c035064d0c9601a8324865300d419442c98d0a0b2227cc4d909f11a7e340869e8d3b1a0434e46978d021a5a1e4c03f079143c633d90f08aeb16242ba5059806a4162886c2e102b5442e2328f1c8d471a8c0035107818a441a884c9ab0449441e1a3843aa20b029c03f9103810215e2880c04d01fe1b1435950ff9e4205fc7e850fd839e401e28f90069f2b11947ca430b867e13741858610a1f7108c21280249fff409427e8ffe879303341e490fa878f0f1c184c309067943ee04080a8a1f300fc0218238a1eb18ac29a866ca1e319f46e046778cee43be022845489e718ac83384f2a1d3191c22b85f90ce1438600e838121e119de323845508ae0c2c19e46758cea17cc33b50b1899e218623f8860a103058c0b78eaea0ef04e409b8670a0c3169c81fc37907ad3ef623e84549f433bb474581691db53ade18a8eb69eab3e947bc81891df13b26008801302b13ade7aa8fbd02d23b22755c5a707ea175a738c2ad04f91a4633d8690809f013c379c2e31071013e41a8031009e0034019805d1cee1bcc31682ad0bfa09f4127860303a60b2c3378e4f0a2e19ec3c349b189a6167c31f903e8f0f20ac40287fd1016134c2cf863f039e08244d846f3906a39dc7d0867b006a15d4027800d00ba3adc0e98e4f0f0e21044508885114a13442c1820904aa0aec0e7863f0b3e1c841e0879d0de622323c3c8351cee3e8475546f38de61e1c2d3821f1ce21402755ce771d5540fe0e785009ca7073c7294fa195da202a75bce771d6d3aae310867b006a15d43fe880b1d56209a7bfc5f9088e19c275bc8810cf600d42ba8621117223244228eab9caa160c3484e7f8c3a160c345c67b0d1539de17088389c9f136c727470d82221ec438682909ce3145c11d85d29cdb3fc47a7826d2031397e017803508060eca72cc5a707f60f62346c67b0d19395610490609ca704441968f7e9c9f14bc32286789c8b08ec10f4e1d9e76386675e81691f5138562d383fb0bad384e29785a30ba51d1e3ce87469c1b1c6c75b81691f411c6e0b1816f1d551a46348871a8bfb00c401985fc9be319fc10482ba9363140471f82ba9357428c3904849a0ee17c23bec59f0c7e073c85882228ddb1f1c376475f806a40fa35ac5a707f6174233cc5a30a21182632384770cd918162d482470ba515d626c862b0a6a13ca06ac57501a917f615682828aeb1a0c41c44738f3a1df2220c7a90d6a013221dc3ef07ff438402640d59be217d42fe89ab136214f42b484410bae0ffc874884901aa) (ReplayFast.packedGroup 6 0x10ac4ad89530caa138c78382771df913c60fb803b1e02424c783865512b622b4215826d1e223bf427883248a1700f478a803b1e02142c2f9862d20b218ac93d8f111dfa10ac271895288a300f478a803b1e02423c79081f702720d7408c848901ca18b482c86690c563b7c7888f07050e3bf413684e3114507de01d8f01007a3c546fe8dfb03ee04e4225835d0232008490f850d067d113e22784510c2107de01d8f01007a3c546fe8dfb03ee113c2288611243e06bc4e681d700ce045a4e6c03d1e2a37ec6fe8451243e3c7401d8f010a1249f48b08f21139a19548a38f0683ef00ec780803d1e2a07dc2868dfb1bfa4a0690f811c83ef3c7401d8f01007a3c543da8f1103ee42148478efd09ee3c84271895312d2118c4d341f7a11e07dc09b867483ef0464847801f0cea07dc0eb527f81ca04cc08c527d8a121434336527b838a0a1c0ff851099131454644850ea4f313e40ff906aa46b185c91a527781a203641d645cd8192453a2e3c5cd0b8e15e293ac7310d1549ce2ec82fb0ce949c683e806d0a7a19d2937c11708a945be1bc83f522dd49b62d1852f0ba1176e86c85d98bb615742ec526b8b1a100c2e8479b89a61e6a934c6290d31499e09a8118a4cb1a248a58656a4c713fc32b832b08be114a930c339238a496422e851521e607e492fc01f03a5497609b811a8e631cc43dc525b8f821dec2de525986721934229419b8882066a92bc5230cad49561708a08a12b136c84a5233a466139a37bc0bd0482023c35e86f6a4a748cc32b47038e061eb2928c7710f31493e25589faa49b16943b9524b85d219c2924c4730ed5491e272838b0e871d0c3bf506786520d94833524583fe0722921c2510d75490614a845f0ce148fe16d869aa47b164c8db523b8c0609fa91cc57f0d1d48de12d906f04fe04f408352358a4613925b7c6150c422dba919c7750f5948c62bf8688a45f1884167868aa45b15fc3108688a45713f482b52298c3e1a22388c9b1039e1e243888292809f14f4027806ca44f103420b80cd07b5489607780f121f719943318610822b007c00c811521f5488e0759212a443046490fc0f101de184290ec075018e025a90dc42b2433037c08143b38aba15ac1d643ab8766158c1d55217874e0e542bc521584c2083c16446cb81fe0a8c38c86caa42704ec0835093826e07dc15b44eb864a0c842c89092873313ac1cc8322a42315942bb83aea41f1bfc18e84e1039148362c4854487b312f42eb43d387a60f62905c54700ce122a904c0d9082d481e030848aa40b034c20a503f8b6240fa901c55d0ad60eba900c66b0a8d1bd607690f2874315fc37a439187220e842bc51ff802e01b237ed0a90df903ce0798610a3fb07cc0e951fb89de15228fcc0e7020d47de03b8098a3eb01d406380a88deb1bd434451f383fa070a861c035218547c635d87aaa3df09543d351ed9bee13928f5d1eb187a189c6c051eb8c32186c60751e9a2961a3287dd0fb08ad45963109164a3cf180c30784568443082411051e58b06448a3dac3590f69478e09f810ca3c3050c24280650341477e067809ca3bb04d408d51db819202b28ecc07702b1475e063809ca3ab1c1413842d98c620b6412d905f0aca0b228e9c25123a303f413851cf84a246728d9c585236547361b8838ca3971d9436b51c98c5219b28e3c0ed02310a461288290a38b16b432683390a1d470e1b58548a38303f455f51bf84a21e8a8dec5830d1146ee1678780a37318dc3d151b78c620b6c82f51b584121e4a8d9c31509d146c685c8578a34b11dc8d251af87e646b61bc916f8b5a45ba8d5c5910c6641aa289c62b0a2546a6050877ca34f19148d051a58c8e46828abc62122ad468e32191a18c5a0ab4338519f8c7e073c4d890d1a1a20a3a8cec4d30c7e1e8a8cdc2d30c421a328ccc0a10b4208826bcc6150c3e35e28cbc6bb0f71432e12a90caa0d318b483451958842106c6ad519384aa0af28c8c1390235463e8c78c39059a33ca8c7c2d305a22fb28c6c1f703b1462e0318067034146260308416a30f052415e518584b60a028c1c2c702b5460609a8116a2ff1b14358517d80c212328bdc54d0d1145e612982c0a2ef106421643ed87fe0fb28bac6a70d1145ce2c1861d0d1145c603c80968a271914289516f86720f428b6c61122d70c1c19051618c9216ac35045af8c4e1e8a289c52d0a1e144c2ae85af0f1a45840e951698a2e117c32b5167835607028b2c0fd05a610cc34591638eaa1f0a8b0c1a909e9457e34590cd0579457618a842d07161d043a9515b8292448a8acc0a11e0d44e62489138991307e40e94c679912456c8ac8c66a2b712b46445159895631f488d8ca0a2af0b4c34551558c3e449a8a9c58f0c5e1a5a8a8c7310f5513ce29b84f2863f164418f906aa277163c89d514f80fa029a8a6c629222a0dac338514b8d4e1eb28a4c0ed228f04dc08b514580420cf28a1c2050a85450630b851b0cb11bee37d86b2815f01f405742438d661bec1214f7f8b0a3dfa89fd0a50d1544f608986cf0d4944ee317906aa0b7191c033847d0cea416c33851398b261a5a89bc07d015144d625f8674a2670fcc1bc83d0a263190c350512f84a60b0a896c4e5225710b43aa877ea253125434b51278b0e1a22891c2092245449616b907ea2470b443459121a19a0afa88fc0cd0159))) (q (ReplayFast.packedGroup 6 0x4142855d0ab091d4c3e09c81189ba3147c6e8409181220562986c41b091d47068e08c3aa13b4274985d0f308b949e693c854720d513d691b806b06ca070427a53098c6e165c28f850122a21962983c67d08361e8291bc4f924f20702830c58d0b4e0de483083d1243a0ccc1d642d98c620b6497c906ea3e701dc04d469f89221a7a837c25b246e039c83791f3050148de12d92370386019c0fe810705011c3e1048255039e0a3c10f90a30e1d48ee2f9923aa60b01fc164530382fe3c22980d25d023604cc14052ff84aa0554210884923254bf62c1861d09cd433e34590cd219d254e104859f0cfe254a868c1cf21a24bee28d89b0a5f3006c00f8158a5ef17cc3dd50ed881243b2917d22f219a46ea97ac51913614bce12982cd230d4bc614d863b0cb14b6610192d8a0e7134c839404f8a76013a8ffc03523fd1b2e09486ca8617011418551778c3e45da08ac05b0229482e1b5920a8e2318fc388505b80d2416a3cec1f30f392d760208b5c9cfb04a473e52ef817a024a90dc125243548061029200a28318dc8a0529586c612221ccc36907310f2e1af83caa38f050c8e34e7583fe39d277ec3651df949560fc9294a0f7130c83d52358afa48d23cdc59d0f35429e33f90a693eb49544fa4075818e01d2976c13b23f1000601b800086670d6419943c786b60f1a06ac56101a942861ac90a0a12f00cc84b52c784be4b1a975c7230eda123a4d7c12b135d4ba632187baa5cf1c9416052e5873e175a971c36b09190576100815ca5c3080c2a4470b8f421c2c14752a186424a8419252df86a6031435252dd81a6027296dc36709111a7e2c9869ea5b343642a3407580ea47d496bc5b5014d079601c8125088106ee0f284e3034606ea96ac62b09e94b4e2b183d6a5a311dc22a51ff8806102c8ff8320a59f4a5c08352cd81a2443a702c0d3073e47da042c2031c09020e04280830af14b2e06c82030b9e0932964c0d7082d0f2e28383cb06794b1e12e8024a3fb06a48fe52c58b4e0de4961c58d0af14b063e98270a57f161c1b8838a96bb04d45ae50e784aa0a4c87382ba845716341bc90610456032c3d252bd86de0e2a95dc62922714ae68ab8251232d1e3e22a86470f1e114a95bc35b06794ad695a8d2f095a363a95ac4af095634e2959c6830b661a842ff8578a40f019490352b18b6216cc2d58ba2a55f134c2cb86aea0d3096c16a9068a55b14bc33a52ab8f8211cc27452a989ba13641925137819244da951c3e325454a9e16682bca54b033c88752a381423c62860c09707551d86860876108e103d6190928b060a0f42079c0c30335024607a80f280df01bc0598090a543164427a529f805a0d34860529d86621cec026529b897e4a660a1848c9d1f050c74752978032025a94ac50903ad4a4e1b28324a5230514335836b09114a3e0678098a51b033c04b528b86060d64190528986c61212943c07101214a161a3832ea5070814036527d8ac60f6a93dc5350b12174a8fdc1ff2115471e1b384c3091544b60738e34a17f002c009806ca12706ac131509180120044036508f81d6041a83dc36701ae103a839c7a10f061412788c07900f615e277ec4ef06453b7e09c91c69d1f00bc067806c8463162435a422b845608c42bc4e7d81c209b407f4e7586ca47ea71dc03b1c731acc38c82a2935f04044d7846c9c6b04fc0834e1f80ca41ca704c20503fa13d2702c0d920f5380e1b0839706411c6e38d8e8f02ce3a5a6fec99b1c72395c1378e08812b0e2405f80949bf709ac09480fe9a2b146468a4abb818e01d40534aaf80e2023a4e6c133134f0394083499b9336382c1348e04933709ac1368e3a9333033403a839f013125d62fb905e92b7173c8a149538f161c8416048ad82760432451c2bd112705e43eec6db0e451f66073810a8fab147c2918aaa8fa7104c38047cb803202623b1ce251c3e09b4701472f8182091237dc01902111b362ff860b08ad1ade16086678ab2123a286c4d909be07fc0e2450b8b0a0c5489644f18fb21f7403644ed8fa61f5403644519cfa39d425c8e3486370d841914317955e2aec28c8ab4827b04f4086427b89b2136c02b80550a8509e637d824084ef136426d81f780d2019c2a1413781b21052000c03900023baa024c6b708d9011e0d7826280070d74244400183ee00f478a813708963c7418d82791dbe0004788905906060ccc31984ed09e23c82000c2791dbe0c6c01e8f15026e112c78e843703ee00ec780842b0f960004449800304ee13841438efd09c609b47908f070cce424a001c041096a12cc77d8f19026a035c036909103e63c1c1368efc800310ac21b80030002011c02482650c62040c36486cd0e5e1d8c18b846d070a12c424d8f1e84f30c6c01e8f15026e112c78e81f700763c0483a827b04f218b43198efd1e0e0ccc78884511e4207e485f44518caa138c4d3433386060c9218dc03d1e2a04dc2258f1d086e07dc01d8f0100d60ccc1af835b06b242140eb8f211e323c4477e801f0966138c13b842b1dbe41d49098633099a266213bc003008e0124236831b0e5e1d8209bc13700d2046a09bc4511e3a00f478a803b1e02423c7908277023204d409981371dbe3c1c33a865512b625d421584611e223c7c4cd830306420e5c266427783ee00f478a8021003e039419f8edf0a1613c431983251e22) (q (ReplayFast.packedGroup 6 0x27fe31d861926b20b8c0ad89ff196618bc2c7905f236e0ba49ea8b6b19aa474c5f4814b0cfa106c380829b1c46490a659c6190c764d6417193d519662d2c30c841b1b8a332e16891ee9967186431d938726b127fe30c863b26b20b8c6d289ff15462dac6718cd519662fa4268867d2236094407e90eb19952a8e16d8aa296d7095433f863b0c322dac999829b01fa0b3496087809967186431d935905c627fc6d28ce319aa32cc268814b0cfa106c7bc87690e0a4e2c8e98aa38c6246dc838869a93ff291454b8aa313fe19fc12a93992369369630c863b26b2056c171849727aa36948f2c14b1f9d369666a8bbb1b5236940a491e4a7ab291454b93d38836199a9accce7155236ac33f82550836053c998d2eb26624d629e8c0f704f9474630c91d0a79f08243484b6b8c322e445b58255053603f416692c125e5494e92987a2a3a7291430c82cb05b6474c5f4533384aa307c5b5841b029e4ccc85353cd85364f2e07e82cd04e14f1610482550c76186420c87a30e3e429c15d816b21d508ae2d3822aa73719349cd5159853645629dac0132789371612a841b0cfa18645e291b50e3e46e48b08dc48ccf095433e8155276a4cc433353c981de0472348c69105754e1e66a9387223612ac66552358c320c5491a53c78c664dba993c619264d474e14d91d2a78b014c08453c380c209328cbc4d1232e45ca8e8c29b04a20b4c8e84335866a0c328ead1d50f7d4dbe231861926dd4c6698c933ea783073c38f90e5051d4efe00f8156a77703f435d93baa50b1cdc942535789a64efa3bcd3570ef142f61fa90bca77f147c9bd4e3f8a3e429c71f89b08f4f0b443d35175a2ea1eb29dec20915b14d660a786678cce0b0a929c6190a464d6291ac52324a648d29ddc70104e142be8578224a77307e40ec53b7839e4d4a9dac25502aa4baa830c3f520c14dee30c841926f54ece26d853f1d0d4dc620c9370a76301dc947536f8d761d3c3d5936e9e9b169c1fa8f4d06660ea285dc24721751f763ee817aa75f18e4875c6190832118c35d90ea84cf139c1338658a75b4cfc56c8776a757162c34e4ad98b420dbc357455982aa2b6439190d30eda1f142ac535b86e64d6a2acc68b0a9a4c322aac41b01fa1864129814f059a4eac24785590aaa2124160517b8f7e1d442175169a38a45a492c47678ece1a9c8bd930ca243448434653ab84a618643b4876f0eda1d4438290d3085e09c416086530aae17c29d4c2d10d194e9e2be878a92a7134c4a953a5819202a29d1d02d2066195480c53a18c9618429cfc58b0d2d4e761b083d0850b00cc018828499130ce432685ad19114e6e19c8c88a733106c2688848a72f0c549974f4d87ea4dac7a64d419b5612b46a053959e12061c7ee5393a05a408c2158f4ea7230d8c246538f88ae1154211833c845708ac755538d9fca3d8c0b78ed6a7172fa47918c4a8fa71f4c97953899e12063c7c5538799aa4e162568cb29e9b16341fa8f4ca707192433c538187ea0de41d6537f82aa4c7a753c1751d4d0cde19b8c88a48718ec921537d8b56143a9bdc63923e21eba9bcc36306511e463c892bca6ef163c27c537582aa49229b9c035006613e2895c619062a44ac99f5073865a41ca993c419264d46e626991b8a6e3118c9b7c7af20d741ac21646518ea2187c33d84d11efe0c543d1865108594db638487c4a6d748741ea53699e22026a997c7b90eca4c7c20d87bf0ea21f043a0932f23991e9e12a861f0f4d4d9e1ab87608f4f10643d3536580d210429b1c4e3063148de31592369f1f14647c7536181fa22ca835c517061e41aa9afcb5f0a322d829aec129085d4d6e2d0878a8f4f19043d353598cae10a491a535782c610ba9aac043008a14528f7c63b23dd4d4e2cb851f0c6e14029a8c0e101fd4d3e014802d08654d3628f86370cb14cb6269932c8f9701843e547078eaa1c1a2dcc3150c4613441b8858108e61d043c58f7f0b720e2a9a5c74323994d2621693478eaa17c29a2c4d30b3a1e2a3cec79d04f94d0e39282be8f5f18643d75341891e156415f53138c324c4a995c61926554cd62cc9334a67f0c5491a533d864a0eaa99dc14f263d1ade3b284130d6d4ce600c81068f5f18e43d7533780d2019c2a451cba63e472c0bd533587c216f2999d2eb26631c7c24785550f454cbe0b48432a65b18f43d1532b89a618dc98353298b561924288532788c610ba992c9ab23314bae33f87690ede1e8c8698557058546fe1b183209ef3106c1b9848e84431e5437682209bcf0de46f34f778292055454f4f75883605541b892eb15b1058600e81609e9b0de41d7416180420582791c63b237d3be67a68ec502de3f6a77bcef7031e3dda77ac1751fb51ea61db87a89dcb3be40c78f789dc706140c38ee49d3f3a7c7ba818f1de93a7e0c281871dc53a2e74581751e46063c76d4e8b9d16063c74f5323957a2b0428f8ab6a613073c9844de787e60f5a6f0c51f0ef937766f38dd39ba6146c6ee43a58a4637821c9c393074a15e2385c4d30c7e073c385532180ee0eb298fc41b263b0dc4247531b9e22026298cc6bb0eed4c5e068809c864f15742b583a8860b0c14193531586c60c92924c6230afa148c20d831506e21394924848e89eb48dc27a83208e9b01343a683eaa62718e4231865aa62304fc0844337808a0cdc012505188c6) (ReplayFast.packedGroup 6 0x37522abc315217618141ee8517257a1d0c7bf454b859a2bda295c255278237c226bc55d0ee513562c685a50783100c38e837b85d6175a18cc20913a50a7e324937c850f100c1d783ab24060dec949926a8463100c2eb41d98ed21dbc3d190d30aae0b020dec209264a37c20ccc3f507a105360ff827c81e70f04079841908362d12079c3c10c3218ec3278255029a03cc0cc89ff08b6119c8f48e7b0c3219fc3d187bf275227520ccc0f3029a4fa430c863b04aa19fc0cc87bf0f721d443d1919d0826155c740823108c647a473d84bf22c238cc3bc8a1883334ea434680f9859e2752079c6190c7619fc12a814d232e1a1c9f483c10c9e099407989ff08b6119c0ec855709a6152c26a84d71cf21a2424d87bf0f721f0c1c287510eb21dc42098487269e10bc21690990cb60c3c1a88517053e0a7418c87330e561bfc373872d037a14ac71e91ab01f236cc61986b1155606641f484ba81f32a2c4b480f883b3186433f91970f461efc9d486890af641ac4f340f3829a4fa41e086190c76095425881d90aae134c2a586890f7e1ee43a887590ee2104c9a78e810462118c6d993130f5e39ec216829f053a12fc25e83511c6639cc3bc80f2846318640a693e90782332c8b08a8c83b3186433f91970f461e8435d87bf0f5a1d3c9d486890af627849bd85171b4a15fc52b935715590536118814d09a64fa41e0863b03b20a1c2319161186a1c0c55b42878cfe306c54985551b1907660a693e90462134c26883c10c76193c14384631cf60b8c8b086a30e8a019c0a2813903b2396c70d828d1c951d1694a848906d644ea351c67f18562aac2aa8dac850f05349f4823109a60f0431d91610cfe361c60a8555151908c60a684d327d20f0431d82550462118c73d9161050e2adc0a481111c5a3b7c70d428789a6134416d907f16b508c61188a9326623632118c4d105b641fc5a3414da7d20f0430c863b0c9e095433f87a10d761eb43a7823113fe116c23390990cb610b414d86a3094a0c3c28b863b04aa19fc6e9913b1826053428d84e3182a0a1c7f946a3878208c44ff84670c9e116c551849720a508c612a86190cfe18ec3d087ad0f461d149f48c1126f64c4c28b829b15621a8c50b8c2f22c230d428f8c390b4a1624118926b0c0a17446018bf916e20f741b780a1065a16741e24a178cfe095431d93e90c321e849bd87ad26260a6c351851722fa285c56d9359278a2db256dcc1722c230aa351c51708c618642708f4d0a364584351935717e92ac612a86190cfe18ec60887a10f5a4c4c14a90eb01ee4dec9f48d07185a2b6c8f8867f15624f141718bc895b719fc12a863b27d218643d08c1126f61aec3a78463085a43ac07b87ad26260a541878d07185a1e8c38f864f1a2e05241718ada9a2f145c55893230c6630cc27b4c2d8a2e118c30c84e11e9a146c8b08d1726ae30b2683c63105b646dc140855d0c061a82659c1fb05f9304630c83c11a0e0f0433f82550c3218ec3d1876919661aec38089e12692199c6084d078c76199c6c64cb38c3218ec12a867f0c620b6c89c907f0d324dbc683933b1b1232cc6c24d078cce341a9b7d3d9151d0a1e1439382a6af169493552518c6244e28f8c589278d374e31d82550cfe306c14d865b0f5a39ec3d04c338b56192428882e323f930b630c8dd326ae47c46e74c178a3e146c61646a3985647c4619414d982e47c460940f985a203e4160814d0d4548fe26d85a30baa3c44888506b8c66119c30c87a120d545f6317858f26dd1de61688778a29718c491f4db3807a00e42214c2384aa05f41614c21883610646c74bf397e645ca5ffc58f26e52fce28d914a96d301948be479186de1e423e9c57d0a46495c92893ea87834fa492682b927c20f043e9849702b605247e747d3a7c20f044ff84670e064f9c9f48aa32236129c5ff43c1a7c24f9c9f4861905720b8c3b99161223615742ca815b27de36cc31d867f236e308c0a48fcf09221f4c5b48c2117fe2fcc10490a7039e16041e04c2398461f4e3e99348a7c34f9c54d93e727d20b8c88d877322c227f4533859527c22a629f8c63b0ccd29c62568a70a7df0b449d487b908264fb612a91868e07186431d829b26921c0c32d53eb8b320f8c2de53e996a64f9e31d861927a54f962c791b6a15f073c85792faa297452c84c53e3a2e61cc497d51518c76147c9db9151213136ce6dc8db31a6e2f049f0c0a1276e08240e790aea7bf487c08b51e98c760a6c16791e90cb54f761c593db87ba13326f8c2551be141ae35d87ad0e9e41ac84c51f189a247c492b53d994a632cc54553718c9a4dc2191c30306454f5e2328d5e964f16045934a578b0e160c52b51b18b4e46c2953c14f254d4f562b583b0a5e3186c9785331829e4cc292bc61724ad4f361fd84caa66319fc30c841b26612b6e8538adaa7332bc416689eaa633100c98c538b8b1638529c3c14f26394dc619c845ca17b169c85e53598b1618129a4c61904aa4f32999d2df028a132298cc58d21754b7e26492db09954b060b68ebca4a716fc2de92df0cad47be20185d88dfb134c37e89b0a3a70a5417e50718806132a7a6c4d1062a4d2212bc4d704ae1aea6d2c6331b4937164ff8b009b4b18649b8429185360a42671c14b263d32ce30c84d126312fa63b8861909a2494a4ffc9ff05c22d625b5c3791e99)))) (q (q (ReplayFast.packedGroup 6 0x12b46e0400180024c6416a82e68163352c2568db48003038c3b38613077e0b2c73f87bf0ee232643308dc50ea242642f3842f025218ec31b85830f8211cc27283130bee17d4962879d0bea16342fb85a30af20df41df8767059639fc3e0847301c6184c3df87710cc2326c2c184e5061e4bf401587c3090e18b43188265092e26ec00083ab243a0a8c04b871901622da435980371e3500062fa858d0bee15e401585b707ba0f2425d80010e5e40524ddd1110756173c82b479d9a96127c6da40798ada163403c911125c9194665a87428a4f100c24c45258c76323a07bd173077d038e5a984ad077e03dc309876719da2d4c2928bbf04ca038c28b8d29238a03fe2558d6081c7160c20d831522aa2ab43e087bf272e11cc3a087510ca24afc8e68c2f085a038c05f8071025603fc36486c1011d1496293851b0a4a099468c89bf137635dc18a841b0b06455455687c10f7e4e5c23987410ea2194495f91cd185e10b407180bf0256440233cc0f3191d17560798c6c844f49dc68b40f7877e1d9c28d85230a2e325407b8ddf1b76372424f8d51238a12746ce40f799e232545a983bf0ece146c28b80f71aee35b424e8d61238a127c69440f78ece18ec1df8ced0b06146c28b86130bf617cc6e28c99083603cc91487bf0ea21dc4217865b093e03dc14a82271a9632f433c82d50f39089e2c685a707ea17541138b6099e30efc3b3851b193a325464786330be6145c2d1850f06661d9c2fa8c751b8a127c6788c6c992b145c6838c950ece0efc2918b629a8712b46a84d178bee17d41d68d139e22025a683c3bf0ece146c6da8d07095a352a683c3bf0ece146c2918c931bbd340665080f319e9334e66980f3190533c62c683f5247e1d12676c63116cd33662538d38977f45846828767177e32b40798c58977f0b8468682e11a0a1d9c2fc85f3095a340425084ab1b8a34245df8c2a8887110c28b832b053d333618a915522c645da665cc9b054532d66fb9154977f16d4319862d0bf217cc9aa92590672471423a84790a2a2efc0fc800b217e152487680a307a532962d383d09937149c0f492fc9933119c6e24c958b4649aa39ecad90e791d9e3b3862d16c9324e319906098e712642624c39862a160c8e6932f0d1605b40ba931f220e30ba61ac20926b530ce8b987bf0ea21f043a0841b062a4afc259842c8ecf4bdc3b34c2f88360c542194c15862a4d2c3bc46e58dca1c5a5dfc5f90be64c2c2294a7b88c2367a3b3c62d177e29ec60a8767077e160c30982e3174e0b846178cb894f729ec3b34c2fa2b629ba5dfcbbf0c5a30bc2568cdc985f0b843b34c2d8a321df25dfc4ad185a1d9c31682e3177d30b6256862d182a0efc2c1861322b62a7260ac7670c5a18c46de862d0c6229ec2568d5294f717cc3de40d981b210423b3c62d0c6236046f68dbf0ece347460a8aac8ecf18b453d8cf905be2f3c30983bf1b0218c46f68dbf0942372c6f48ca51586052c8b987670f721e0c3b292f51ef2378c6aa91af0956368260ac14b158529ee31686311bda29ec3168de90c5a184c1df86311bda15f434587b9082632949f68ac2978f1d0c6fb868a976319ec268935b0f8245ca53dc2d115850efe3168633077e325c3168633077e37641df86330c5a29ec1718bc694f718b431983bf1b5e17e42f9821314f618fc3208dd91b9a36542d584ad24c2350a53dc62d077e18cc53d8ceb1ae236bc30993d294f70efc319862d05c237621dfc3bf0c6635d417083bf0c6630b45d88cc3041231cc97b8d6f182a15fc30990cf05a229ea616c633077e0b8c6ba4c138c2617e48b443bf877e45846094c178afe48a2609c3bf0c66304c60b8dc505be17e42f984a7094a35146cb8c2b8b5a498260bc633077e305c6158d45235e365c2558db0985712b46d84c178c66305460b81471a262ab46d84c178c66304c16a82df077e17ec164856d182648546d884ab095a365c9cd8d44955b4c7c852915486eb172c2bc41cd8b3e18dc269841b0cf615fc28f873118361a241d08aad0076073423587c10f7e0854854877b26b61e2c3a8877109fe16f41ba934f250a494a1dfc63316be17cc35086330b4a16542f987bd185a305430982e1182e30ac2bf86890f8242a433d84d30c6e147c39883a1039e0854631878b077e13fa616c633185a2f2c3198b7f01e60b845c94c2d8c660b7c1718c129857324c0798ab0983718dc2bf851f24c9305e67480f319291cc62bf93530e621a2260ac6330c62376c3188633182a0b846764c158c6218cc6b9862d1bae03cc64c4c13993603cc6774c118b32166c5d54bf981e628aa5fac51f0a32375a5e4c35f228913ce31585a50c8613ca5b8c5b107a12db61e88adb86ba0cfa279c5890a6a49ec87a84f30ba2435c3374ab1956233c255bc36925052ac65588cb5095a3362558d11b199a12ac66c451199b212b465a911b19e1089e2d685f30bea144484a81f5035a089c0e94aad8c3215fc8ba87ae9557046c08b8647243d2a2e314869694af404c7a3842b201d286609d8104942f117c21593dc93ff4bf46fb91728463163411849e786e21e2a4b4c4d927650d461a893628f4305bc77a411580a604523bcc62323651d162c693808e87188c7bf473386d64802396c58b236d1cae845806d007e0f4a381c62125711bfe0158e3a829b0aac0a646a38a36) (q (ReplayFast.packedGroup 6 0x184c2f987bd04ae33240798c7684af166c291841b22e614941d087c10f7e1ee4189823d08e61dec3a8877125fa074412b84ad18b9095e29183a10b0619ec31d80f304ae23c412c43738c621d9c0a880fb03250c4688d82e598d612b464641df894e31aa0bbc15302ee0544000876703be2edc63e82e5044f03cc66741df8002446c1718ba5095a2ef20c9c1931901069e64f80f319e505de0bb815100021d9c31882e3170e03cc1708b98832703cc668417782ee0544000876705c62dec07982e1171d05de30983bf0afa1d9c29191730f8211cc273877b0cf6134413281770b320dcc1d085bd0f16079c1f29087044d05de00085f30ece05443de83bf22e61efc20d86130d421dc433d85b325622ddc8dc8731051245020a9d2f7000105462f980010f7a0b8c0a88ba1095a2eb20a8c1510be600043de8b2a82a303ec0a884ad1981054605085a100020efc3b3820922c212b46b190af18dd03ee170800180022d0a071c3fb098902c61af833c800f19fc9de40018c62001c1be8631000e1d9c07d84631b4611ac234845f016212c41df80011bd615f44e789d101c6184c2fc85f31aae49642298de5065618dc2cb84ff0f061e1485487750f321ecc99f84e70b7e16f48a081e9018a1d3207dc0b10962001c3188dc1083643c44e789d1000237ac0718767077e09943098ac5029644ac68f837d1aae054407d87b30f5e495c6d18637235e379207dc57d09a211cc27284e7062603ea0a8c41b0aa2165c2478de50ed246bc3b887af1b4503ee3bd814b083616fc2de81e7018a0fac3a587490dc6110435e8227032603ec3c5842f06ee1d5c97786dd02ed02c6003863101623702003c3bf22e600043b381510c7632843b381510c76179c00381df077e160c07186130f8211cc272831325fa00ac3df87710f5e1d4400086330c5a17cc0d385950b3207440a98dc51932198446c8c9b06220fc41f48c8287e312846da43e98672471428a81f90a920fc41b5904b208a0fa494e43118b3231b20d3c7670f821dec07183bf0b06069c2df85bd018a11cc97e81e702a218ec2f3861309ca0c4c01587bf0ee21ee43a8867b09a209940e883110d661b9c11386af06e6323a113c1e7034b06940dc41a78ece054431d85e701c61efc3b887510f821dec23983bf04ca184c0e888d90b0616fc2de80c525fa079c272831300561944220874b07d6119c0d3866083a311ac9ae8660834f160c2df85bd018a4bf40f383ff09c9054600381df077e160c07186130f8211cc272831325fa00ac3b387bf0ee21ebc3bd86510cf6099432b86592132326423584291936465c0d3815103a20e842de80c507ea0fac113874b12f611021ffd29f0e2e332a113c3eb044e1d2c8d789bf08810fd632b846b04b20c46256899484b316f4062802b0d661b9c0dc422787d625141ff41d182a2001c3df8771044e07420a8c7670f7e1dc407180070f5e00046ce8ddf18260542113c76701e6038c3d7859b044e09646098cd305be2ee212ccab105be2f32113c59918220b7c65e41d18002038c30980070ece1efc3b886571932077c3d78ca102a716646368c83235e32720a8cd431b75001e0ef83bf0b06038c30987c108e6139418892fd00561d9c3df87710f721d94854867b0002099431b81d12282195c6e28429232e069c11385510b2a165c2ce89c71aa20de41f98dbb07a2123c195815302aa0544281800705120962113c6130cf60efc3b387bf0ee2038c3e084730b0618dc27286570852465c235845f22820c4c3d7877b215200042fc85f30a0213fc144832b044e16f42298d9c844f1d9c31b80e30f8242a428087bf0ee2184c1df84732282326c97e82650dfe03141d08ca083bf0efc2c180e30c261f0423984e506264bf43df87710ef642a4328867b00021d9c1328d1b177e346431b85972166450432b8be90b7e16f414481df08d6031437f41d18c6e2fca000c2270cf600040718767077e099430985f90be645cc3e087bf0f7211cc85487710eca1d0c97e87af177e34346848d19083618dc8a091b90cae326c0d3845f08a60cac27f85030aa2167c14481d1091e1bac0aa81510d71089e00080e3077e18c468f87430eee1d946e0931f02962b1203cc1490581000607183bf0c62184c25d8dc10b06121c31884bb1b8200042bb856d0b1a038c3b383bf0c260c3c03c872f0806089c2eb4079861e37042bb856d059639fc3df87710f5e363c03c8dc5213218dc6da8cd907ea1d1419c936a80f315dc2c6840300f112ee00085770b1a038c3b383bf0c26324c25d84030f3a14941878079875201e41d6479d8c6217d62568d568a4b160c243d1ed22e502c625d8766800316340718767077e184c2fd85f90bee17d42f992c50002121c2928d3922e61f043df87b921521dc43b287af1a5e1e74986836d0aa215e42d180b10c6e498a3cec14702aa0b2465e4525890e00042fd8525059212b45508ce105a205247dd4525877e121c2c186130c621d9c07180010f3a100c2c691730f821efc239877125fa139425681b3061e264c4dd80e704fa0a5429249bb9d924be40ac90b52641149607187670c26149432c44878c62121a3cecdc50e5e12846e0472f993237142c192290f821efc23987510ee24bf484c86610366179c14a93d1085d12ee2508dc4800318c400084878bee17d49628d5706fb) (ReplayFast.packedGroup 6 0x75c0ed8237210642140ee81f91bea394413f8e65016e22c461886b30a3a090a072c04f09b6137c13280e51c82075c0ed8237210a019c6fa8dfd134e385c0c481051c4d03960278e570536099426c84df051a385c072811700ce04cc0e2899a81cb09940278e570bfe136426f85f701ca03b44cd8e270a1a0714732806b09fa398435c86731b7e055467c427784ee15bc32d86cd05be1baa37fc155184d1b9e37382d3059a33ea373cac5059e2932366cbd116e60b4c50442778ade17dc2af89f104ee0b4482f8b6684ef423413b8b9a8d5f29340aa8aa08d4f3884707828d1c4918ce4e686328d470a3470b465b8abe25d22b7c21309b615bc0e78b608adf136c26f856e8c67385c1468e408bcf084c173456f83b63932027c04f0ade3a1a2d7c63f0b3e1c3a2b7c2ef0cb6157c02785670ba62d8a228c5191cc90f5631984d909b6088c3518dde84f7160c30e92ab22e509de2b8860d09b2137c2fb906f059102c631186e6809f136c13b85af0cd61364058914306d2013c17b84cc84ef16bc15684d909b602c48a1836904f61a9c10282772186013c335855f0bee417c1ea86eb1ccd0f562fb855f20be15bc2b8860d05920bc4267910f0d5d02c62d7866b0abe17dc058845107aa0ad412586ff0f610f562ff85670ade182c26d8041007e01144e083d508b2251c737897c816316bc027866b09b6137c10281d70abe385405887af0bce136c02088db138221fc36681cf12fa3924708843f1c85179e2d782ad0f5e14ec02785670abe175c20584db09be08140eb909b20fa235c4de887d12c2073c2f38e068f5f013c2b3855f0b5e175c20585710bee43e415a82e90f61013e0278b5888a3136426d8450809f013c3d7445186d2256a027c5af0cd6136c26f820503ae159c2b884d90abe17dc15a82ef05d20bc487c823920be11440668369009e450a3d8d05f009d1ebe3ce84db09be08140eb8b071c9a073c56e479d89b62d822d7c4db09b214fc10285af0ace157c17785d68f1731646828d1d01e632b23bacb6713e20b4458e476382b61d8a3b3c0d10eb3424404b472f907220f420e46ff8ace157c17a85d68dd7215c5b346e78b062f1a36ec737065d1ae626d84dd08960cfa359c4d909b630c428c8c368d5f0eb424c46a789b2136c03280630a8502c626d84dd016118ce26d86328cb7136426d935e8c6718cc29185191bc518ce26c84db1ba23762318c4db09b214fc2ff85f705fa19c41b591128c5b0d9c20a45518aa22d522f3d3610ff116ce8e08d7c8b5f0da40e6459d987e2b1407e8d828aa72ae4561851f157d15466e28d6c8a2b0d9c86d45119b8a2d5225ccfe520a612e482645038aba4b4a25dcdc51299128e1b280f4890f4754345441f8b0e185428f925b224d107629d853d00d90ffe7f2816f02ca3d8c8fc8fce82a317cc2fc815087e310741ff88f9008a00fc1f8847711e6107c24388e6883f18a41e984bd083d0fc6029805707e2122220fc6970aba49f21f8c90911d60fc420f88e687e30fc420e83ff11f2011401f845f07a6396422184bd120a23848a9923511fd107e48a8909008a00fc02a805707d249345588547120a147c79083c3209110761ff88f908be243c20e84771212185448a83e9249a2ac460d8904883b00fc02283ff11f2107c221841d11cd121e25488f488870fcc1e9441f922a243c20f890511c2014402b844311ce10441f08045007e11ae78c84538786410a221c3e91562107c482845f0f8e242421ac6151835107e1ff88f9122a00fc0228e5911ce493420ec4af11e50ffe47a8045007e0ffc470849f122a239c2d8837907b50ffe022803f07fe0f4c24f88e687ff0e14258805300a2015c20b891525d212321fac5a7008a00fc1bc90c487e318dc48a8ab107d316ac324935487cb43fc7f343bf86ba0d9c1e8437d85a6466c9b68272836b00cc8fd41518082011422e412f927624e4012408d8c064272045c0fd02a21f0c36d817b011602340bc87bf0ea21f04239861f0b0e0c545e3877922ca10d40f58357036a107420f812f0f610dde3118f4c86e7094c95342239b6e37a41118d4d223612ac6cc4223895a36da10ec2230aa608720ccc59f03310c4e33e841b0c4e4eea188c11121cd0a2e31f852a84b3106c2d7404789b6193419c85ad26e2184428a921f008d095e166814f22f1089e26893a6843f082415f41cd89b613642a241999be2073c4d5821e82ef07fc0e141518b0e455a07dc001006600c414140f7a1ee128a000c0fb0956073427d83bf0ece054407d8463044e33340bb867b0002066420c863909a218cc30980f70f7e1d643b887a324ae095c633906118bd03de07b822684af18e432d86570516110a113c6310be600040cc8256839b066400086310be6073411382578f7a34da113c76701f618e4309815108c60efc28d86570f5a1a9c8de41cd8f7a34ca0ccc4af01f505de00091611a15054e1bc819881f703ec0a880010ece18c41708153062203cc58d4153800203ec8b085f30f7a0b84926817702a21d9c1df86130b06054c11380f30412095c0e68bb118c9095e0a88767044e03cc1df81770b06184c8ad8a2a844f0efc3b3815102ee03ec000924d05c245840a986130a2207349f18c4882a7319c07993e3156103ee0a981510ece03ec12b822718f9095e3b38151077e0dcc0bb800104ca))) (q (ReplayFast.packedGroup 6 0x3b1c0198ff1009e024c3798059001a017402f83b10e5a48f42a481d3049a105c8199001201640a41c480048763016c02e82b684df057c02d803300ba09941d8826f09763fc413682b7203112ee1d882650fdd09be1d8826502be016c018805d04de3d3a1d8c15f0c52417c34d8593009e12520afc2db02bd0e0e379800d00ba074c9944199841206620afc2cb1072013c3798059006200bc0058009001a0174170815f0c52190c3e782e905d60bb405381570cde074c28b8383108222741d8888487070e0c40543b1832a05247d08f9d04323e6a1c1c2530cfe20e437991610f0d057e3e7883905c2202c0af88ab05ef2244079888082bf057c027805b00be12344c5804f097600c44a580fd0437119c7af415f90720b84018802f00160024019814f02be086c7d58f331d6609b40b78fb505ee3ea210dc04f00b6017c24688ab113a22442338fca840f1bcc10487fc809f1a043798009001e086c95d83b109a218c42c586a7009e21f449488211326161433e86b90d6a250c1c185a10a1a0f743c882070b8e20f2286d26d0a191ae610d86a70c62016c02c872e8a1b1bcc02c8009001e00d402f80ab12860cf42868f0d076e3c2a353c21b25d218c641c821b0126017402f91610a86190c88a86290d421574174905e8763086c049805b00b2017402f90df0c8626043de84ad1261086e049821b134a017402d805900be024c86f82e10d71086e37987fd043620ca1c3c55d0d41086e40b8839043649441c38315101d0e1e02c821b0de60174396824d00be024c2a483870de60164004800d006a017488d80ab22c207543579003201a0864787438780be016c244838708c6206a1c3c05d00be024c2a4803520764584357421b89a2024c3408009001e017402f83b1070a161418a84410436162c2d283870cfa0dc43dd86490a8a1ad42e985d10c620e0c1ee85c70a360e2c103873d12650e1e43f87ea84370c542c283850de60164018802f0012003401a805d00be1524353911b015610448b081d50d5e1d0c7ab8e6b1d963c3c81c90030eee1bec393838704364aba357c5230a3626ca353c05d00be152418a805b006200d424486310a461bec42b896e8c630c543af43b18126016c02e805f0fc215241d884890c621a9c4448897092241421d8c05d00be024c2a486f300b200c4004864b223602ac35083b1124e1c5448b852301423b721d8c56b0aba00bc01a8491076118c602e805f01261f842a480310c6225bc3f4891d0a4603f42488f608c6318e402f805b0912002c00482e102be18c433f86ae8fc31fe492687e11112248448e82e10cfa18e42aa88de90ff252c02d8031006a017c926889b0912259407e885788c63d4a41ec5d30b4a20e2415c58b0b4a174a410c929062a25823fcc4911cbd1c5638a891a8fe705a47d747ef80b60174137c7ef056e09ba3f7c031006609a41358f4284df00c40198fef04de3d2a3efc51707411ec607e93268f5f00c401982cb1ce22bb23cec6f3001a24e44b78c8913651d8e12886728e4f1fbc07e88a48e2b1f8407e88888e1f18ac37e46ff906a024c41346fd806600d42c884f88df7229c07e87f28df3162c54546e982ca058c74e46e58a2e4722366c82f1c9e20aa35cc951119203cc47e46b385a61f3a357c821101615543e746a79142148c45346a3807244f2339c4d121b9196e0c58ee08c673a5c79b81651e5918c602d800b023200c401788b911de118c0888f251d423db40b487de8a17234c079890c86b3231444d829b13150d4623b84c88377188c28540938c5e2ffa002c0bd03761ba437187270d7e0d44002809286470d64191460d80c6019c37d80968bef478c000908e8a23144453c45718be61a822b7c63f0df9149652185f3149a1ef42568a3c8a3b1eec524450d87860ef481a44fd82760682180c301065d039606580e489bb0d4c1f590e308d9136e21f804888b3081484d44518986090a220c5ff0ace1a8402743d5883210ca13bc61d0a49090e0a181a0848301a408341c58082011422c41b981a60e7c04e413381920682082c585248d0396117914e81bb0a9437281b88183146c28c8222809f2c1c06082eb0ae2159c08280dd020a04cc16f85710ace041487c80e50182013c30685f705ba0a0c4e681c5039b1abc0a48b1c826704cc02785ff0ace13642af84df0bee05dc33785d312d1037611c80dd02663a1a0e2c1c5046e1a9a0e2c03109be137403e80e7004904ce02785ff0abe17dc28b86050cde0f52082c56f15b9039606082db01ca013c72e40e581820b5c57b829b09be13640e3804f0bfe17dc173908d16ca27c4338814923c61d8a06ec4db09be07e40eb40c18ade1e7413b80c10c1a15c4164804f1cae037414d85ff09b6137c2fb82df03b62f3c3388e410dea1a8a06ec04f01ba0b7c5b940dd8c1a395c26d85f704fe0a0484286328183013c30685f7020a385c06089cd0501030607281051c2e2dcc5f881c51ca203740608e31026a045c07686ff1c4d03760278e5701ca2dcc0828e17038a39440f68bf101ba1be412040dd809e395c5b981c51ca207b44e68e0b025222d445884d90e2a1b1c0998441055239941a1864f01e60734081806701ba045a0e2c4d91862013c17982470c62114461d4133916230c428e8440820b03940278e570c1a136426d84df0bee00e414681231c82) (q (ReplayFast.packedGroup 6 0x4f4a27bc61f22b513c6303803489db188c61744eb8b0a30521a2c6150e610a8e31382a2825f03840974301868a0c0219ac42306691396000918484ff000413f428180020a02271c6230aad114e33f92fe85b30b6c16c44298cf61c0a143c58d050d103e2c68b6a878b187c2ac43b18c7e43421c1c00126010d6695484ea8657193461542a384a64f2a14fc67d0aa90a1630d92428507186c791426f8cfa16e210fc40923fd086e002836b0406370a10cc2df02ad085e1689120842b0b449f642078292087a0eacf9703123c7a0dfc17f1dd1057e0be8f9682bb267c4cb849f128d04be0b58dfa81f7000414140ab800a41f2054c3c9015a02a420a840f00fe16a49614093800a2ada02fc6ab09150176094826d0545016e083802100c601ac0df92cf2679013e30a861f1ac900d609f85f6806718e4232925680633d3c0b78ec6805f1c8c869876d0f8a123c2a6868e801f0014036815d040619ba006c5890a6a4b52005c005008237ca004c61f227e4c32002c009000a093c07d800105d20a12002c805001600c401a8004801700c400580051cfe1ee4209800f0f7e1dc4017829500ba1bcc00681d30c3a37c431d804f0cb1003e00786f310e237c44674031806200148b9800a806339dc45c800f120e18ec379884d122600bc14a805d001a074c002800b0c3a160c268867b0f821efc23990a90ee21e8c97d8ab12652145c272865d085223a2017c009001e0014005861d0b0639dc3798031006609f4165802f1226213445c89070d161f0485492fb00b34584558402f801200cc018827d059600140058207005d003e00782070066002401882ad04fa0b2c2fe824f001e0014005802f8c3a160c348400f80ba1bcc006800903a60014005861d0b0639dc00080310066244c42688b90c860ab4337827d0a2e0b2c00789031c9e2ac493a89b0801f39dc489800b09c2017402f85b722c2150a005ce771016002c00280090002209c37e8805101e003c419802f006b0b443e7402f9be2433482e400f8012201412a8033006a000427b85171cee001433d86f30f5e14b43c3400b8de61ff2002c0051069002641c800505c2003c00489c90a162572004c00b00ba016c41c800f056e085c170800900b21bcc10d80ab02be00bc4729159120d00be097857f001648bc0af400b80ba016c41c800f056e057c10b82510016045c170812f00120164379821b0156001443b887116de21342bf829b059e457c78381891f0d003e0af821704a220e402d800b022e0b84097800900b21bcc10d80ab005e001402f800f082a024c43b885510ca2134310857f07c60b3c7c9915f03123c62049c21b001e057c10b825110720b84097800501262504253899c8127086c0af857f0126239425388f68127188410a400f842e20e402d800b022e0b8409791610126086410d805f001e0cf40ea802f0de6017442a885110d6217c387832d022221a42a18f8e8433086c02f800f067a057c12881d5000a08645588955124a26dc4b5867f2376106438786410e3e19cc4d0421980120164379821b0156001410c894112f2028419681111dcd08660e7863f0b36057c128821b0cf6188425d88e511d223bc20c9072842f20e4170812f02be001437988d3108a12ec45c412f805e0034004800b0436003c09784ad130d085616793ce83ab086c40986f3005e075443783e100b2017c10d8385082220e40079161067a114c379800900b2086c0558f1883ab00bc002882f106a16040af867b0c421a241f085810b420dbc02c805f005e086c1c284111072002437980ab001a01743e087b90e8e1dec2e185bd0a2e085c1e28df906562b6414f821503aa3bfa10bc3e10b021bcc006805d042e086456c81d31c8d086e41c86f30436057c00288770c420d6210dc26f0762057c002821b0f8e272210dc7c70afe086a137c2e1000a09bc88d89790956263a137c3b10afe057c30d86f300b6016402e805f09c609441c1826f10990e0e2bf84e30536186c984922f07062402271c6f3108a48bc45c44bb8afe48ba1d8c02f0f8e088c00289c30de621bc1da815f1196094414d863b05c2240c16791bb0a561c7c386879c870719243de43598de60b8488d8845109a217c43182f78c821084333426f859e457c0a484ec843748bc170890682bf057c379884111660164004800d00ba1ef4055888d22c2075445280a11102073c780415f805e229c37988411166003402e805f0c92190c0ea88a51156151c87e88808127190c3de805f001e458419e805b001611dc937402f90720b84017404f8de621f428b851b265221aa017c02f000a0b72017c02f1002001402788350f5e39dc405404f900a001441a825100ba1bcc00681d31c9e00d42ba80330b6e19ec41c87fd0d9a209c17081cf0f0e3fa42718ffc805f20cc400805d00b620e415b800b0012493408c8159005e013c14d83590956230a027c0090de601640538f851e0a06247d8402f800a1acc41a400582be00c401980051ce209bc400400584de013c02d803100be0014017889d1156123410d8890805f001441c80930d0e00c402e805f0e5a152441986ff07061abc7b24005800a013c5514005800a09bc027805b00b200bc02e805f113a22ac246889108ce3b4c0ba84f0800b09bc0af8839006200cc002827d11560b8417b8884800b057c01a9023005e) (ReplayFast.packedGroup 6 0x169c1bd4199816e1384830819880470084011826283334aec974817b9a8212845a940f781ee36aa05bc6fd24d20b2c396817b03322bac57f80b70f01066637e817b04121c2435d85350e0e49a4165814f057e02dc583417b8d761c242c585350c0a1bf43968ac715922b4c1b980b78dfa1aec29a87070b16181405b820915b902de39090a921461aec29a87070b16181437e9269097605ec165872d0b6e2bdc5b0883b15ba18fc2cf81cf051606644d882250a0a0a5c14c80b706960912384c6bb0a6a1c1c4f846fd8e1214d435d926905ae1cb437e92e917e11bf693482d70dfa2be2386cc4b0942312237ec7090a2e1bf493482d709762ac458882510c4619f420d856f15960b8c58e4709a4d20b5c58e8707a4d20bac4154703988209445f246ff846a0f242bc46fda4d20b5c58646fb84a64c1a115c44104551aee35d8b5e8db309740e146d788be10d2348c19f033a1a4420e847f0986176a348c19f033a1a4420e840924e51b360e7859f0412095488487928d7745845ad82e1162a2d341718ad70412167c58181cf04aa46d4390871f2146439411290cb01422d1c88d8b308cdb110430844ff8046007c21344398c721e143b891b909fe10e432b42d983860aac659428585b20a141708af68c4312845ac428585ae41fc14244318aa21284647428585c22d4c14282e116850a1621882d7050a18a488e82e10c3b106c59489f106e203f40a584ed220e123a218c2e116bd0a161708b5f16ca2d4c268867d0c3a2d642188b29168627c420d80fd09da1d3c1428b068c3b0b8458382e116a619f45af84d10c3a2d8c29185b908362d0a30ec2e116be18ec12884b116a619f45a1841b19320ddc594849f20c22cd22f7c67d215514de03491888a5b07fc10280fa860f0d9418383248a2b09fc12e81d28a1b1364315861089d71914296862b0cdd12ee934858b09750af62f782bc897719142978e1305ea4452243c74f0e02189c07e82a3248210ba218c2d70e390df69a18f78842f053c10b432d8b4e0a562c585d084f7162c2eb42738cfa279a10fc027005600b40148f411d260e8c79e42079ffe40ba0bdc17b040e0b5410f82e1139d087e01580290f9a1ffc310880304a20df2103c82902f60b2c10f87f51216273c171820710e9087e40487c909a600ac016827b104a20dc171864309e61fec416857f0d1e1ef43e088110a1a207a0bdc2cb05b60b5c10f8899111e1f5c0bd8882843f207c40a802d005600a420d862708661d5c384827304a6094445b417b804e00a40a7861d0d9a05ea10ac82909d61b5c36c8215135218ac4e787c705c6190c49f8875043e468c3368671115e145c14a86ff11a1087e23b84af12ed085636c86d7043e085441b882908821a0c3e382e30c86121c315866d0cde117c23f8477055a46341a08703065a21741708706865b00a4218892b10b222fc19681cf1e8910c631e867b09a600b4014861f083210c43a786bb097622f4128888a897700a41968f5a890f1f1c243892f095e259a10ac21f042a26b43e386fa890f0b8c43391a5113e0b8425d88fa842b121c28b8829042a21ec4af861f132214543a990a90a6d085610a874f12be187c28a8990842b104c46a82df122208543fb453793622352243c5370c5620a422087c70dfa0d0432182e30f8e1a0c31585170afe0b84243870d10ba12bc429470d8afe1c34387832d11c624ac27b87e28e1f23b44a484f70fcd1c362208035005600b40148f3f09de3d42383c895097623b2381c0eb2621121e170864305c61f1c8d18671052a121c38188bd0dfe222a243c029108620fc425862104a20b3c2434703895e230444a86ff84a2467a37ec6430f8e1a0c37f421f906e1f1c10f86fb0a6a1bf237fc477271e41dc55546fd8f8e24dc25689848df724bc256897e843f20a410f89a3129e4934170896712fe23ec463863d0a15087e32182e30f8e20a4315866d0cde120423f847723220acc8c683410df615d42c485a5043e174237dc93710da319c729896c8de70a5433a46d98db225cc4e5911b127a12b44c446d98956262236bc4eb10621b5c4c689cf0f8e12b449f46d7805600b413d44eb9062207c27586d70c521b6437993e510491bce0138029113e1f5c447907f05960b5c8e5814f11051b6640a8371004e00b431385150ea61d3c3a08765071a15ec82f87cd05ae4cec40446d7a57600ac014891f124641fc9f282cb05ae221c48c88dd04a61b5a275c02700561b6440f84eb10291b6695d880c8daf106c313934f0e0e09ca366c6d908361d449a7461d8bc617840138029029e05ec35b86d68a2b106c9a744e98b0639fc6fb84e8840f009c01481490fba081a274c02b005a18742744005800a145220ec005083913ce00284f28bb700142ed46b9800a1caa35ac00523610cde00283368d67001487646af800a2d72355c005258d1a9e00292d8810b00140424691800a49c2344c0052161196600288608c6300146e1460b800a43622fec005217117de002908a804b0014012406d800a01b226dc68502b5049609284da8b8f277425689e28b734bc414287aa8ab31a0c9d0455788ee13122aac60b0c02181c2fc92808a9b00141b390d48a93188c61c452b8c4630ca16cd3e505b10866073821884b319f412c405f8286017a046c60f011903de25880f68a1b19f461a450b8c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x137e0c08f688107020c01241c78a0a071c26f86108eaf3fb40f5901c8ea73f5478181831f051d1e7ea817d1f05188e01f86228e7f062476d434b8e7e413c1a590428e7f0d541a390488e7b3c640c18f92818f00fc063806c88a7190422945618ac215cc1d747319f8e3f840be8f92841b083488182388e57151c1f4806c87370e6c77e4727806e3b9a391c0df0225049601c81248e373e640c18f20882f033420b4715868638e2387c4ab15a11c261ae844b0272122a383c14325111c0675c816d1f451bf67fd81e120111ade31981730e351a866918c5b1a4e4edc5d0465b82d605b474846339c1a18ca2c7c58f031a196a2c7ceed031e3d9a2add04d1dae0e2481e451d877a0edc78a44ff8fe63afa275c0f314c5136653589b113ed097670d87a283b7096c526825b04ba28f40ed84a71489097630187bc83b7096c30181db0f7a28f20edc1db05c627d20edc25b0c0614748b086030d4215742db825b14422ac40e7821304ba076c1da825f0bf612bc520808d234a292c21990068977073c1a244338a7e0d7c8509278883327dc4fd84a913f9105e1b084168127050406b8092800b00fc00243d586ae07c432a876085d313bc84b4263a43e499a0e1c143090903de633829b0445008e03393c2800f10cc13181c307aa18a417182e905b60b2c00392bb004602de4f080798956278a011c64300462bac5698b4b04a603f41048078804702dc2558ae8800f008c219826303860f542ad8643222a145c314867108be0ba416d80072272458435d80f70832106c0dd4419968a2c8420c81ba800f18a400382e904c6190c2ad8671222a4534242916103ed10ce13181c307aa156c32182db0c5219c48a682e305d20b2c2198067090a44e425d89de8867098c219913089772b9c1298b1f159e2ce410484bb0d6d10ce2ad862904c6190c17481c307aa445428b914d05c60b2c00385ab0b62150c59b84332272008a219c433094a2eba219c4331be21c8485489b11ad2129c6914433894a31c21eac26303860ba416b8b0f162212a43e38b0a8047163c26c855b04c6190c8a682e903860b6c16b86290d02008c308916b09fe48da131c26303860b5c58e42638c521c0489c86fd04a619fc5a189f101fa189c131855b05d22d2459484190b0213ac35d84d1062a0f5421986350ea64454239906489d710643149139165219fc2758b6116a64cb43b4933a8e030ba412246fd83860b6c57b4263800e2d8a0ebc01b04c506be0d781d6821f043c7aa817d03063bba37ccfc7096e3ea2379c441243d1ade0a792e7270d188e065806c86533cec799817d1e4d09161228d93095636aa174c3290c8e070c31482e90ce211dc59d8b432236129c59542638032098a30ec04303f201b22f8c4a117cd15be2538cb080f306540a4889300f10ca632381c3059618a4194856f0be2187405b8b4b16a6446c2538b2e8c3b070c16b8b1d22362c2c2568b108be3191c0e186290be115be32381c30c5215bc2f8c477249515be4f289f1223613d625389dc890f09442b740b784a6106c0a786b7090d008e01184f5064202da2adc2e903850ca60e182db15d62bdc88d84ad15c90c8e191939d0651070e0e1862920be15748988b5287ab10649a383d48387070c83f86bb0ab618a488e861d1685156e314905f0aba44c20e1c5f1038618a482f857b20fe001c35d8aeb15e213441b8828515c22bdc33e82e3158e2b7c104859b04aa156c8da41c98392491415986748be318a482f855d223a44c4594455f8c4641b498f45058356071a271c59b0b32165c5d144bb8842106c59b43df819a453c16f815a86f70ff41fc806c86ef188c3138c3085b30f9c1ef8a6c84832a9c52a83e114d1070e156862920be157c83f869b000e1a041b782d90502070c8d3867502ee07fc2a1801f04810b66301825d02ee44520e1c36f1c6a00d409f801f0c8e070c16c806b097e12121b7c2ad247609f401a91a0857f0c543b587690e821d448e6817509d90aee032806b04990a66588814b13b10a2e7d78fc704b316ec7e84245894a12846c74199896e12d482540b7835613e2003c28b000e02dc26886fd0cfe49a4165872d0b1612ec31481990b0a0914129862504b2277c40c8b3d15fa2ce431f837106e6053c38f89530f462b3c2109359048e42ec59b853d0a764e2c359864720ee19da12cc62504a61614268867f053227a44f187d113ae18fc20d83710d2209641bb85f10e7e1d5450b84ec85330a6420992f285331ddc38087430546145c379424595ce2bac4ea8aef15be188c20d933b029e095431f92ea8333066405b86fd0e5a12ec07bc4d10cfe2b8c57d89db16462c7c59082530c4a18fc20d884906e5001e14c80f70a2e162c39680b70332091426886fd15c62b942c28ae70e86138c3bb8007158d0a6615d82990e4211cc07b8517016e06641718b290e862d0a15dc2990e420afc3c184bb0dfa02dc0cc824501ee145c15d8b23159a26c457d42bb88e619fc2c2874316562b3c59e836f04124d1214cc6fd04a6066437c92690596162c14c82ba857f02dc37e8253048a066493482cb0b16418c15d92f30a9e0c644ed89df09c6277214cc49525e612f485d831881ef03dc175926881ef49a437c82e9222a191c38382450bb212f487b80f68517066424a86f8848b1be412284bd03321252122c58b24d2) (q (ReplayFast.packedGroup 6 0x2aec06c41dba3be021a06cc72708fe12c43fc866f0696205406c862b03b60c940ee82b288233c7c0c78f9687c31474235432986ce130c90241db8a3a1d340cdc0b9018a3c0a08fd20701a6132a043d19103b6021c8b082e308b6019408f80ad014e16c43989132823f047c043845b097e080a08fc1db05c6021c22d84850822458426583f30cbe1c9c96f811f266612c42db8547271a0f842dd8e9f03860ca40f8873d033512160a191c70e361222208c4cb07e6447a1f0c029004e3a720edd19103b50ca6294852115690b660c087f483b7458404382e303b60b642db832901e205141fe83e1229e057a1f0c08703b6458417182d904050ca68b0808705c6076c18cc7bd0bfe16c4341875f00ca1f82186d2070f550b662d891c70ebe0324053801d07022db20edc08703b616dc161c2e30f9e01941264203a21a163a0edd16105c6021c2db845b00ca151c05681db040603c42134203a5be4d9426541db810e071e22d85b722c2151c8e3881883873df40c78efa83571bfc3d2416f8f021f5a0a2c3670915046605e80bf202100c60188fdc81e30d9c25e848a81b705bc3f140af9c3a1ba44068f32810f02bc156808681b33e4c0c78f18810f44c42ae80af0002036482f86430ace0b642b5856d0f8e4584171865f0b6e0a0413e866f0c1e06ac12f81ff0a2e0dac2a184ef02320c343c880f105fa08ec0118203100201440128087028e104412784e303b60c64161872121521dec4f480db0b821e6c1f08a5281e31f1c32180af000219bc06c827d06d607fc27281c3097e067c32c815b0fee1f9206cc6432262159c057800105b21f1c2db80d90c520b840ad83290b8d036e26c8a2481b30b840ad919105da001c3e382e31036126c3ea40af8f8e02bc11782e10b6e44c406c811901e218a40ad858e815f16dc3e3913101b204641b186290c5a0bf40a284850cd60b8407882e30c861a0c0e3840501b61f8c05784de838f0d8c0a281c68c5b0b841d6c00705b904662b5855d10120eb425e8e1f0c5903c632186830272046401080f101de1fb2314c56b0aba18a470f87070d6d18a625f84c3240510462088e8b1ded00261b8800888234e24206c17302e23a72120c4bd0819036688687c70b6e104431488051006090423f80d90932132a120c805082218a43e385b7081a124c32d87f3048246443e44803900a104433286290f8e0b8c401919110371264265911f021d200e2db840d10052016208866505e620121e1c3c31e2d20163e3907b100a206625f87ea8823001c20847f5830a3dca3e6c7cd02ca058c74a441189321fd4240847f2262159c3e386430d0616dc20891310fea12042b382e30f8e190c34191db103110462658411019a48840874819a44207523fbcfcf1ec605a476b47f5a262157417187c71c3e1fdc82f849b0fe91fde3fb87d58f8e46443ea47f5a3224784056810e8fab16dc20682ed1fca1fd43ea47539dc63f7238dc363075516ee38d8fe682df1fec0b787f8884f1f8c38d87530b76109a3f6c50d26291cf605a80bb1d19109e39e8fe08567005c32c41c7a52219a415980ab217e005c21381c725411f963f284ad0fd9074e0d681d2902f058c0b88fba902b04840948f868fcf125c3f545058fc60a2c3f381630a09203e24b832686530ca44078e18902705a40b58ec690233cc40ba8eb0901f0ca40b1880d82de3aca405cf991f0616ec7c948098aba4f52402c1c3000e0dac401c4930fd52006171824c83ab07547e7422f845e1eda3ffcfe52062059c7e747fd81a2003a398c01d15b506fe3f1828b02fa1cc40df85bb1f311fee75f8ed90b763b3a3fcc7f91e8d122e29b848a8ff33d942dd8f5c8fdf482c3f5d04d202a16ec82b458f8b1e1fac3f747f7800e126a3fac2410cb647d408747f39fbe3e9479c8ebb02d209023f7cef103063dca3f5c17f02fa3baa3a3c0cb001d057e0af8fe48a0b3d1c2dd8f64837f1d1c7d7415f82be3f3a087c505021e06fc7aa465b8cb63f923f4cf631fca058c7e747e785161f8c0b18f5c8a6714cc03647e3a1123f5213ac27522cd1eae2d886830ebe1e940538563003a0efc56d87aa8fc31e940538563003a2db23e4cfc502fa3e4204dd21d0b620f5c81f838101351ebe76a816d205d06be3d781af1d8a05947dc41af82ce1f2207dd085035e03ea3eec0391f191b6614086d904f91f5e7bd818b1f4d1f560c28f908f0716c41df87828e4f00e439347cf80d61f3a032c06500c212222a3c36b0a8e1f3e03384888a0b043c7b744df8f0214140c284de8d6f18b41d6465ba1023cbc0b28e98856f051415b46338d6e18cc32d8ea71e511f36754816f1e55080e10186228f9305cc75747af9fb63aec0b68fa48f5716c49138b70844308842e147a3a18202623d0c7a30f423ce23d1cef902e605c474c47a18f423aea330c5230a3e343a18bc5b7062d0b663418139244109062db824105b20f8c52743178faa0c5a32fc35d0681177632f85dd0cc11e7606d90908f2715f430b923324ad184664883e318d5071e0e390930a19075e0eb86108f2315fc59343a597ea0e946e7478780364efa3b6d13b06d61db2393c03d0e4d1e0e19f8b708f0306040c28f708a0b16ec282475f87a60d743af47578eae07a40f88ff48a0b0604282476d8a8e14fc0ff93768ebf16c41eb83d306fe0cfa282c1851ed5) (ReplayFast.packedGroup 6 0x36e06d867082d30a6c0b4448f8bd617942f681d9091d10e61298438882735542ea8d28857b1d9420982bc8a7332dc2548cda84cf1dc430d857d0a46099c339443981fa4eba0a9c7450f6a054a15ec2bd26810a269a68289087114d630186708a5340b421e8f8a8a43094c30d81d98cfe07621c9c421270d05a63e6816880f7027404b80d3242e0e4c2c6807b0751058e7a78fdd02c63eea28ec13f2671143e168857f0d2505a679a8eb502d23e7a0b8c17120610efe2d3821509fe0efc2ed44ff8ac615ac2e844f58ad215cc1eb44ef80020a04301866e874f0e9c68944e38ff2138c3fd446783c607b47fc4415882a119c53d4415a7ae35fa0fec1fd038101a60348061082913a66638465197d06660cc84e8896f07b437b4199833212da274c1991fc5136625a8fa8896f12cc7f0439193ca2d5c1688b1285631a742c982b081a7034c96e91710721126e8298f97087e411a0b8cfe502e23d8a203d399162d0c1e1838222878b1b9c5f882d1187d0eb68c78a1b157a0b3c52442b18576482206dc2b101b50df67f284b520a50c1e6808d7c82c3058456142758ac615ac2eb4161950a29340798a388153033405440838f0e0584076808284830d1c1a6903684730dac1b385d8828f16340a34077800e01dc24b8e828123446c0484215807e01141e9420da08e48ac802415d829e0df203bc2eb00ed051e1d985d681b70abc036408b81421b3203bc0770c8e1eec03b911b01b6022c6b584a71a49022e045807705c2036c17182cb016233946d38bc301f708241e240b1a23612842538d34812334f42568da6811701dc003864701b61eec88d8dc7094e353a03bc64709b2035401a800708f60b2c03b82d516ce024424d80b10bb24b7407d9379168627c45948af710761aec04581471d6d03ee06a862b0b1209d4704824081632d0c29a8517096d02465a184d91d56163403b864701aa00d404880b10bb2181416a847d2232447c5ac8af7166a03f40ca8edb01422b72058c4d908fa1cbc26c8077000e14d42c680d5080e175c4078307058a43ea048ceab042901de003864709b2035401a847d08f613a41d689f102ba126c5a1864700020ab433785350a5e14f428b80d5059602c427a84ef01f616a404885650b9208e4176921d00ee196a048c5a926d242ec10691190122196a058ccad016233ba0aec2cb08fa136432384e9075a0004156866f0a6a14bc28b858d02ba258c6bb8d75083a39fc20387c1217642a45da89b118e9057623e84d909d20eb40ae89f089eb052427a415d9d56191c00082ad0cde14d458e84ff02ba107227fc58d080e42ec27f84f515b913fe0a78b5289eb187c89184f18b061aea277cb9f01622f2a274c00716cd137e8ef8ed689b3036c5b144b7965202c435d4275801a18ac2ba827522d9122e26b86968697007498a8326861b00fc3a341d7861a3b9206dc2eb08820bb406d41c389fe3d1a06dd18301b6122c26c4077812201dc048807d0f39024626d809081b7460c06d83670696122c94d81c30919036e06d84950695036e26f834b01b61134223848b16d2125c16d82d70d021a540eb809681b7137c226848b0e1204e49c883b30a1e1dcc4e68b69048616dc3f180db0a2212dc2a9904e89c705a414544df8916202c5b48243030a1f8a245c34b000e125a1a5ce830696122c26f836b2531137e8c1834b0916136697181c3827206fa08fc11f0385122e3f5834b06ce12340a18139230606fa242c0ed23b111ae7f281851f2d0d2e1768007069611f432387e70cca3a149ef918302bd117627a8a69095a2a5a02ec1e900b9109e0909218883f048439141538b4e054a1bfc60109e10cd61bf8334811713a404541d18c32074206ec1e901b90f0e2cb841e866f193419b434b88fa0f0c1a544119c6e060471743c3a2320f7c1c3cfe503023f3a1a5c47d2232460c11a43299fa63e040c18f00861b06140c38ee8806f00f401b8f1285b300f43ee42c38ad215cc1ed42b38d1e187c8bd42418c5614e433742359f9e3f940bf8f1e845345ac945845c842b2aa4539849f1541080e1b586630911021e3308086838f4b343d04127824e3d220dfc2d91f52062c7be41459fca3b5c0b28fce810f3454688405f80be16dc04382c280bf021c02f813f25b616dc8b08547028a44b493f81be828b021c0e340f18d361a742f9838681b30f0c82040cf855a0bf2043c05f2262159c32186830069017e8c88087019e036407883a7072a080c55d805f259a163a06cc087262e03c2067c05f01b2051412080ce828b036404380f100be16dc0a280d1045e47dc2c74145828a4b7426541458f7a17fc8b0814505c60c32101c2292565047e0c381851dd503c602f80870b6e036408f80f10d06080c8fa807515761ef411a85ff242e475a101d1610b6e151c213411f81b2085419482b3065216c410a8367010e036402f811f22c248741014329810e47d4208424184820ace1f9845a8483132c22d40f1873e03c210ac0d900be45842db84cb0fdd080e3cf809883b70e7c12040d98f8e033e04391f50406017e17985b7019e45842a391c71032017a067c1db226215ac2ae85b7010e1f1c19480cf0286068425f847f0752036404b8759003a14e498a40d983b6050c04380cf034216dc3e38329226215ac25f864305e215741d491610c9e08541c2865f05c6))) (q (ReplayFast.packedGroup 6 0x18b459f8b41161a0944166861b230e123c2298721166e42a4171911b095a458435041f783ee0f7e5848b1f000e089e57d80f3164907de171814b044e4c7c3b790d30ed60f7c633858115f22b242cd81f687bf089c8db84d702964c7c3b790d3000e4f9438786bb214e157c58c8463161d089e1718afd02960dc433e8b3f161a2b3c2cd93e5214e082435d82270e410f0e142800a873f094c07e88a2853f002c24884cd050a27c414f838f800e1e2a14fc007053e0db62b28d66853f056c003814b05ee4b742a982db23d62d0c20d931f0ed21d443828b1d15ee0a7c07e856685ef001c5b242898dce058a0fbc209236a17b4139400b80161334027838f03ee0fec974924d22c20b8c19e828914e20d12144c61508320a2405084af150e2a3451486cd14810a2617b8a6683ef0e3c1cf804f001613340df81f705c606fc1449161067a0db41ef84ad144a13ac51e436d93f227d407989f2867b281453780a107d90a268b083dd07f216c41f983fd223604740108019067e029c144836d07b50a2619e828907be12ac5498a8f14a60f0c546433d9582088c55a8a4b140a2a4454e87450b36134c0aa8209084217ba0fbd1610d06190c3e381f70932101420080ab067a1e3a144ca07140627ec500828913e50fb655a8a35149628143668a9c87bf2a6454d8a2b09762a7a19ec33d0f3600848a3439f871e056a1ceca91145229d40798a40871f0b8400541f78aaa497408d93c90cea14340fb404f809e133400582e3223e1264200839f22c20b840ad838f0c96151c9c7438f87da163a027c00b099a446c1f983de8017013c0058dc08417453c08f40db81e62c1a027c4cd0a4e002c55084cd00161c8c24c838f073a0e7c06d8397009e36ec6138dbf1ace1db43a3404f87e60f740278dbb1a7236fc2bf859924621f043bd85bd0a2e148c3ac40db9542101420080db0c220fcc057820b02b51c8e266849907e64ad21efc72309060f7c08f47238e4606fa2fac2c705f9002e00584cd09320fcc220c4ad14e5002e266849907e6002c2fa43a788820e9a1bac44106e901ee220807a81a7110406940838882020a0d5c44103551e4622093688dff110437f42638882098a1b7c44106dd1d8e220931a815311040544559888215621bfc44106fd00d622080348e5f110455546b588821ad2227c441089d15e622092228a6311049124507888243ea206c4410f4903ae22080ea855711042bc400b899a12641cf8403080210141f9800b02b60846057820f939a06fa005c39f073a0e3c00540db8c8e036a005d2b50416002c10786e90fb21032107c7910f7e1c143b184ad0e5e3552005c2df0016447c08f400b939a1394155800a8417110434280ab0c8e19d4874878f0f36141c2988579022a082c10782108f37416c8824793895a35523c8c68d247235e23c3cb8b174e2ddc0798ba08653073c19447818b1a49b23b6c7bf0e0a47446474763895a34a23acd1ab1b611d1e918922d0c3e30223a2c57f0b0e296a0d3c1a704451cf66dd84ab1b39139616a84e485ef299451282f714791cc60a58f7719bd0d166c684af1a6d03e607c89d88513185491887bf0ee219ec2cb851f05120d12391d27f0e45171e54a84ab154108be117858e8a0b171c282472f98da4744602472798d6300c14d8d528e471c8c05745358bf614d2391d1d70b1e046c3e5811c8cc30fcc3304383a7920e0a02dc06700b504961a48124838f071c3ff471b8c5e1db215fc585057d1c2634c853e86cf0d9c25e920880ef11dc03b470183fe09fa37ec01300a6041a1d3c0d1074e0272274cc9909d105ce2d2817287db49fc05743b987720fb21bac5c506e91a6e00c811c88cf119c37e416b970a2de42328b7c82c7058c0b5869b1e75175e08680ae82e7176490685d682cf2da4121416582ca1c040b981671d591c1e17982eb0c65154e37485528acb159467046798c7619e237bc029005a3d62374c6e925823ea2374c16702e63aca1afc5d90bae0d7c2d1833c8dcf381435b415d841205720b5c81702d63ea235bc40d00611a7620682eb006110362068ebd02ea3cea34dc1671e651a5e7b18fcf02d640c2349c81102d605b474d410b821a042c0309296824f1a4c09681268d273f5c0948f388c23191c3084337a02e3ecc0b68ec08423084419b46798c6e3272339c1b508a919861d58327243a379a22bc5f30bf2115a2f5d0171e9205ac7d940d98bd6036232fc5ff184917ae1db83bd1e25177e32a936686470c8c2ef85ea82cb3f640b28fb68827104c65e462d95c22b9c57980f315bd183e1a983eb21c6183a299c47d08f601b2298c5310a6518ae1668af882cb059476141a7834e35ea314cb95176603cc5c14611821a042c8f181148c1f0d4c23843a781a20e9a302c611193d18066058ab101e62f822ffcc0917ce03cc5ee43ed868e0fb22f5c2d115c1179660780f317c50c8e2ef832317dd177e16682d3163517565b382d315ed171e98b80ae8b831f643d045a989a6167c13945938c821d8a1d7c4030b1a0eba2bad2cb0ce915b663b8d5901e6362a2b5c0070aca359a2b4c5230f25159e21786530545159633c8dbe83b30b34129862703b1123e2ef848e8aa73f7476381651f75064e6cf81931abd036e00080da8a8f273405745439dae40c40ba8f62874b0e946ee4323859a2bd2182c3050645) (q (ReplayFast.packedGroup 6 0xa442dd409f847633dc5cc8cf30652147c04f877c80470aa432582e30046046a154c2eb05c60b8411d87bb0f7a458455882a920fe33dc5cc8cf3197602846f042a985c2458455887bd05e60b8c175818905521eec4e6823b074a03c420090c902360ff422f8419082e101417e441985d61c740ec93170e0d105e5cb8ceb044632e40508c2c880b18fc20284a71716454465b4405998633143e98cae87fb002c12983fc880304e4005806907fb066417ec2fd16a90e965588b9919760e948d443f38a3e146467542a985c20aa402c42fd9b8a2cea154c2eb05c60b8417984fb05fa2e645cb907f1726146c3dd853f055216ea17ec4fb21060b8c179832905531ef43db418985c60b841798041007e010c1f481891562213c19488ba83130bbc17582e305e60fcc40383e904760aa417e818910e603cc42d42fd936a03cc4ab41898412095431f81cf0b3e0bf437886ef21ca418c1498e55008600fc0c442a984aa0fa4021803f000e0aa44dc88790c7e073c2cf820905fa1bc437790e520c60a4c72a81899846062477942a985a20f0c16882cf0c86193c12a803f04120ff431f85af039e167c17e86f10dde43943c290630526140472a81230a2e07c4154866f0e26000436293b526a205f439f43fd87d21fc21f9c04105e60bac01f875285fb391417e43c1808243ba1cec3db082e0f421b2d07f0d75089600584c6812f44e42488403046218bc14383270bb2168c9498365003a1514031809683ef162c1e041d9a2c2076454c81f703b2446c2568a6a83ef076454684ab153107660ec81f703b228a42558a2a83ef446c51284ad145507660fb839d000e27b40e782090b3e09540ec8e3f26a6147c3c487110d5a062411241d993d60764003839d22c20fea1cec2e113b10766170924d05c60e740ec8a42873b001c17083f30a2249341ce84d50b160f0c1fe82cb25ee417a1fec2090622289c5158f7514450c46104863d039e0c421f9c4b10e5a0b8400383f30a4a292c5108a0d147e4e7c31b82510c360a6c64c8a43092a4cac3d6865d093e145c85e8a3c87e71cb400383f3146a2874540863f153a189c9e943f385c2001c1f98a2b093e0ff451243f381e629dc07982e1000e0fcc53183fda23612741ce43f3800e16943b983f287f72ad451880f314f90fce15c84a907390f0e4fe924f13fa282432587bd095a27da1c9d1fd0a290dbe5a7805f16a50d6e2558cce8617000432382ad234219bc23e841c81f303e44f742d588ea11e4305415d801612f4056847908ea176c28b860b08be033c33d868709324c6475582310b460b9c16a861502ba2d4a16ac7931b7d057633c84ad02ba31b46948d4b1362106c85484870f66301432e82d523a50b162d383d68547110c96b91328523039417e420b8bb24a442fa40ad819e002c1058065232205ca040c0ad014e0074040878284170b8c1628b5282e7082c0df40ff847205ca067c00b08ee4644148829f090211fc151805f019e03fc6b340cf8afe017c22f80cf23c6171c610861f0616307407e917b22ad0c2e32081110956309c07e8dff0851033e34282d5019e0dbc83481fb23f2188c2c742a38522002c23b805f0546323a148c29100160a7c17084770e790b3629c8cce858b12ac5a442a38956320a14fc00b08ee46440ad81be85230a44297800b097a11fc24085da8523002c974848108fe11dc25e80d50c16176c13a86650cd6198c17e8291058a0c2c65292b485234ba4148931905cd0a46343849884a741e41ad92b721c24e3a113c4ab07e505762568baa827b15d417e400b8786057409e8a4314ee0fec003800a827b0574005829f078604f41138253027a49340ad80070ada052433f872d16a2118c2ff8e290871094e1e1815d1621089e9268cc11ab21cb40038c0918de3594166863b27da044438f90e5052105761e1800b09220574151800b053e0f0c09e815d249a0764113937f0ede434c003872d04a5089e53a872d000e10845088a271502186c9f841d9895629020aec00b053e0f0c09e81d9092249341b9815d000e1244113415d892205721b9c4ab19510766005829f078604f40ec813d07264cec3b790d30e5a001c1b9862c8727056c2c585a5249a1244340872d000e1e441fe8b37029e10841c986390ede434c2008bd90c561482200c6e927d90ff62558d5c83b30ff40a5931f0ed21d44926872d000e07621fed24d095632fa1fdcbf9153904f609e8b1116720a0c1fcc0f315fd0a0e0038b50827b124409e8283054728ec528800714ba03cc5114283827a277c151937f0ede434c141800704a727b40798a0b04a646d40fb4283800e0a0c11183ed81e628ca141c00713da03cc14193e5145d0a8e20d867d1492001c52586190506291c9f28a0d1442094414d916105c62ac438589d2850718641b883150a464f6c08241f785c6274a0aec4ab095a340c88d8cfc827b12440fb813d0922001c5848b1f08360a0c31382cd05461ef4171815d01e612b462a415d973a057467f42a38c6a199c57d428397aa03cc5fb413d8922056c09e41d996322b843d88b0e827b07dc1f6813d05c6052c98f80070ede434c3b487050ea2106c31680fd0c4e07641518257085e194c2a0413d82964c7c3b4841b000e19f43168b1915f203f414d82831c0204f471143ed800e0dc41f643f3895a34821f6c14b15fa) (ReplayFast.packedGroup 6 0xbbc04187c700b2468c019802305e608ec07840c18476446c06091a301e313246988c1f059e06f2060c4771695020e2508083000e03042528d8c8183001c88d84a71a6d020e97484a115a62ce4321823b0106027c2cd805f0181027e2528d888107082488d8b4f0476305c3e090a323322cba034cd5b2236349202cc02305d60b841798059010604b40b282fd00d203c402c82f3010604b40b282e105c60bac01182fd00d2446c04f82bb026d01a688d864b0b561694034416580b2020c096802305d6446c32582e105e60bf4341815b03b200d40a487ff0c661be43dd81da825b192c0c482e105e61a0c0b7815b006a1062034c069033103c607893aa813f03c425c408381060bcc17082e305d60bbc011803300b2027c11d911b025a12b45d4409f8476446c0968255041246d439090a32332027c0e791611a91027e12a823b025a46d438f90e504121c848519199013e354c31d8155052608740c1815b1f35027e6a9863b0396027c393828e825b09545e08d37041202068cc86ef20c63ddc72a4059810204b4041818905c60b84179819300b2059425282fc82cb458400584bd06310166040812d0106062417082f302ca4f3402c81a682cb020404182fd08b610548294081825a062417582e305e6020422d82fd02ca12e49d582b082cb0bcc17182eb031204b404082e1004616c422d80f185fa1a0c0ad81d9074e052426c816481031c741f9916102de03c40328367010104b6096919105c20bcc0ad822e825b0b8c3db82f3023e120c4e6818902de0bac0b1845c81f30c8c07c40838046020c09682d113c504b617582e305c20bcc096911b0f6e3f74784817f02d504b617582e305e63f7409680e51f7605f47c580cb0d36029a096cfdd2606065a088c16f2322075a041c4a100460554343803304aa062417782eb05c20bcc341812d0b4a04445aa861507223eec14880828223008c0aa803304aa19fc0c482eb05c60bcc11d924d015a4f343db8197059e1c3c1048e550e421c7c851919915ca2cb459983830c820444210861504b9065e7dd84830ea5020e8af8fbb0ea615ec041412d8942008c019818905c60b84179812c82d7056c7dd412d82aa095411d82fd025a082472a872121461dec8cc816b044635e4079821714fd05ae2bf80590b3642b42df81cb039e145c9948d2301e6351a096c0a100b212b43c340a18c52088a019c16b0066062417782eb05c60b84179812d1602493405693cd014104b60cb803300460b8c0968c8516aa2df430a8209042e28b2096c03318ce065c011818905c60bcc34180590f6e077c02f84790c9611d48b086a7025a000408f82218de643ca096c57f025a047c37a83e50a3e2e049178be083bf0bcc0c4816e832f00cc011818905de0bac17182f302d6065c63383a51601065e125824909e60ca415484f117be48bc5be416b89422bfa050c7b70d0e02840b780ad00be46442658c6708121eec3058603027e0a040e380f90ea5028663c84af18c101a60348252806700cc175924d07e632342558c80810302043af403383120bcc6338033000e32340508059095a31aa050c00709423242019cc670046062417582e305e600cc02c82e520fe1c7405084ad18d2318c62a937518b5028633f8b7b1916321c62b8c6f18be0824268857d2759016688d83fc806700cc5aa8dc518e100ce633802305de0bac17182f3006615f402c911b03be41fc631849f190d016663382f305c60bac1778023006615f402f805920fe05ac64b8c6316fe31ec3db80a1221501662528c808067319c11d803300b2446c02f816b194632042328fe3191a05547e5829109063c740c18f9482d7446c02f907f192e31ec2328fe3032a076202ccc6700b241fc6318b7f0b4202841f1822080b3319c5c38c6b0c0a08242cd91990d52170a019c03300b2446c096cc69095a322a02cc033094a31fa019c4e118ce148c0198843108e01645bc816b00be18e481690551fc6406c2b492e1025a065c13481e90e29016688d8b77093e2dea019c5230c2e08ec2cd85bf0f321e5c3ca87350ee2418c37684e7036608ec01982092332016463b8155236a44bc127827f17b5016688d8c5f041205548da912f049e09fc5eb402383120bac17182e105e6008c02c43f3a5ee1a6202cc0590e190ca627986430651030633886750c261f7a02cc0c1189e01641d28c5080b3313c1f98c5316ea166c11d86150742147c02c43fd80be05ba1f9c00720fe1c746288c4d18923114620924902962882060c5a50182314c2b886988183493462380ad279a12bc621402383120bbc17582e305c20bcc01180c107e60a7c09e8393162d04f609e84ce87e70aec3e387b7026e2c5c5658b1325462c2a1d2c16f072711dc02f43298002468c36c866f027e1072154c659001604f434440c1a5d2008e17080590046092c0c482e305e603049268173232205ba060c2e11632030427d908305de0bac17182e10552073c7fd829b161e2b8408883831f010aa65c884a517190306926802380460bbc17582e305c20bcc11d916121060304558416f80161322060c0c1039e2e5c5ca86150a3e165c1d040c19fa606040c38fad05223c0204fc1f50725008e17082a90be60bac01186991635008e17082a90c922ac484182ef05d60b8c1798023013e41fc29f816f01820fcc674416f82de)))) (q (q (ReplayFast.packedGroup 6 0x4da091c03f0082048c764858e826f25c4257893a82471f44028804700a6011402081a1098612fc968800701ee0e4c1708971138a256446687a707e103de01f804507a603644a340a5808a01047e48fc1087e3dba023c0250196011c26180450149011e01280cb008a010422a80f70982011c40e40f7808a032c052c03f1cb20294022803f07c2251a065c05300a206840124035806a0a02052c0a5249a011401f8e59010502960298051034200fc020858f002600441708156814703dc4544083904612b4255892c8103161409b4047808a010424d403382460292012cec9007e0202002c64d0b5a42dc8e2935503f20dac002847901460dec0368e5907a2032c13a400580664dc409c91c525c619342d69355238a0dac85b81f900664dc409c806d0a5e199409e808307ee0014833922705860cd41c085310a0e054c0128261008d020e1e885730e5d00ce8e2836b216e07e432685ad26aa020c971806d0a5e111c01983f7000a4b2408f4083888e17e42d6814301060f448d6856302d5020e7de85f9238a020c8b785c902d744a4249846a8107181c2fc91c5216e16b499b853706f216441ed82ab0466020a019c5f900660f4a051d1c506d642dc0fc864d0b5a4d5423b913308f2470c1bd806d07a20f4c251856301460cac8fe85f909f105963da839c82a70004355866c827b0ce4289413788360dc48ae4133984a30f425684ab1802446c60c412f819213f2096c1d9155103c6340858b0d69038e110844d232100262c38008819f04d44e6811704be0a02052c1e3051a1a8a03ec441154100b603e8fd5005a3e0c067807d1faa00b47c1818f1e0648740528ebf1e8e03c403e8fd5005a3e0c0c78f03014a3d1c06f82f12012173411b8ff9051a119c17680e30d9503c60ba80f0822306a492a40f185da402a073c6470ce241643c740e384d6402a016c13501da3ebc016818d02663c0a016d015005a404c25f80e2805b00b47c1804108be002c09a90c901e200b47c1804108be002c260811101ce3ebc75f81191e8e0bb4178900b201204bc36486c1155d04467d7921d031a3c0a078c02d1f0603c490e8f03090a06347d740f1805a3e0c020845f0016039c0e180ed81da4602073c02d139a3e0a016c02d01c701f47ea402d805a033e0c58fae818300743d1402da02a00b480780e3096212fc80980c1031e3c0a060d2ed1e8e404490e85cd226e3afc2da83b5023203041c2830502b6449424c40c186a610f406f8121005200e41f5874d0c1e1d2c3698113053a0bc4804402d861e4bb40168a57097e4052016d2ed1e8e04840719011019e12c4073802d243a3afc08c9015097e0304809402d81c640449768f470242039c067834d005a00e4258819b07d61d343a5874903ba1b1c3948427063a09940db920f1fd5039e1da9137077a3c0a067c3850712033a071c4c12029033e9d88ebe818f039c86340a5831e062c7818faf0b9a44dc052821880fb01f40c28f8280fb061c0c08f031f5e03b48a3807d032217d40ab40c1887a1372055c2050bed025609883d4810716b485b82ab0f1a074a03bc5cf099d016623b864700ee18242fc81c50cea01642ec8409081602aa02cc08308ee01dc33a82010c8e18242fc81c5056a002c3598058810711dc0604077800e003424c847701c614ec29e852f0aae13243578676802f11dc1e0400d801a100c00b8663099a1a4403b80170c8e020a00bc0950806133400b809501830f0434840178806030403b8017072a487416292b48183100c2628095802e003429e853b0902031c33280d5044211dc20180951d1e1ff42c7820b02b5025603b847701070fd495a40818082163a00bc01701021a4400b807707ea0f0495a40818806133203bc5a5004608c200bc00d08061e0423b86630f76054c95a4015930612b449a400d802a1a448f7840309fe00341d7805300aa015c3b34015a3de100c27f800d075e133c240847f002a01543b34015a3de100c00684cf08fe13fc1d7858d0752034432c81fb25aa0c9400e9110801b00342018076801b100c2c685d123de120423f85db0492020400b80150dfa1d9c1d98325001a070417584ee810311fc24091ef0b1a174410086690ece0ecc2ed82ad002e00540fe92a080ef47bc26682fb2269016633a82fb099d00ce223844508461094303847b0c8e11f4186807708ee10dc1da83d10ac615dc1bc905f06b2124c8269015208e40f47cb82d904820314180802d0e721cec35e803303ba013409081231ec6407c1579310806711f423d803f018e14cc76b80c907fe0252011c059000e008c019825503120bbc17182e105e608ec0418081018208248da87212146466406780f10f8e0a7c3db8351022103c659d850b0c7e45843e38d3a819f033c3e38d3e819f1f1c0788477019d03c63e3800b06a2033e2558d2c8183008c17182ef00b2020c56a808100b2062417182e105e60a7c1a884c900be120423f860b09562eda040c2f305c20b8c17582ef0312008c02c808301022eec14f8351027a017c240847f0c162ef2040c2f305c60bbc0c4802300b2020c00380810182033c5a540c19b521f1c0058477068902060118209006601640038255047603043e380811a6d030617982e305de0624011803300b2020c06080f100be04b4240847f0c160dba096d2e91b4d03c6011805905c6) (q (ReplayFast.packedGroup 6 0x40c481489991e11028e80c81e303e24004174903280573d3c01581b3203239b413e81e91cfa1f6c8bf409784be09fa048c349069e409c1819022811707ec116925e80f7130481840758c8a1934244405d86060f2c1cc92550a1206b41e382aa809f12fc121403f83ea00fa01bc2fd25d2001c01b8da9223612b469f4037812215fc01b801d167613dc027911b05c24e12027c57f006e007459d84f705c2335201bc2e3006e192c3dd8bc2806f00dc17182e101e900de01b82fd000e0b8c5e24037803a0b8c168814916fa464c59d90d30f8a143a00ec037003a0f0a01bc2e315510076554801d22c22a9200ec01d148a2aa4516812d006e2a2488d8a6901162a5a01bc391062100761708aa8802b1304005400d801a0174004804f001a1a0409b400d89c20024027801513e2052c006815b0b6e0e142019061003a12440fb871d012e0a1c7e2832700ea445c17a85c505f2042c1998eef043e049c3ab8fa5006e3f0405a83b8803b00240278403011e27c400a83c50296056c00e82dd1e59003600680d5026d00765a180fd02710056142804f0012138402e80a305e6100c0cf80150d0a08ac00e85d9028e0ccc9498021230201ea00ec68504561634946801d00324604179835f00f7115495a401588061a1425f8287002a4a341a5807a8147013c004828500ba41c40518b66811f478c45684cc80bb013c00484e1092e103c0bd404f809e2bdc2708b4306ee00245b1857d0c424aec5b389f122ae2c1c20d867d0f7e164c8e78b4916c212b48d78b34809f023c57b8b43083613841bb800900ba37ac55f85b30b06455c16991650f7e1f0c18787510db6052c25084ad085e05e42a88d5108be0644027866080bb2d0c57b813d011e2d9420d84d10cfa148c2dc8b890a4619f4268841b0b72329c2cd85230cfa134420d85b90afa13841bb9173074227fc13b87c10f7e08fc11e84730ef61d44382877104ce16f40e888d9253e1c5c02e82d313e101762f4805d0856194c138405d856601742ee408f81b6023c57b80db1686002427080fd050a33d467c81cd02b6148c0a884911e5e3f3499b810c82a31284673413d81b6423209cc4ad1809036e4f882b902b6055400480db09422d64082c4911f9d036e2a582b902b6055416e8fba8103001c0b04073a70e1c9412b4009965204e45a183150b0a0dc420d808100e6189441b883b01b61bac5b3868b0012459408240db82722c745a180db05ed04163e087bf08e61d043a88779071a4afc08281b700e20d5405f86de827327c40398285165216145a1841b062a45945b3408f850a2932040cb4316521d0c3bf875509da1ddc3b2931f01020a140e640818ca21672039cbfb181e01cc3a187770eca023a039cbfb0102303c039876b011f4c7c0a58a1e80e7145c2708c0f06ee161418a8371116222d423987410ef20e2c8e681eb017e0d5409c8073034a1b8437186b10d7e0414047874f0eca338a09ccc0f062a16143a091cd06e20e2c05f83dd096213841bb88b1116a1344139826f0b2a0eec61d83ef08760a543a48c3f0d7a1524082874f0eca2abc986410588360c54276812b08590206607810517f630a424f8c05083613841bb808103760f7409c85170a5630ec1968c3e820b2fec6078c2909c20ddc18a837108be32642308133183a191c259852b020a1b9461f413998520f9c5fd4137845605ea091d1e3115a002a07bc4a10add03d607a8b8d09562e3a07acb9b171e192c3de84ad1715032e06681aa80fb12ac59c400588ee117c06580f501ee0b845618abf158a10d455c800500f903de92689f081eb0a14065c0cb22c203d2065c0cb249a03d623b8160819711dc06580f508ee2b0a07ad11b05c60cf2078c1d91585032e06580f107da2922078c47713b20fec06580f113b203cc30c845f09a618dc28f80f50cae1eb451b81d9247a2a8437d8a1e81eb147c2cb8637019603c44ec80f30c32117c32b87b30ef603dc2c09235266a16f41ee8a3703b203d41e182090b522a8207ac47508ee07645598a730e3616d407a40f794be076453040f188be03c421a8ab081e311dc36b83fa819711dc22f8a81150a493453f81d91506458421a8a7c800b0ce40024011802203c2056c01104490296008816e814700440ae409980220c2a049c01105a9023600880ac809f0044027400b8022002a042c0110125020e008853280db00441bd405780221a4202ac0110a99014e008821a801f0044007405180221162023c0110839011600880848087004486140418022196201fc0110c6100d6008860a804b00442fe4017802201b200ad1712421004e14481708023009410a8045007e010400a845500260044065803502b2163c26082e1002e029440e4035808a010400a845512fa12ac4cb4025808a010400a84550105005e3e8814b029223d200ac015008e1f440298051008a004c008803f0082015402b81590b1e068426184bf0546009417083f1026e052400b808d0e561bf401182f105da0a2c2f58281014500960228011002a01440298041007e004c0ac858f03420a8c4a384ad132d00560298051004a068426184bf01ee00443e8801302b200fc022802500a601440d084c307a612fc0918099008e010c02a80570d060fa439582e1002a04dc3258151011a1bf4011848b05e20bb401a84e3075a081a09bc04700be) (ReplayFast.packedGroup 6 0x1c034806b00fe2c9499d876f21a64fb4582407f800e27b2035c007168101a600386bb1682001c4f68b25057e4cea031c14b0292335a028c06b00c614b400b80510e0101561a09161256900d659c84ab095a01a2019c0f905e60644203853f09c61a4c05f8033010d0096810801304d63d9200dc0d708a10046175801b0022092417981c7027e00d402a836306d613fc0128091262d009600d82f30022071c89681ae8037009400882f309920df417e401185e6091c1258011139a05ca008c01105e64b3434e401185e600442c789cd05e60bac0b140118126091c12580a70f6e006c00c807f0022125a049c2f3048e092c005809305d60264051858f1576029c28e86328147092c4e6930f252e1c1a04cc02305e6002c04992b509b608ac0ad82850931020e1358082811346fc19083610989020e0418a1e810b00142644083942a020c2558a128107446c50784ad142901de1428b3902b64792037c385229600cc0c8806f006606440a283850066064403b914b010617040d74083a3e61ffa037d1f302161fa2019c06f1f9e0a14019406f9fca452c50c806f0112056c16b854280ef0b5c0ad406f870a137c7f2405985ba01ba012c0230049011e0038084807b112401e4015897a0052012c2f3049609241778047004a0912023c041001601dc33a402585de092c12480830cea011c9568247277214ec2e585cf0b8a14d432390f50132072402c80d50f1e045420680250aee0f5c0bd402586ea06c40128308812316341d4408b981a03cc5f6404580a601142624085a0fe1c2203ac15b0d2d01be07c801280db052c0a48cdc8013152c677800919c101762ea89f08097045c08d842501de1562024c3030181007690e8fcf003a0512018c13f252900763fb801d006100ee2618b6c80634e9400c9212803b1fdc01d804b01921fdc09d82ed0062273400e82f1066e13f4262806d079a1154024843f00ba07fc13f88ac80bb00c433a87af0caa052c6c5404b8076032409d82f305da13f417884c3115a484c13f8019014e0b7c02583bf0fd601360a5814919b5012e1b581ff0d7100ee176803b0bf6180c2bc4049a04a05b4766403b9bde05b4731403382920a62018ced102da40aa00ec01d1d4500ae1b5861c803b05b47c440138026007401d8fdc803b004c00e8f0901663b1c05c9029037240c200ed21d00263b1c05e82f32015004e009802b2711004e00984b1009a40b473484b3205200741a1834901b602a200ec04d205a004c2599029019a40c425a8fdd005614a42588f8b01763d3c0908029007239a400e939306c20e5c701803101524a2c17f86a5076a1b74813401d809a40b400984b320520f2481884b51fba00ac29484b11f1600cc1da83cd079e409c22a801d06620cbc18084fb05fe408c1cb81650636062c2c480c31f750076026802b0a5240b47c580bb1e9e037c090802900721ce439b86c50eb60404081846f003a406415086a4806700ac7c59137016900c61b081dd0146050400b4013809a00ac2948012803b0bc401840138026007401582f100621d4a009c01d00260134816802b1f1602ec7a780df024200a401c90190066400402580490ec23264818800b2712062c0648237229e3eea025d019009a40b40158f8b01763d3c09080a320464e4c236875b0eba1b3c362841f052e486a009c04d205a00ac7c580bb1e9e037c090804b06a60d3c1ab8349012240a48119033204e004c042901900ba044c36a86d10e321b140378e6d084e11a4152406f9dfa0e6c1cb854280bb00ac7c58e69051a0174800401d809a0074045802b08aa278200ec04d205a02ec04580cb20624e4c0158f8b25160e141cb83a320523b1c1a9801d03163eec03a86bf0e9601bc1f58f09076a44da03ac04d205a00ac7c580bb1e9e048401486d31d12079420f807508e10076026801c81970134816802b1f1602ec7a780df024239a44d7810106a60d3c1ab834901221b0c81490232066409c1cc86cf0796107c02e9001051a406406580850ea5022e026802b0a5101d614e901905f600b40f081ef03ce400481981111fe1013603a808b009900c605d921d006101360158f8b009a059c00384972061030e73491370b9a0f3c37f40bf8982446205dc02b00ea3e2c97680b583163eea03dc385092901d60158f8b009b06147ee403d86ba01d456d403b817602d4763402b80563f749ca81811f764524148402b939a00ac784818d018500ae0158f4f243a204c061402b81da3eec0158ec7243a0634784402b809a477421b902d00f640a41a984b31e9e03b47dd80e1135e4e4c0958029017e043494383852516409c01e83b700761d2c1f782f10b6e4064073802b0146177c7f88e752065043635f803b809a40b403d902906a6477421b84b31e9e04ac744847101da3eec363935101c226bc9c98029026a063478482f10192406473693a30536010c80c902d03e607ec0ff9001005a40cc9d1803b017a0d5c15340db879a409a03dc07b026a4462026c04d011712fc818404d826a44648c8844b204e40a41db8347007a111c2268437026a39a487989cd004203bc7a7802905e600b406280db20460c0439d82f12032022c094804c81b70d8c98a850d0919022e80c81e303da07a4800900b01163fc2061c0ed1f75028e80c81e901463fc200ed0310016007205ac0c3016a))) (q (ReplayFast.packedGroup 6 0x12fc00f8e85001e130c17982f1028600b480f8f63025200f43f5802b040619940ff900504c63fdc0d18f9700ce0a3406e403d85e212fc80f800f1ec604a401484c3209a11fc25887a9208e01543e3873c8007007c00784bf098612c417982f102861224001836b06c61fac016904d203e3d8c82386f703da00f201dc01f05e6050c02b82390911007e002801f097e056c00e8046803f067c25f801f2426273489682df0032029c0ea401f8076001425f82ed003d00f609487a880770bb425f800f05c2171c00fc01f0d2d00ce7cb818b1f9d0046008824c804311dc01040318002038a010c0250149007e9528542803712846e4400f801e067c70f400f82764b3c27e801f00ae13f400f84bf24260084261847f008204ec84f88ad01d200c4044837f003600cc029803f001e191401e820d0ab62962019c04f0fd63a14283403186fe0eac2b0805b0a0e4a8200fc4fd097e130c00d803100920eac2ad801f14b6017c530401f8036171c09d82f309fa130c2ec84bf0066006c8b087bb01fe169400f81ff05da278491d8109004200ec25584af14cd012600d84fd006212fc261804900da47d41f08a650956299a024c35d00920cfc19d8661243a13d428185ad0ec501b690e83d2809f156c52d403580e212da00dc2f30486013c00d813b23f2484c0108e85003a00d4101803d0bb21fac06c83d31a6a12ac695406784da0bc480f4059809a12ac0334007800e0162035c0070ee90176003805c80d3001c4f74067800e366a032c0071a9d018e0038dea809b001c6dc4045800e1262012c007009a1dcc2ae916122364934325868305e60b840ce82ed05e241e4129803518e6018c033845723ce4e3c2198281063e011400983ad00ca0c5c0124067800e446c8b0804d0c96067483c90a10ee6094c63983b3033e4a5c8c04065800e056c1d682d30e620a2a031d0e90cea2f248c0404d85da12fc261864b0d060b84002803500e9011e7e7818d1e3d00ae0a1802a808b04cc022864b008e49343de865f05c64584300804d01e612b45eb404d800e2fbc5e980f509762fb2023c133008a011c32587bd0cbe12b45fe404780fa301a022c5e517e100d60479213000203aa019c4cb098a09d427f8143008900be66d80f31671007e10280ff0e65005e346868f0bc2178c2a7802f058100361b480d7002d002624b8007800e00cc1428080800f001c0068033070a0a140ad81cd04223ea40c391d71de1001e142800902b6001a004c03500662d62003c00d00660e1414280070e5a0022003c2850066003403781cd033a067c00a82f3000e011c16d93e5236e15742b1801f060e0db414584ad01560f44209401f809a041c00f809702ee0a2c5b1404d8db205341458306808f0a14019800d070a0026176907f0012004a01ac00d0962019a019c033001a019c0ec403380c6003414280070066000416d872d236e452c00a855d03b21dcc8b082e30046056c023803502960a2a01acc67232a0134050931d0ede434c8538b16806700d41b2800d070a076403780650066192c8b08035000e1a0434a82ed001611d407182290e361aea032c0230b1616941f983d900d500ce006838503b201bc8b08123050a056c03480070066002c02f80650f9e319c045809d056e05a2019c00d00de0e141428069000e067425f82f105da477c83f80330a7e4e8a01ac4e1001a018c1428069000e008c0ec815b00de048c8b0807300da4e2c00a853f0136138c01a835a80e700341c281d900de4584091828500c6056c2708069000e49343b980150a7e01cc005850508be013401a855f198901ce2ae80070a7e00340378385050a01a40ce84bf05e20bb49d1905f08ae460400c928f006501b600681d900de45841428063000e008c270806900da002c17882ed07e614fc9d18227057e338a036d161097a017c3e780ff006a0b32033c07b00dd018e034806307f22ce2031c28516210036142800d00ce01cc1ef807f00ee3124003806d03b2056c248915300c6041203bc07f03b201a431d80870e3a1244165915300ee056c66b806317d60a6c1288e2b0625021e03f81d9000e0bf48b082e3156217c407a8069053609448cf8517010e147c2508cda810f0044415407f83b201a4003836505961aec3179139029201fc17e819509420e7c59c407f85fa12842ff407385b60d92033c285000e1e2c006806716a60a14039849122a62acc0a7815b020901ce5a9800700db128417e4067801a0a146778cad19c218bc89c828502a10036142806d00ce32b4670807324a20032039cce709423382033c06700e646dc2ae877306e632aa039c06717ca01a43818c4122c20b8c14d8ab1076203d2033c4e100d2001c033807305fa4584558853f0a3603dc88d84e908b64152039c1d90922056c8f28b1080db0a14036807303b21384034800722c214fc0ad80350a4605247e8403598ce03cc01a407389c2019e0ec80110b4a09ec2c585d306d21cb4003868122c20fcc2a2918305da019c06985d680db01b4142838e80db001c2b5800d00020b6c34f8069168603cc2184069800e03c4003806900da12440398b5480db01a4142923d02b6001c036813300ee03f4797801d20ea22b4087407389422d42034c28500d2001c58c406b85da002a034c28300d24f940038133168227b4592841b00e615041718b6480d3) (q (ReplayFast.packedGroup 5 0x60028003000e007400282ed05e2000c17980090002062c0c68eeb005a3e1c009921d1d4a05b400585e70069000e170800505e20bb400184e50079000e000818b031a273477589cd000a0bb400482e1033e000c010801f23ce171a005c025016d000600282ed05e20bcc004819f033a000c25880010c063f2c7da802d0016131400789cd1ee600e40c7843d1de248740108eb3000e009c05e800d012a3f42007c0131f6a0a0479986970105002e00282f305e2002417680010c0617cc0ce8015001e002c301800505da0bc4004819f033a000c01080070502006c00f80b680430b7c015401b85da0bc491d801d0ce5002e7e38fb50026002c0028ef1031e0ef47b989cd23ba012c22782811e660f4c1358c0480033f3c00282ed0026006c00282f300120054007802d1f8e03140018fcb033e067425880010041003e7e3800f00590006000800b0af20012010c2f11f6a0bcc01681ed05da09f4799814d036a007401480431f863dcc7df842b0249006e003801785c20172005ce2f0d0a1a0c0e64005882200240528005046a002400a80050b1e00c400382e1008a00142c780090036110c1f08b34800b083c90e8009000a005432d800b0012005404240058016487400480ad015e0012005d21d00160024265808d015e01a2005c00b000e005c004801502bd002e005921d0cb602da00bc2df002d002e0df80090062002a004c03300120e1a00ec2f105da033a008c0110be9006690e801d0d6d003e12c85d9001d005e08d811d00c20062007c00f1afa00dc0108155005e00fc00b82bd0f7100be01f802f05a2003c53f4037801e0b84662402f801e33141708b6280432ce4007c0210962003c010802f0942027a017c0b1004300bc0108041006e3622020c2e100f200dc01f8c670f4e336a01bc4ab004200fc54782e105c6333c5db82d101f500be39e802196c600dc010822318ce03cc63380210446446c170802f095a32da01bcda70956372401b8d90801b0144006403f809a016425680632236019201ec05d0025008e27282e68023004401189f08077096c13f401185d60bcc01d855302c6004c068802305d645c403582df0592004412d860c807700ec17980e5139a047a01dc2f305d61adc9668162806700cc09a81a1019200240234033801200ca00fc2ed0026007690e82cb003a031c2a9401d803e487400e80c703163aca00ec0c9025e000c06382f3003e00e4013816d003a13041788fb51f8e04640168fcb026207b41a9827904260064909402ba60a029a00fc9cd243a031c752816d1ee5006e225919080330064053400f803636ea001c19f000601040ee864f0076) (ReplayFast.packedGroup 2 0x70006001400082c7002600448a48019023d000e00182ed05e2002401d80170025002616f80090002067417682f105c2004c8fc802300b90026004813b23f20002004c2df05e20b84011800123164be40e04007800e27c2002c15b0009001e170800382b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23610 : (runProg 6 (evenMask 217) (s23610,get4 s23610 0) p23610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23610 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4126 u22 22) u86 86),(R (R Z7596 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z4779 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2067,Z5370,Z2067,Z2067⟩,⟨(R u121 Z2937 121),Z6105,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4254 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1337,(R (R Z4865 u78 78) u106 106),Z1337,Z1337⟩,⟨Z2287,(R Z5479 u91 91),Z2287,Z2287⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z462,Z4402,Z462,Z462⟩,⟨(R u1 Z1663 1),(R (R (R Z5095 u22 22) u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z5662 u63 63),Z2635,Z2635⟩,⟨Z3563,(R (R Z6970 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4626 u109 109),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u117 Z1913 117),(R Z5217 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R (R Z5787 u63 63) u106 106),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3784,(R (R Z7226 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4158 u22 22) u86 86) u109 109),(R (R Z7732 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1153 u31 31),(R (R Z4799 u78 78) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2095 57),(R Z5392 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),Z6242,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4290,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1409,(R (R (R Z4882 u63 63) u78 78) u109 109),Z1409,Z1409⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z5505 u63 63) u91 91),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6759,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4482 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5130 u22 22) u86 86) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,(R Z5708 u106 106),Z2672,Z2672⟩,⟨Z3594,(R (R Z7036 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4674,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1966,(R Z5258 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2822 53),(R Z5815 u63 63),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3835,Z7297,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4190,(R Z7819 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4817 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u47 Z2207 47),(R Z5419 u91 91),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3015 57),Z6410,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4333 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1472,(R Z4901 u78 78),Z1472,Z1472⟩,⟨Z2495,(R (R Z5543 u106 106) u109 109),Z2495,Z2495⟩,⟨Z3376,(R Z6835 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z589 68),Z4546,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1816,(R (R (R Z5154 u22 22) u86 86) u106 106),Z1816,Z1816⟩,⟨Z2714,(R Z5737 u63 63),Z2714,Z2714⟩,⟨Z3675,(R Z7091 u46 46),Z3675,Z3675⟩⟩,⟨⟨(R Z911 u86 86),(R Z4708 u63 63),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1990,(R Z5290 u109 109),Z1990,Z1990⟩,⟨Z2882,(R (R Z5837 u63 63) u109 109),Z2882,Z2882⟩,⟨Z3877,(R Z7379 u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4220,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R (R Z4848 u63 63) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z5457 u91 91),Z2243,Z2243⟩,⟨(R Z3078 u64 64),Z6542,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R Z5074 u22 22) u86 86),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2560,(R (R Z5565 u63 63) u109 109),Z2560,Z2560⟩,⟨Z3489,Z6902,Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4586 u63 63) u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u68 Z1857 68),(R (R (R Z5186 u22 22) u63 63) u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R (R Z5760 u63 63) u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R Z7168 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4759 u22 22) u78 78) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2033,(R Z5322 u91 91),Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z5866,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4002 u78 78),(R (R Z7478 u64 64) u128 128),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4133 u22 22) u86 86),(R (R Z7642 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R Z4783 u63 63) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2073,(R (R Z5374 u106 106) u109 109),Z2073,Z2073⟩,⟨(R u121 Z2941 121),Z6126,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z228,Z4266,Z228,Z228⟩,⟨Z1343,(R Z4869 u78 78),Z1343,Z1343⟩,⟨(R Z2292 u106 106),(R (R Z5484 u91 91) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4412,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1698 65),(R (R Z5103 u22 22) u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z5679 u63 63),Z2649,Z2649⟩,⟨Z3570,(R (R Z7000 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u15 Z716 15),(R Z4637 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1937,(R (R Z5221 u63 63) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z5792 u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3792,(R Z7253 u46 46),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4169 u22 22) u86 86),(R (R Z7758 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u95 Z1157 95),(R (R Z4804 u78 78) u91 91),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2138,(R Z5402 u63 63),Z2138,Z2138⟩,⟨(R u121 Z2973 121),Z6273,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4300,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1420 u32 32),(R (R Z4888 u63 63) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2412 47),Z5523,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3335,Z6768,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z560 4),(R Z4510 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1764 u106 106),(R (R (R Z5137 u22 22) u63 63) u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2683,(R (R Z5716 u63 63) u106 106),Z2683,Z2683⟩,⟨Z3620,Z7053,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z4685,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,Z5266,Z1971,Z1971⟩,⟨(R u117 Z2836 117),(R Z5821 u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3854,(R (R Z7306 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4196 u91 91),(R (R Z7832 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u96 Z1226 96),(R Z4822 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2223,(R (R Z5423 u91 91) u109 109),Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z6430,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4346 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1498,(R (R (R Z5058 u22 22) u86 86) u91 91),Z1498,Z1498⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5551 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3417,(R Z6859 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z602 15),(R Z4553 u106 106),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u4 Z1827 4),(R (R (R Z5164 u22 22) u63 63) u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2718,Z5745,Z2718,Z2718⟩,⟨Z3690,(R Z7124 u46 46),Z3690,Z3690⟩⟩,⟨⟨(R Z916 u86 86),Z4722,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2007,Z5301,Z2007,Z2007⟩,⟨Z2897,(R Z5849 u63 63),Z2897,Z2897⟩,⟨(R (R Z3902 u22 22) u86 86),(R Z7388 u46 46),(R (R Z3902 u22 22) u86 86),(R (R Z3902 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4230,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1299,(R Z4852 u78 78),Z1299,Z1299⟩,⟨Z2256,(R Z5461 u91 91),Z2256,Z2256⟩,⟨Z3094,(R (R Z6568 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z421 65),(R Z4382 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5079 u22 22) u86 86),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2585,Z5573,Z2585,Z2585⟩,⟨Z3496,(R Z6913 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z657,Z4599,Z657,Z657⟩,⟨(R u68 Z1863 68),(R Z5200 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R Z5769 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3737,Z7176,Z3737,Z3737⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4763 u22 22) u78 78) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2050,Z5333,Z2050,Z2050⟩,⟨(R u57 Z2922 57),(R Z5870 u63 63),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4014 u78 78),Z7491,(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4145 u22 22) u86 86),(R (R Z7677 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2079,(R Z5382 u109 109),Z2079,Z2079⟩,⟨(R u121 Z2945 121),Z6182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z250,(R Z4274 u106 106),Z250,Z250⟩,⟨(R Z1364 u31 31),(R Z4873 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2388,(R Z5492 u91 91),Z2388,Z2388⟩,⟨(R Z3183 u46 46),Z6733,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4417 u63 63),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1720,(R (R (R Z5107 u22 22) u86 86) u109 109),Z1720,Z1720⟩,⟨Z2661,Z5695,Z2661,Z2661⟩,⟨Z3579,(R (R Z7015 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R Z4645 u63 63) u109 109),Z758,Z758⟩,⟨Z1954,Z5228,Z1954,Z1954⟩,⟨(R u117 Z2785 117),Z5798,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3808,(R Z7279 u46 46),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4177 u22 22) u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1165,(R (R Z4808 u78 78) u91 91),Z1165,Z1165⟩,⟨Z2160,(R Z5407 u63 63),Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z6310,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z334,(R Z4309 u63 63),Z334,Z334⟩,⟨Z1436,(R Z4892 u78 78),Z1436,Z1436⟩,⟨Z2454,(R Z5534 u109 109),Z2454,Z2454⟩,⟨Z3351,Z6777,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z566 4),Z4530,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1790,(R (R Z5142 u22 22) u86 86),Z1790,Z1790⟩,⟨Z2700,(R Z5725 u109 109),Z2700,Z2700⟩,⟨Z3637,Z7066,Z3637,Z3637⟩⟩,⟨⟨Z859,(R Z4692 u63 63),Z859,Z859⟩,⟨Z1975,(R Z5271 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2846 117),(R (R Z5827 u63 63) u109 109),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3861,Z7343,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4206,(R Z7844 u46 46),(R u68 Z160 68)⟩,⟨(R u57 Z1239 57),(R (R Z4839 u78 78) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R Z5428 u91 91),Z2235,Z2235⟩,⟨Z3060,Z6454,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z372 68),(R Z4361 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1510,(R (R Z5064 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5557,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z6874 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z612 15),(R Z4566 u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u4 Z1834 4),(R (R (R Z5169 u22 22) u86 86) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z5749 u63 63),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,Z7145,Z3710,Z3710⟩⟩,⟨⟨Z938,(R Z4731 u63 63),Z938,Z938⟩,⟨(R Z2024 u111 111),(R Z5312 u63 63),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2906 u128 128),(R Z5856 u63 63),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨(R (R (R Z3980 u22 22) u78 78) u86 86),(R (R Z7397 u64 64) u128 128),(R (R (R Z3980 u22 22) u78 78) u86 86),(R (R (R Z3980 u22 22) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4242,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1311,(R Z4857 u78 78),Z1311,Z1311⟩,⟨Z2267,(R (R Z5466 u91 91) u106 106),Z2267,Z2267⟩,⟨(R Z3101 u128 128),(R (R Z6652 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4387,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5084 u22 22) u86 86),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2606,(R Z5580 u63 63),Z2606,Z2606⟩,⟨Z3539,(R (R Z6931 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z664,Z4608,Z664,Z664⟩,⟨(R u53 Z1879 53),Z5206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R Z5776 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,Z7186,Z3756,Z3756⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z4767 u22 22) u63 63) u78 78) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2057,(R Z5339 u63 63),Z2057,Z2057⟩,⟨(R u57 Z2929 57),Z6036,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4032 u78 78),(R (R Z7530 u64 64) u128 128),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4152 u22 22) u86 86) u106 106),(R (R Z7696 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1135,(R Z4794 u78 78),Z1135,Z1135⟩,⟨(R u57 Z2086 57),Z5387,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),Z6208,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4281 u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1397,(R (R Z4878 u78 78) u109 109),Z1397,Z1397⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5497 u91 91),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),(R Z6744 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4473 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1735,(R (R Z5112 u22 22) u86 86),Z1735,Z1735⟩,⟨Z2667,(R Z5701 u63 63),Z2667,Z2667⟩,⟨Z3586,(R (R Z7026 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z773,Z4651,Z773,Z773⟩,⟨Z1962,Z5233,Z1962,Z1962⟩,⟨(R u53 Z2809 53),Z5811,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3828,(R (R Z7292 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4186 u22 22) u63 63) u86 86),Z7806,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,(R (R (R Z4812 u63 63) u78 78) u91 91),Z1178,Z1178⟩,⟨Z2191,Z5413,Z2191,Z2191⟩,⟨(R u57 Z3002 57),Z6358,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4314 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,(R (R Z4897 u63 63) u78 78),Z1447,Z1447⟩,⟨Z2472,Z5539,Z2472,Z2472⟩,⟨Z3357,Z6788,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z581 68),Z4538,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1808,(R (R (R (R Z5149 u22 22) u86 86) u106 106) u109 109),Z1808,Z1808⟩,⟨Z2707,(R (R Z5731 u63 63) u109 109),Z2707,Z2707⟩,⟨Z3644,(R Z7078 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R Z885 u22 22),Z4704,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1984,(R Z5284 u63 63),Z1984,Z1984⟩,⟨Z2865,(R Z5833 u109 109),Z2865,Z2865⟩,⟨Z3873,(R Z7358 u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4213 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1256,(R Z4844 u78 78),Z1256,Z1256⟩,⟨Z2239,(R (R Z5453 u63 63) u91 91),Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z6508,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4367 u63 63) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1533,(R (R Z5070 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5561 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3454,(R (R Z6883 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4576 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1848 68),(R (R (R Z5177 u22 22) u63 63) u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R (R Z5753 u106 106) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,(R (R Z7151 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4754 u22 22) u78 78) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2028 u111 111),(R (R Z5317 u91 91) u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2910 u128 128),(R Z5861 u63 63),(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨(R Z3986 u78 78),Z7448,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4248,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1330,(R (R Z4861 u78 78) u106 106),Z1330,Z1330⟩,⟨Z2275,(R Z5474 u91 91),Z2275,Z2275⟩,⟨Z3105,(R Z6673 u46 46),Z3105,Z3105⟩⟩,⟨⟨Z447,Z4396,Z447,Z447⟩,⟨(R u96 Z1646 96),(R (R (R Z5088 u22 22) u86 86) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2611,(R Z5585 u63 63),Z2611,Z2611⟩,⟨Z3547,(R Z6942 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R Z675 u46 46),Z4614,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u117 Z1900 117),(R Z5213 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),(R Z5783 u106 106),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3776,(R Z7198 u46 46),Z3776,Z3776⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4774 u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2061,Z5361,Z2061,Z2061⟩,⟨(R u121 Z2933 121),Z6077,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z4046 u63 63) u78 78),(R (R Z7577 u64 64) u128 128),(R (R Z4046 u63 63) u78 78),(R (R Z4046 u63 63) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4129 u22 22) u86 86) u91 91),Z7610,(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z4780 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2070,Z5371,Z2070,Z2070⟩,⟨(R u121 Z2938 121),Z6106,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4257,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1338,(R (R Z4866 u78 78) u106 106),Z1338,Z1338⟩,⟨(R Z2289 u106 106),(R (R Z5480 u63 63) u91 91),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z464,Z4406,Z464,Z464⟩,⟨(R u65 Z1689 65),(R (R (R Z5096 u22 22) u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,(R Z5663 u106 106),Z2637,Z2637⟩,⟨Z3564,(R (R Z6981 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z710 15),(R Z4632 u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1919 u109 109),(R Z5218 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),(R (R Z5788 u63 63) u106 106),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R (R Z7237 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4160 u22 22) u86 86) u109 109),(R (R Z7747 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z1154 u31 31),(R (R Z4801 u78 78) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 Z2123 121),(R Z5393 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z6249,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z317,Z4291,Z317,Z317⟩,⟨(R Z1415 u32 32),(R Z4883 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2406 47),(R Z5506 u91 91),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3317,(R Z6760 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z554 4),Z4489,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1761,(R (R Z5133 u22 22) u86 86),Z1761,Z1761⟩,⟨Z2677,(R Z5712 u106 106),Z2677,Z2677⟩,⟨Z3595,Z7038,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),Z4677,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1968,Z5263,Z1968,Z1968⟩,⟨(R u117 Z2833 117),(R Z5816 u63 63),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3837,Z7302,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4193 u91 91),(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1207 u32 32),(R (R Z4818 u78 78) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2213,(R Z5420 u91 91),Z2213,Z2213⟩,⟨(R u121 Z3026 121),Z6422,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4334 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1473 u31 31),(R (R Z4902 u63 63) u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2498,(R Z5545 u106 106),Z2498,Z2498⟩,⟨Z3412,Z6843,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z590 68),(R Z4550 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1818,(R (R (R (R Z5156 u22 22) u63 63) u86 86) u106 106),Z1818,Z1818⟩,⟨Z2715,Z5740,Z2715,Z2715⟩,⟨Z3677,(R (R Z7094 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R Z913 u86 86),Z4714,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u47 Z1995 47),Z5294,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2883 u64 64),(R Z5842 u63 63),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3878,(R (R Z7382 u64 64) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4222 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1282 u91 91),(R (R Z4849 u78 78) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2245,(R Z5458 u91 91),Z2245,Z2245⟩,⟨Z3086,(R Z6556 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z404 1),Z4377,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z5076 u22 22) u86 86),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2576,Z5566,Z2576,Z2576⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩,⟨⟨Z653,(R (R Z4588 u63 63) u106 106),Z653,Z653⟩,⟨(R u68 Z1859 68),(R (R (R Z5189 u22 22) u63 63) u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R (R Z5763 u106 106) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3732,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4760 u22 22) u78 78) u86 86) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2038,(R (R Z5326 u63 63) u91 91),Z2038,Z2038⟩,⟨(R u57 Z2918 57),(R Z5867 u63 63),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4005 u78 78),(R (R Z7482 u64 64) u128 128),(R Z4005 u78 78),(R Z4005 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4134 u22 22) u86 86),(R (R Z7651 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z4784 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2076,(R Z5377 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2942 121),Z6130,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z237,Z4269,Z237,Z237⟩,⟨Z1344,(R Z4870 u78 78),Z1344,Z1344⟩,⟨Z2293,(R (R Z5485 u91 91) u109 109),Z2293,Z2293⟩,⟨(R Z3180 u64 64),Z6716,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4413,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R (R Z5104 u22 22) u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z5682 u109 109),Z2658,Z2658⟩,⟨Z3574,Z7009,Z3574,Z3574⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4638 u109 109),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1945 u46 46),Z5224,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2781 117),(R Z5793 u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3799,(R (R Z7256 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4170 u22 22) u86 86),(R Z7759 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1158,Z1158⟩,⟨Z2151,Z5403,Z2151,Z2151⟩,⟨(R u121 Z2974 121),(R Z6277 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z330,Z4302,Z330,Z330⟩,⟨(R u96 Z1431 96),(R Z4889 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5524 u109 109),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3337,Z6769,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z561 4),(R Z4513 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,(R (R (R Z5138 u22 22) u86 86) u106 106),Z1765,Z1765⟩,⟨Z2689,Z5721,Z2689,Z2689⟩,⟨Z3632,Z7057,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,(R Z5267 u63 63),Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R (R Z5822 u63 63) u109 109),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3858,(R (R Z7319 u64 64) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4197,(R (R Z7836 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u96 Z1228 96),(R Z4823 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,(R Z5424 u91 91),Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R (R Z6445 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4354 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1500,(R (R Z5059 u22 22) u86 86),Z1500,Z1500⟩,⟨(R (R Z2504 u111 111) u128 128),Z5552,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3418,Z6861,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4558 u106 106) u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u4 Z1828 4),(R (R (R Z5165 u22 22) u86 86) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z5746 u63 63),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,(R (R Z7127 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z917,(R Z4725 u63 63),Z917,Z917⟩,⟨Z2009,(R Z5302 u63 63),Z2009,Z2009⟩,⟨Z2898,(R Z5851 u63 63),Z2898,Z2898⟩,⟨(R Z3935 u106 106),(R (R Z7391 u64 64) u128 128),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4234,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1300,(R Z4854 u78 78),Z1300,Z1300⟩,⟨Z2258,(R Z5462 u91 91),Z2258,Z2258⟩,⟨Z3098,Z6623,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R (R Z5080 u22 22) u86 86) u109 109),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2598,Z5574,Z2598,Z2598⟩,⟨Z3500,(R (R Z6916 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z658,Z4602,Z658,Z658⟩,⟨(R u68 Z1864 68),Z5201,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z5770 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,Z7182,Z3738,Z3738⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4764 u22 22) u78 78) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2052,Z5334,Z2052,Z2052⟩,⟨(R u57 Z2926 57),(R Z5871 u63 63),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4018 u78 78) u109 109),(R (R Z7511 u64 64) u128 128),(R (R Z4018 u78 78) u109 109),(R (R Z4018 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4146 u22 22) u86 86),(R (R Z7681 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1129,(R Z4790 u78 78),Z1129,Z1129⟩,⟨Z2080,Z5384,Z2080,Z2080⟩,⟨Z2946,Z6184,Z2946,Z2946⟩⟩,⟨⟨(R Z251 u22 22),(R Z4275 u106 106),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R Z1367 u31 31),(R Z4874 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5494 u91 91),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6734,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z517,(R Z4418 u63 63),Z517,Z517⟩,⟨Z1726,(R (R Z5108 u22 22) u86 86),Z1726,Z1726⟩,⟨Z2663,(R Z5697 u63 63),Z2663,Z2663⟩,⟨Z3582,(R Z7018 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4646 u63 63) u109 109),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1957,Z5229,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z5801 u63 63),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3823,(R (R Z7282 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4178 u22 22) u86 86),(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,(R (R Z4809 u78 78) u91 91),Z1167,Z1167⟩,⟨(R Z2161 u46 46),Z5408,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z6345 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4310 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1438 96),(R (R Z4893 u63 63) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 Z2459 47),Z5535,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3352,(R (R Z6778 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z574 68),Z4534,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1799,(R (R Z5145 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2701,(R Z5727 u109 109),Z2701,Z2701⟩,⟨Z3639,(R (R Z7067 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨Z864,Z4694,Z864,Z864⟩,⟨Z1976,(R Z5273 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z5830 u109 109),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3862,(R Z7349 u46 46),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4209,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u57 Z1242 57),(R Z4840 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u111 111),(R Z5429 u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3062,Z6468,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1519,(R (R (R Z5065 u22 22) u86 86) u109 109),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5558 u63 63),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R (R Z6877 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z614 15),(R Z4567 u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u4 Z1836 4),(R (R (R (R Z5171 u22 22) u63 63) u86 86) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z5750,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3712,Z7147,Z3712,Z3712⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4751 u22 22) u78 78) u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2025 u111 111),(R Z5313 u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2907 u128 128),Z5858,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨(R Z3982 u78 78),(R (R Z7422 u64 64) u128 128),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4244,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1313,(R (R Z4858 u63 63) u78 78),Z1313,Z1313⟩,⟨Z2268,(R (R Z5467 u91 91) u106 106),Z2268,Z2268⟩,⟨Z3102,(R (R Z6669 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),Z4388,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5085 u22 22) u86 86),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2607,Z5582,Z2607,Z2607⟩,⟨Z3540,Z6933,Z3540,Z3540⟩⟩,⟨⟨Z666,Z4609,Z666,Z666⟩,⟨(R u53 Z1885 53),(R Z5207 u63 63),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R Z5777 u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3762,(R (R Z7187 u64 64) u128 128),Z3762,Z3762⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4769 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2058,(R Z5355 u109 109),Z2058,Z2058⟩,⟨(R u121 Z2930 121),Z6052,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4034 u78 78),(R (R Z7560 u64 64) u128 128),(R Z4034 u78 78),(R Z4034 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u22 22) u86 86),(R (R Z7726 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1141,(R Z4795 u78 78),Z1141,Z1141⟩,⟨(R u57 Z2089 57),Z5388,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),(R (R Z6229 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4282 u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1398,(R (R Z4879 u78 78) u109 109),Z1398,Z1398⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5498 u63 63) u91 91),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z6746,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4474 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1736,(R (R Z5113 u22 22) u86 86),Z1736,Z1736⟩,⟨Z2668,(R Z5704 u63 63),Z2668,Z2668⟩,⟨Z3589,(R Z7027 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R Z784 u32 32),Z4663,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1963,(R Z5234 u63 63),Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z5812,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3829,Z7294,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4187 u22 22) u63 63) u86 86),Z7810,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R Z4814 u78 78),Z1182,Z1182⟩,⟨(R u47 Z2194 47),(R Z5414 u63 63),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3003 57),Z6362,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4316 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1469 u31 31),(R Z4898 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5540,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3359,(R Z6789 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z583 68),Z4540,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1813,(R (R (R Z5150 u22 22) u86 86) u106 106),Z1813,Z1813⟩,⟨Z2709,Z5733,Z2709,Z2709⟩,⟨Z3651,(R (R Z7081 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u22 22),(R Z4705 u63 63),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u47 Z1985 47),(R Z5285 u109 109),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2878,(R (R Z5834 u63 63) u109 109),Z2878,Z2878⟩,⟨Z3874,(R (R Z7361 u64 64) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4216 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),(R Z4845 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u111 111),(R (R Z5454 u91 91) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3075 u64 64),(R (R Z6529 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z384,(R (R Z4368 u63 63) u91 91),Z384,Z384⟩,⟨(R u96 Z1539 96),(R (R Z5071 u22 22) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5562 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z6886,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4579 u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1851 68),(R (R Z5178 u22 22) u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z5757 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3725,(R (R Z7157 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4756 u22 22) u78 78) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2029 u111 111),(R Z5318 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2911 u128 128),(R Z5862 u63 63),(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨(R Z3987 u78 78),(R Z7449 u46 46),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4249 u63 63),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1334,(R (R Z4862 u78 78) u106 106),Z1334,Z1334⟩,⟨Z2276,(R Z5475 u91 91),Z2276,Z2276⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6685 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z453,Z4397,Z453,Z453⟩,⟨(R u96 Z1649 96),(R (R (R Z5090 u22 22) u86 86) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,(R Z5586 u63 63),Z2613,Z2613⟩,⟨Z3550,(R (R Z6945 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z677 u46 46),(R Z4619 u63 63),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1903 117),(R (R Z5214 u91 91) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z5784 u106 106),Z2753,Z2753⟩,⟨Z3778,Z7200,Z3778,Z3778⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4775 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2064,(R Z5362 u63 63),Z2064,Z2064⟩,⟨(R u121 Z2934 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4121 u22 22) u86 86),(R (R Z7587 u64 64) u128 128),(R (R Z4121 u22 22) u86 86),(R (R Z4121 u22 22) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4130 u22 22) u86 86) u91 91),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4781 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2071,(R Z5372 u63 63),Z2071,Z2071⟩,⟨(R u121 Z2939 121),Z6114,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4258,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1339,(R (R (R Z4867 u63 63) u78 78) u106 106),Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R (R Z5481 u91 91) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4408,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1692 65),(R (R (R Z5099 u22 22) u86 86) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R (R Z5671 u63 63) u106 106),Z2639,Z2639⟩,⟨Z3566,Z6982,Z3566,Z3566⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4633 u109 109),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1924,(R Z5219 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z5790 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,Z7238,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4165 u22 22) u86 86),(R Z7750 u46 46),(R u65 Z34 65)⟩,⟨(R Z1155 u31 31),(R (R Z4802 u78 78) u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2125 121),(R Z5394 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z6250,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z323,Z4294,Z323,Z323⟩,⟨Z1418,(R Z4884 u78 78),Z1418,Z1418⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R Z5507 u63 63) u91 91),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3323,(R (R Z6763 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z555 4),Z4494,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1762 u106 106),(R (R Z5135 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z5713 u106 106),Z2680,Z2680⟩,⟨Z3596,Z7048,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),Z4682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1969,Z5264,Z1969,Z1969⟩,⟨(R u117 Z2834 117),(R Z5817 u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3839,(R Z7303 u46 46),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4194 u91 91),(R (R Z7826 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4819 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2217,(R (R Z5421 u91 91) u106 106),Z2217,Z2217⟩,⟨(R u121 Z3027 121),Z6424,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4338 u91 91) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u95 Z1474 95),(R (R Z4903 u63 63) u78 78),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5547 u106 106),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3413,(R Z6844 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z592 68),(R Z4551 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5157 u22 22) u86 86) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z5742 u63 63),Z2716,Z2716⟩,⟨Z3683,Z7100,Z3683,Z3683⟩⟩,⟨⟨Z914,Z4716,Z914,Z914⟩,⟨Z2000,Z5296,Z2000,Z2000⟩,⟨Z2892,Z5845,Z2892,Z2892⟩,⟨Z3879,(R Z7384 u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4226,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,(R Z4850 u78 78),Z1288,Z1288⟩,⟨Z2248,(R Z5459 u91 91),Z2248,Z2248⟩,⟨Z3092,Z6562,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z415 65),Z4378,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1594 95),(R (R Z5077 u22 22) u86 86),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2581,Z5568,Z2581,Z2581⟩,⟨Z3493,Z6907,Z3493,Z3493⟩⟩,⟨⟨Z654,(R Z4590 u109 109),Z654,Z654⟩,⟨(R u68 Z1860 68),(R (R (R Z5191 u22 22) u63 63) u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R (R Z5765 u106 106) u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3733,(R (R Z7172 u64 64) u128 128),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4761 u22 22) u78 78) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2040,Z5328,Z2040,Z2040⟩,⟨(R u57 Z2920 57),(R Z5868 u63 63),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4008 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4141 u22 22) u86 86),Z7665,(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R Z4785 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2077,(R Z5378 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2943 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z243,Z4270,Z243,Z243⟩,⟨Z1349,(R Z4871 u78 78),Z1349,Z1349⟩,⟨(R Z2294 u106 106),(R (R Z5486 u91 91) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4414,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1706,(R (R (R Z5105 u22 22) u86 86) u106 106),Z1706,Z1706⟩,⟨Z2659,(R (R Z5686 u63 63) u109 109),Z2659,Z2659⟩,⟨Z3575,Z7010,Z3575,Z3575⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4641 u109 109),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1949 u46 46),Z5226,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),(R Z5794 u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3801,(R Z7274 u46 46),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4173 u22 22) u86 86),(R (R Z7762 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u95 Z1160 95),(R (R Z4806 u78 78) u91 91),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R Z2157 u46 46),Z5404,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2976 121),(R (R Z6289 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4303,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1433 96),(R Z4890 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z5531 u63 63),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3339,Z6774,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z563 4),Z4520,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1782,(R (R Z5139 u22 22) u86 86),Z1782,Z1782⟩,⟨Z2694,Z5723,Z2694,Z2694⟩,⟨Z3633,Z7058,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R Z4689 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1973,(R (R Z5269 u106 106) u109 109),Z1973,Z1973⟩,⟨(R u117 Z2844 117),(R Z5823 u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3859,(R (R Z7331 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4198,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z1231 u86 86),(R (R Z4825 u63 63) u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2225,(R Z5425 u91 91),Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R (R Z6446 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4356 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1506,(R (R Z5061 u22 22) u86 86),Z1506,Z1506⟩,⟨(R (R Z2505 u111 111) u128 128),Z5554,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3420,(R Z6865 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z607,(R Z4562 u106 106),Z607,Z607⟩,⟨(R u4 Z1831 4),(R (R (R Z5166 u22 22) u86 86) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z5747,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R Z7133 u46 46),Z3696,Z3696⟩⟩,⟨⟨Z924,(R Z4727 u63 63),Z924,Z924⟩,⟨Z2010,(R Z5306 u63 63),Z2010,Z2010⟩,⟨Z2901,Z5854,Z2901,Z2901⟩,⟨(R (R (R Z3977 u22 22) u78 78) u86 86),(R Z7393 u46 46),(R (R (R Z3977 u22 22) u78 78) u86 86),(R (R (R Z3977 u22 22) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4237,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1302,(R Z4855 u78 78),Z1302,Z1302⟩,⟨Z2264,(R (R Z5463 u63 63) u91 91),Z2264,Z2264⟩,⟨(R Z3099 u128 128),(R (R Z6628 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4385,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5082 u22 22) u86 86),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2600,Z5575,Z2600,Z2600⟩,⟨Z3536,Z6917,Z3536,Z3536⟩⟩,⟨⟨Z660,Z4605,Z660,Z660⟩,⟨Z1871,Z5202,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R Z5773 u63 63) u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,Z7183,Z3739,Z3739⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4765 u22 22) u78 78) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2053,Z5336,Z2053,Z2053⟩,⟨(R u57 Z2927 57),(R Z5872 u63 63),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4020 u78 78) u109 109),(R Z7518 u46 46),(R (R Z4020 u78 78) u109 109),(R (R Z4020 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4149 u22 22) u86 86) u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1130,(R (R Z4791 u78 78) u109 109),Z1130,Z1130⟩,⟨Z2081,Z5385,Z2081,Z2081⟩,⟨(R u57 Z2947 57),Z6188,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z254 u22 22),Z4277,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1394,(R (R Z4875 u63 63) u78 78),Z1394,Z1394⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5495 u91 91),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3203,Z6737,Z3203,Z3203⟩⟩,⟨⟨Z523,(R Z4420 u63 63),Z523,Z523⟩,⟨Z1729,(R (R Z5109 u22 22) u86 86),Z1729,Z1729⟩,⟨Z2665,Z5699,Z2665,Z2665⟩,⟨Z3583,(R (R Z7021 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4647 u63 63) u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1959,Z5231,Z1959,Z1959⟩,⟨Z2806,Z5804,Z2806,Z2806⟩,⟨Z3826,(R (R Z7286 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4182 u22 22) u86 86),Z7797,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u95 Z1169 95),(R (R Z4810 u78 78) u91 91),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2162 u46 46),Z5410,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2999,(R (R Z6346 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z339 4),(R Z4311 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1439 96),(R Z4895 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2461 47),Z5537,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3353,Z6782,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z577 68),Z4536,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1802,(R (R (R Z5147 u22 22) u63 63) u86 86),Z1802,Z1802⟩,⟨Z2703,(R Z5728 u109 109),Z2703,Z2703⟩,⟨Z3641,Z7071,Z3641,Z3641⟩⟩,⟨⟨Z873,Z4700,Z873,Z873⟩,⟨Z1977,(R (R Z5276 u63 63) u106 106),Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R (R Z5831 u63 63) u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3866,(R (R Z7352 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4210,(R (R Z7848 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u57 Z1248 57),(R Z4842 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u111 111),(R Z5443 u91 91),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3072,(R (R Z6492 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4365 u63 63) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1527 96),(R (R Z5066 u22 22) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5559 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3428,(R Z6879 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u15 Z615 15),(R Z4570 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1837 4),(R (R Z5175 u22 22) u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z5751 u63 63),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3713,(R Z7148 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z966,(R (R (R Z4752 u22 22) u78 78) u86 86),Z966,Z966⟩,⟨Z2026,(R Z5315 u91 91),Z2026,Z2026⟩,⟨Z2908,(R Z5859 u63 63),Z2908,Z2908⟩,⟨(R Z3984 u78 78),(R (R Z7433 u64 64) u128 128),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4245,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,(R (R Z4859 u78 78) u106 106),Z1319,Z1319⟩,⟨Z2273,(R (R (R Z5472 u63 63) u91 91) u106 106),Z2273,Z2273⟩,⟨(R Z3103 u128 128),(R (R Z6670 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4392 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1643 96),(R (R Z5086 u22 22) u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2608,(R Z5583 u63 63),Z2608,Z2608⟩,⟨Z3543,Z6935,Z3543,Z3543⟩⟩,⟨⟨Z669,Z4611,Z669,Z669⟩,⟨(R u53 Z1888 53),(R Z5208 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),(R (R Z5778 u63 63) u106 106),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3763,Z7191,Z3763,Z3763⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4770 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2059,Z5358,Z2059,Z2059⟩,⟨(R u121 Z2931 121),Z6062,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4041 u78 78),(R Z7562 u46 46),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4156 u22 22) u86 86),(R Z7728 u46 46),(R u65 Z30 65)⟩,⟨(R Z1150 u31 31),(R Z4796 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u57 Z2091 57),(R Z5389 u63 63),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2951 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4286,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1403,(R (R Z4880 u78 78) u109 109),Z1403,Z1403⟩,⟨(R u47 Z2402 47),(R (R Z5502 u63 63) u91 91),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3208 u128 128),(R (R Z6747 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4478,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1738,(R (R (R Z5114 u22 22) u63 63) u86 86),Z1738,Z1738⟩,⟨Z2669,(R Z5706 u63 63),Z2669,Z2669⟩,⟨Z3591,(R (R Z7030 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u96 Z803 96),Z4666,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1964,Z5255,Z1964,Z1964⟩,⟨(R u53 Z2818 53),(R Z5813 u63 63),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,Z7295,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4188 u22 22) u63 63) u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1189,(R Z4815 u78 78),Z1189,Z1189⟩,⟨(R u47 Z2196 47),(R Z5416 u63 63),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3013 57),Z6381,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4325 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1470 u31 31),(R Z4899 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2491,(R Z5541 u63 63),Z2491,Z2491⟩,⟨Z3373,(R (R Z6792 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z586 68),Z4541,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1814,(R (R (R Z5152 u22 22) u86 86) u106 106),Z1814,Z1814⟩,⟨Z2710,Z5734,Z2710,Z2710⟩,⟨Z3671,Z7087,Z3671,Z3671⟩⟩,⟨⟨Z888,(R Z4706 u63 63),Z888,Z888⟩,⟨(R u47 Z1986 47),(R Z5288 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2880 u64 64),(R Z5835 u109 109),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3875,(R Z7373 u46 46),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4217,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),(R Z4846 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),(R Z5455 u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3076,(R (R Z6530 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z387,Z4373,Z387,Z387⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z5072 u22 22) u63 63) u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5563 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z6899,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4582 u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1853 68),(R (R Z5181 u22 22) u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z5758 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,(R (R Z7162 u64 64) u128 128),Z3726,Z3726⟩⟩,⟨⟨Z970,(R (R (R Z4757 u22 22) u78 78) u86 86),Z970,Z970⟩,⟨Z2030,(R (R Z5319 u91 91) u109 109),Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z5864,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z3988 u78 78),(R (R Z7452 u64 64) u128 128),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4250 u63 63),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1335,(R (R Z4863 u78 78) u106 106),Z1335,Z1335⟩,⟨Z2278,(R Z5477 u91 91),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R (R Z5092 u22 22) u86 86) u91 91) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2623,(R Z5653 u106 106),Z2623,Z2623⟩,⟨Z3555,(R (R Z6958 u64 64) u128 128),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z706 15),(R Z4620 u63 63),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1907 117),(R Z5215 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R (R Z5785 u63 63) u106 106),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3780,(R (R Z7201 u64 64) u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4776 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2065,(R Z5363 u106 106),Z2065,Z2065⟩,⟨(R u121 Z2935 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4122 u22 22) u86 86),Z7589,(R (R Z4122 u22 22) u86 86),(R (R Z4122 u22 22) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4132 u22 22) u86 86) u91 91),(R (R Z7632 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1023,(R Z4782 u78 78),Z1023,Z1023⟩,⟨Z2072,(R Z5373 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2940 121),Z6118,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,Z4265,Z225,Z225⟩,⟨Z1340,(R (R Z4868 u78 78) u109 109),Z1340,Z1340⟩,⟨(R Z2291 u106 106),(R (R Z5482 u91 91) u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3158,(R (R Z6710 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4410,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5101 u22 22) u63 63) u86 86) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z5672 u109 109),Z2645,Z2645⟩,⟨Z3569,(R (R Z6991 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4634 u109 109),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1928,(R Z5220 u91 91),Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R Z5791 u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,(R (R Z7247 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4166 u22 22) u86 86),(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1156,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1156,Z1156⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5396 u63 63) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2956 57),Z6254,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4298,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1419 u32 32),(R Z4885 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R (R Z5508 u63 63) u91 91),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3331,Z6764,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z557 4),Z4498,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1763 u106 106),(R (R Z5136 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,(R Z5714 u106 106),Z2681,Z2681⟩,⟨Z3613,(R (R Z7052 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z819 1),Z4683,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1970,Z5265,Z1970,Z1970⟩,⟨(R u117 Z2835 117),(R Z5819 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3840,Z7305,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4195 u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u96 Z1217 96),(R Z4820 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,(R Z5422 u91 91),Z2219,Z2219⟩,⟨(R u121 Z3028 121),Z6425,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4345 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u95 Z1476 95),(R (R Z5057 u22 22) u86 86),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2502 u111 111),(R Z5548 u106 106),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3415,(R (R Z6847 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4552 u63 63),Z599,Z599⟩,⟨(R u4 Z1825 4),(R (R Z5159 u22 22) u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2717,Z5744,Z2717,Z2717⟩,⟨Z3684,(R (R Z7117 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R Z915 u86 86),(R Z4719 u63 63),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2004,Z5300,Z2004,Z2004⟩,⟨Z2895,Z5848,Z2895,Z2895⟩,⟨Z3881,(R (R Z7387 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4229,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1290,(R (R Z4851 u78 78) u109 109),Z1290,Z1290⟩,⟨Z2254,(R Z5460 u91 91),Z2254,Z2254⟩,⟨Z3093,(R (R Z6566 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z418 65),Z4380,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2582,(R Z5571 u63 63),Z2582,Z2582⟩,⟨Z3495,Z6910,Z3495,Z3495⟩⟩,⟨⟨Z655,Z4597,Z655,Z655⟩,⟨(R u68 Z1862 68),(R (R (R Z5192 u22 22) u63 63) u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R (R (R Z5767 u63 63) u106 106) u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3735,Z7173,Z3735,Z3735⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4762 u22 22) u78 78) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2044,(R Z5332 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z5869,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4013 u78 78),(R (R Z7488 u64 64) u128 128),(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4142 u22 22) u86 86),(R (R Z7666 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R Z4788 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2078,(R (R Z5381 u63 63) u106 106),Z2078,Z2078⟩,⟨(R u121 Z2944 121),Z6170,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4273 u106 106),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1363 u31 31),(R Z4872 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2320 u46 46),(R (R (R Z5487 u63 63) u91 91) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6732,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z493,Z4416,Z493,Z493⟩,⟨Z1712,(R (R Z5106 u22 22) u86 86),Z1712,Z1712⟩,⟨Z2660,Z5693,Z2660,Z2660⟩,⟨Z3577,Z7014,Z3577,Z3577⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4642 u109 109),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1952,(R Z5227 u109 109),Z1952,Z1952⟩,⟨(R u117 Z2784 117),(R (R Z5795 u63 63) u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3806,Z7276,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4174 u22 22) u86 86),(R Z7764 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u95 Z1163 95),(R (R Z4807 u78 78) u91 91),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R Z2159 u46 46),Z5406,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4305,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1435,(R Z4891 u78 78),Z1435,Z1435⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5532 u106 106),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3341,(R Z6775 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),Z4529,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1787,(R (R (R Z5140 u22 22) u86 86) u109 109),Z1787,Z1787⟩,⟨Z2697,(R Z5724 u63 63),Z2697,Z2697⟩,⟨Z3635,(R Z7064 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R Z4690 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,(R Z5270 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2845 117),(R Z5825 u109 109),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3860,(R (R Z7342 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4200,(R (R Z7842 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1235,(R Z4838 u78 78),Z1235,Z1235⟩,⟨Z2230,(R Z5427 u91 91),Z2230,Z2230⟩,⟨Z3052,(R (R Z6448 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z371 68),(R Z4358 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1507,(R (R (R Z5063 u22 22) u86 86) u106 106),Z1507,Z1507⟩,⟨(R Z2506 u128 128),Z5555,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3422,(R (R Z6873 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z4565 u106 106),Z609,Z609⟩,⟨(R u4 Z1833 4),(R (R (R Z5168 u22 22) u86 86) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z5748,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3707,(R (R Z7136 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨Z935,(R Z4729 u63 63),Z935,Z935⟩,⟨Z2013,(R Z5311 u63 63),Z2013,Z2013⟩,⟨Z2904,Z5855,Z2904,Z2904⟩,⟨(R (R (R Z3978 u22 22) u78 78) u86 86),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R (R Z3978 u22 22) u78 78) u86 86),(R (R (R Z3978 u22 22) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4238,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1305,(R Z4856 u78 78),Z1305,Z1305⟩,⟨Z2266,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2266,Z2266⟩,⟨(R Z3100 u128 128),(R (R Z6650 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4386,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z5083 u22 22) u86 86),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2602,(R Z5576 u63 63),Z2602,Z2602⟩,⟨Z3538,(R Z6928 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z663,Z4606,Z663,Z663⟩,⟨(R u53 Z1874 53),Z5205,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z5775 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R Z7184 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4766 u22 22) u78 78) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2055,Z5338,Z2055,Z2055⟩,⟨(R u57 Z2928 57),(R Z6016 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4030 u78 78),(R (R Z7521 u64 64) u128 128),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4150 u22 22) u86 86) u106 106),(R Z7693 u46 46),(R u65 Z27 65)⟩,⟨Z1132,(R Z4793 u78 78),Z1132,Z1132⟩,⟨Z2082,Z5386,Z2082,Z2082⟩,⟨(R u57 Z2948 57),Z6194,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4278,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1396,(R (R Z4876 u78 78) u109 109),Z1396,Z1396⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5496 u91 91),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3205 u128 128),Z6738,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4470,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1734,(R (R Z5111 u22 22) u86 86),Z1734,Z1734⟩,⟨Z2666,Z5700,Z2666,Z2666⟩,⟨Z3585,(R Z7023 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4648 u63 63) u109 109),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1961,Z5232,Z1961,Z1961⟩,⟨(R u53 Z2807 53),(R Z5806 u63 63),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3827,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4185 u22 22) u63 63) u86 86),(R Z7799 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u95 Z1172 95),(R (R Z4811 u78 78) u91 91),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2189,(R Z5411 u63 63),Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R (R Z6348 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4313 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1444 u91 91),(R Z4896 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 Z2463 47),Z5538,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3355,Z6783,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z580 68),Z4537,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1805,(R (R (R Z5148 u22 22) u86 86) u106 106),Z1805,Z1805⟩,⟨Z2706,(R Z5730 u109 109),Z2706,Z2706⟩,⟨Z3642,Z7072,Z3642,Z3642⟩⟩,⟨⟨Z879,Z4702,Z879,Z879⟩,⟨(R u47 Z1982 47),Z5281,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2859,(R Z5832 u109 109),Z2859,Z2859⟩,⟨Z3868,Z7357,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4212,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u57 Z1250 57),(R Z4843 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2238 u111 111),(R (R Z5446 u91 91) u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3073 u64 64),Z6494,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4366 u63 63) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1530 96),(R (R Z5067 u22 22) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5560 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3451,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4572 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),(R (R Z5176 u22 22) u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z5752 u63 63),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3715,Z7150,Z3715,Z3715⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R (R Z4753 u22 22) u78 78) u86 86) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2027 u111 111),(R Z5316 u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2909 u128 128),Z5860,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨(R Z3985 u78 78),(R Z7440 u46 46),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1329,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1329,Z1329⟩,⟨Z2274,(R (R Z5473 u91 91) u109 109),Z2274,Z2274⟩,⟨(R Z3104 u128 128),(R (R Z6672 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z440,Z4394,Z440,Z440⟩,⟨(R u96 Z1644 96),(R (R (R Z5087 u22 22) u63 63) u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2610,Z5584,Z2610,Z2610⟩,⟨Z3546,Z6936,Z3546,Z3546⟩⟩,⟨⟨(R Z674 u46 46),Z4613,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u53 Z1891 53),(R Z5211 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),(R (R Z5782 u63 63) u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,Z7192,Z3775,Z3775⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4773 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2060,Z5360,Z2060,Z2060⟩,⟨(R u121 Z2932 121),Z6076,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4045 u63 63) u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z4045 u63 63) u78 78),(R (R Z4045 u63 63) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4157 u22 22) u86 86) u109 109),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1151 u31 31),(R (R Z4798 u63 63) u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2093 57),(R Z5390 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2952 57),Z6238,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z281,Z4289,Z281,Z281⟩,⟨Z1404,(R (R Z4881 u78 78) u109 109),Z1404,Z1404⟩,⟨(R u47 Z2403 47),(R Z5504 u91 91),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3209,Z6749,Z3209,Z3209⟩⟩,⟨⟨Z546,(R Z4481 u109 109),Z546,Z546⟩,⟨Z1750,(R (R (R Z5128 u22 22) u86 86) u106 106),Z1750,Z1750⟩,⟨Z2671,(R Z5707 u63 63),Z2671,Z2671⟩,⟨Z3593,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u96 Z804 96),(R Z4672 u63 63),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1965,(R Z5257 u63 63),Z1965,Z1965⟩,⟨(R u53 Z2819 53),Z5814,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,Z7296,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4189,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1192,(R (R Z4816 u78 78) u106 106),Z1192,Z1192⟩,⟨Z2198,(R Z5417 u63 63),Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R (R Z6400 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4329 u91 91) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1471 u31 31),(R (R Z4900 u63 63) u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2493,(R Z5542 u106 106),Z2493,Z2493⟩,⟨Z3375,(R (R Z6828 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z587 68),Z4545,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1815,(R (R (R Z5153 u22 22) u86 86) u106 106),Z1815,Z1815⟩,⟨Z2713,Z5736,Z2713,Z2713⟩,⟨Z3674,Z7088,Z3674,Z3674⟩⟩,⟨⟨Z905,(R Z4707 u63 63),Z905,Z905⟩,⟨(R u47 Z1988 47),(R Z5289 u109 109),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R Z2881 u64 64),(R (R Z5836 u63 63) u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3876,(R (R Z7376 u64 64) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4218,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),(R Z4847 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R Z5456 u91 91) u109 109),Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R (R Z6532 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R (R Z5073 u22 22) u86 86) u91 91),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5564 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R Z6900 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4585 u63 63) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1854 68),(R (R (R Z5182 u22 22) u63 63) u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z5759 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R (R Z7166 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z4758 u22 22) u78 78) u86 86) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2032,(R Z5320 u91 91),Z2032,Z2032⟩,⟨(R u57 Z2916 57),(R Z5865 u63 63),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3994 u78 78),(R Z7475 u46 46),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4252 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1336,(R (R Z4864 u78 78) u106 106),Z1336,Z1336⟩,⟨Z2285,(R Z5478 u91 91),Z2285,Z2285⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6688 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z461,Z4400,Z461,Z461⟩,⟨Z1659,(R (R (R (R Z5094 u22 22) u86 86) u91 91) u109 109),Z1659,Z1659⟩,⟨Z2634,Z5660,Z2634,Z2634⟩,⟨Z3559,Z6965,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z707 15),(R Z4625 u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1909 117),(R Z5216 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z5786 u106 106),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3782,Z7220,Z3782,Z3782⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4777 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2066,(R Z5365 u109 109),Z2066,Z2066⟩,⟨(R u121 Z2936 121),Z6101,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4125 u22 22) u86 86),(R Z7593 u46 46),(R (R Z4125 u22 22) u86 86),(R (R Z4125 u22 22) u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23610 ok23610)
