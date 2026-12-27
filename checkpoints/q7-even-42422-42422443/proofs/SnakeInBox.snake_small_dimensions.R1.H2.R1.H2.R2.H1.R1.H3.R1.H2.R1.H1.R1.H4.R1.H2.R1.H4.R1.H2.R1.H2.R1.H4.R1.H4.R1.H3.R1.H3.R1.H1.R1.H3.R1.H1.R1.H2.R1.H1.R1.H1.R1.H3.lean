import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 1026938369496236060) (lf 18144022470681) (lf 18144022470681)) (node (lf 47834058006599) (lf 1022398488668962828) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487591464) (lf 693632414249074702) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 981871586628550686) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 124809334931478) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1044956069761974292) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 14362386518) (lf 11879587985) (lf 11879587985)) (node (lf 105015105904783) (lf 8043708259921224646714) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106488855) (lf 124806381682736) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 990900780007997466) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776339) (lf 1035953267681312868) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 15435956326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701855) (lf 5682272791614206427148) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 120958090985520) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 10805772432) (lf 1117018059967332380) (lf 10805772432) (lf 10805772432)) (node (lf 5436416071) (lf 124803965763596) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 8560226076996030562318) (lf 909355) (lf 909355))) (node (node (lf 42333143965709) (lf 229383) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550758539) (lf 8043618180232095678508) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 124809334964250) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 16644104312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215841098488869093392) (lf 126457528238156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 138003474776124) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 990888685782564896) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944730714125) (lf 1035914782559158300) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 9150611993433217990732) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401457315920) (lf 990876589812301836) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 972881979425620030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 113260301500446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 693635712783958036) (lf 2056395) (lf 2056395))) (node (node (lf 43433863553039) (lf 1035914784640122910) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511141) (lf 112161863598126) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192781) (lf 138003474546720) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566565) (lf 972859989193064470) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 113258758144078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684927125) (lf 14630469716) (lf 12684927125) (lf 12684927125)) (node (lf 1117012018962432152) (lf 1022431477910601798) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2081020) (lf 7305793446681575456800) (lf 2081020) (lf 2081020))) (node (node (lf 34636831121431) (lf 13825064988) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819325087) (lf 9150621001731984375886) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 6936804511016068513804) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 120960775340120) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3457393) (lf 1253511) (lf 1253511)) (node (lf 3288670247) (lf 927828391100006430) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 1022435872601735188) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 7969786154746709934100) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 918829990421299246) (lf 2214731791) (lf 2214731791)) (node (lf 26941189349391) (lf 95665028595758) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (node (lf 66527500640313) (lf 990883187821690906) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 117656670568534) (lf 10805780629) (lf 10805780629)) (node (lf 171527639466008) (lf 125358956118106) (lf 171527639466008) (lf 171527639466008)) (node (lf 1126020317460381850) (lf 127558583386206) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 990893084097576996) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615247) (lf 1117004865827602460) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161633475) (lf 9371981935014948159574) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 5903624714399380570126) (lf 131407143297191) (lf 131407143297191)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 119853210615836) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 1022407284762116108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 7010483402019495477262) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 9371927861033094037534) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1022405086678351898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 7010456384819777716246) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 786437) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 981886980865081402) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215151126) (lf 1022425979412856888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 990910675612794906) (lf 2056411) (lf 2056411))) (node (node (lf 120409073901723) (lf 1144040758250029158) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124557991190806554) (lf 16912449648) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 7010438364923710062604) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 990906279579484216) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 1017906985415508131) (lf 139646433361948) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5973286981) (lf 1022401787338113038) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 6789077440436839301140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 783713205506916382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 117659287601196) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532684431) (lf 1044959918455324698) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 8560009908611962896406) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 139651667968076) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 1022431477373730878) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7969822190140798730272) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 33537319477269) (lf 11543085084) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423205656064000028) (lf 8412679181188222074958) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 827491) (lf 6936696424625011425292) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 990906280384790596) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 10847144904496058220550) (lf 10603986974) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 1044959917650018318) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6936696429023057936404) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 1116979577932939294) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577741) (lf 119858445107246) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 1022408385884373028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712114405) (lf 6789122479731647971354) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 117656670355540) (lf 3825410071) (lf 3825410071)) (node (lf 134152767963284) (lf 917588) (lf 134152767963284) (lf 134152767963284)) (node (lf 12765696389844703002698) (lf 1044959921408114758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 990900780410650656) (lf 3195139) (lf 3195139))) (node (node (lf 52231030448159) (lf 786460) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551866527) (lf 7516979284) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229092) (lf 990895281510252556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803))) (node (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 3825541157) (lf 9371873817837565493278) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 1044959918052671508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 990895282047123476) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1035923580733145134) (lf 3288473613) (lf 3288473613)) (node (lf 61027123601455) (lf 113262180548666) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 113643491687329514818043960) (lf 6936804518712649908250) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563942553) (lf 1144031962157006934) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262794264) (lf 138553095848026) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16913244378) (lf 639588119208902668) (lf 16913244378) (lf 16913244378)) (node (lf 3211535) (lf 990895283255083046) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282383) (lf 113256140750876) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 119854284406874) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 5903633721598635327502) (lf 1908841) (lf 1908841)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 125351037239324) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127008023044291) (lf 1022420478901846028) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 720654012013346830) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 11745468587) (lf 1144001175227203614) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1022413882771505178) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 693636812295585814) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 15301910628) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 8486529196882861523002) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748119) (lf 138003474743352) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 1044919782925385754) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 981871590588432522) (lf 10603446300) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911211163) (lf 8412643151291691417676) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641437727) (lf 5903651734897633214476) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244321) (lf 990906279847919676) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106501) (lf 3408225) (lf 106501) (lf 106501)) (node (lf 88255274378863047984037892) (lf 7600842271570151194654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1022408384407977998) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 5903651739295679725588) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 927828393583034398) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421184014633310388236) (lf 11543642156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071971074416656526) (lf 1022418281220735008) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056419) (lf 7231970436092025864214) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044749778950) (lf 963882479369502796) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 97318457376912) (lf 13825212494) (lf 97318457376912) (lf 97318457376912)) (node (lf 103971162662587912732344344) (lf 124807321206846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544365527102) (lf 7969840204539308245024) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478020867438799962132) (lf 927837185984806940) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16980091053) (lf 9371909873022863589454) (lf 16980091053) (lf 16980091053)) (node (lf 1859779) (lf 990879888347234316) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 936857580453101638) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 136350046027806) (lf 15503532199) (lf 15503532199)) (node (lf 13893214411) (lf 1022408384810631188) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 990879888884105236) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198828687) (lf 1144001175831429150) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304812884109) (lf 11677859886) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858316945) (lf 1022424878559035428) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007269) (lf 7305631313796454940698) (lf 2007269) (lf 2007269))) (node (node (lf 5972893717) (lf 139646903238740) (lf 5972893717) (lf 5972893717)) (node (lf 12416508055) (lf 14362083414) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825607806998102042) (lf 124808529166416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 990906277968871456) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 16643981340) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551768223) (lf 9150566962934502342742) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 990900779068473356) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 1384593) (lf 3424633) (lf 1384593) (lf 1384593)) (node (lf 7046897705) (lf 1116979577060229150) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1022408384944848918) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 990899680093700116) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 102263507550266) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 12483035194) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 1022418282294476848) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114361) (lf 7969840201240773361690) (lf 16712114361) (lf 16712114361))) (node (node (lf 50029859676187) (lf 125351037239303) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 917600) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034767) (lf 6493920523659648335884) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 846773493277622320) (lf 3195157) (lf 3195157))) (node (node (lf 105014031999119) (lf 1117005965339246620) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311491) (lf 1035953265466703968) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 990874390923231246) (lf 66528037642343) (lf 66528037642343)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 138546787385372) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466154191170060422) (lf 1022431474018287628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 990896381156114446) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 9060614149) (lf 13624369291) (lf 13624369291)) (node (lf 11745452195) (lf 9371981904228622581790) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 1022424877887946778) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 6936696430122569564182) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 1089648) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365777) (lf 117661435084876) (lf 26941189365777) (lf 26941189365777)) (node (lf 118761685926038) (lf 1022425979681292348) (lf 118761685926038) (lf 118761685926038)) (node (lf 16980549853) (lf 6936768493214165762080) (lf 16980549853) (lf 16980549853))) (node (node (lf 8043618172539877081226) (lf 963857187447488540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486385306) (lf 963882477960216652) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332690018385) (lf 7010456379322219577356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 120958896291900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 15369281699) (lf 8043618172535514284062) (lf 15369281699) (lf 15369281699)) (node (lf 15638012103) (lf 1022421578547707918) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 7305604288900155785236) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 963857190736281630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 963864884700430380) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 1022425977802244128) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 855766398881218582) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 963883578881130574) (lf 10671546515) (lf 10671546515)) (node (lf 12685090981) (lf 136353267253326) (lf 12685090981) (lf 12685090981)) (node (lf 136903762043033) (lf 1022435875822960708) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114833145) (lf 7969849211738563002400) (lf 17114833145) (lf 17114833145))) (node (node (lf 18144022454287) (lf 1035923578652311580) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 1026933971449806926) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 6936768482219049484300) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260721) (lf 972891875030270032) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 15503581351) (lf 918821191845249054) (lf 15503581351) (lf 15503581351)) (node (lf 13893198019) (lf 1022421578950361108) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 990882087907393556) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842271574581174406) (lf 11677319173) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 8486430111093989425198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791199888) (lf 124809335046180) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523800679) (lf 720660609083113498) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 117656804655190) (lf 10268893333) (lf 10268893333)) (node (lf 12349390998) (lf 136353804124246) (lf 12349390998) (lf 12349390998)) (node (lf 1126020867820241098) (lf 1044959922616074328) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227913) (lf 972865486751203360) (lf 3227913) (lf 3227913))) (node (node (lf 52228882882575) (lf 112156629106716) (lf 52228882882575) (lf 52228882882575)) (node (lf 13356277955) (lf 1144031961552781398) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 972854491634925580) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309885))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 8412679154799943008286) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1022424877619511318) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 936830092662407188) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 688133) (lf 14026940559) (lf 14026940559)) (node (lf 97318524477583) (lf 136351925076026) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 1022431476434206768) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835801273) (lf 990896381961420826) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85231410240267290920763402) (lf 7516979207) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399003) (lf 126459138850916) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701911) (lf 7674512144379207122956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 990906279042613296) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802187406) (lf 7516880924) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026930679425286276) (lf 139646433362016) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 6936669404126758780942) (lf 62129454227497) (lf 62129454227497)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 1035945568885194780) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687948871) (lf 1022399588180606988) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 8559982882616152113166) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 8412697169198452523038) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 138003474464790) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 5903651740395191353366) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 14362001415) (lf 14027071633) (lf 14027071633)) (node (lf 105015105872015) (lf 8412643141396086767674) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641470535) (lf 1044959919931719728) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 7969930273233320935450) (lf 1007675) (lf 1007675))) (node (node (lf 120407194820755) (lf 1144039658604183652) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 136354877866086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 5903633720499123699724) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 1044956071641022512) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 126451354222620) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1044959917515800588) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 972855591146553358) (lf 811083) (lf 811083))) (node (node (lf 42334217805837) (lf 1105948) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 138003474497562) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 16912523388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 13691125836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 124807186989116) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 792721501656055840) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025429) (lf 1116979577059786780) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 963883575726997582) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457315872) (lf 693631314737446924) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 120959030509630) (lf 3211559) (lf 3211559)))) (node (node (node (lf 122887) (lf 3506533) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 10603888670) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 124809334865934) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 8559982885914686996500) (lf 2056363) (lf 2056363))) (node (node (lf 43433863667727) (lf 1035914784774340638) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 113261375242286) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 124805307940896) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 120956346155030) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 1035941173053407310) (lf 1253401) (lf 1253401)) (node (lf 103366442385556) (lf 786516) (lf 103366442385556) (lf 103366442385556)) (node (lf 1117012018962432152) (lf 1022435875957178438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2081016) (lf 990899680899006496) (lf 2081016) (lf 2081016))) (node (node (lf 52229017165847) (lf 688156) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325179) (lf 9371981930616901648462) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 990893082486964236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277113) (lf 127558113624158) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3482023) (lf 1384583) (lf 1384583)) (node (lf 3825541159) (lf 8486430102297896402974) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 124809334915092) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 990888684977258516) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 927837189676056622) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 1135002771931267118) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107603027) (lf 1022420480646676518) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 6936768489915630878746) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 1117010364258517078) (lf 12416393365) (lf 12416393365)) (node (lf 171531867463704) (lf 126458467762266) (lf 171531867463704) (lf 171531867463704)) (node (lf 139103053766861) (lf 5903597691702104670220) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 990895283120865316) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282395) (lf 113255335444508) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 1144031961552912470) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999238) (lf 990873291411587086) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 1026940568519524380) (lf 53328528777233) (lf 53328528777233)) (node (lf 118211393167559) (lf 1022408384273760268) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 7674566188674247294990) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 3959791659) (lf 1026907583170740254) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 1130491477735243802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 7231817313704694988822) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1543675923) (lf 1089632) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1026922976333529146) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 1022431476971077688) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 972862188216320026) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868947) (lf 139646903238768) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 17046683760) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909873183) (lf 7969669056758351577100) (lf 52232909873183) (lf 52232909873183)) (node (lf 3522845) (lf 1044956072177893432) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1144050653250650140) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1130488178395004942) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 7969669061156398088212) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017453136196747268) (lf 10603446277) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656582) (lf 1022407286104293408) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111830139851395718072385586) (lf 990888685111476246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256524826167014998022) (lf 17046757502) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 797232803100295312) (lf 13825114190) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348761) (lf 124809335259198) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529118) (lf 990893083829141536) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537319477261) (lf 94565516541980) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 8486466157483194499150) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 7010483400919983849484) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 8560226106682844512324) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1171591) (lf 3211625) (lf 1171591) (lf 1171591)) (node (lf 10847144907794660253702) (lf 125354929586206) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107537483) (lf 1022401787740766228) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 7010483405318030360596) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590043142) (lf 1134993976442454046) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 11677728814) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1022413883442593828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040053) (lf 6936696432321592819738) (lf 2040053) (lf 2040053))) (node (node (lf 5972893719) (lf 119855693643860) (lf 5972893719) (lf 5972893719)) (node (lf 134153036398740) (lf 16643981396) (lf 134153036398740) (lf 134153036398740)) (node (lf 12765696389844703002650) (lf 1022435876628267088) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260675) (lf 891800693458386976) (lf 3260675) (lf 3260675))) (node (node (lf 17044242358287) (lf 15301640220) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 1117019159478976596) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 846753702068322316) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440955))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 7046766629) (lf 963857187447930910) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 1022401787874983958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 846758100114833428) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 12482723845) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 12482936890) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 124809335062566) (lf 14430134419) (lf 14430134419)) (node (lf 13872496542763149099064) (lf 990893083426488346) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 119855693693018) (lf 14564139161) (lf 14564139161)) (node (lf 1515689) (lf 139652607492186) (lf 1515689) (lf 1515689)) (node (lf 138553297944780) (lf 5682263784414951669772) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244303) (lf 936839988267057190) (lf 3244303) (lf 3244303))) (node (node (lf 87421577519247) (lf 1026933971449659420) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926090784102505085681668) (lf 1144034160576036954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 7010438366023221690382) (lf 62129454243941) (lf 62129454243941)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 10625756950164884619280) (lf 126450683084828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023109831) (lf 1022421578413490188) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129196200) (lf 7010555459613533536270) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 11611234467) (lf 8486529181489698734110) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 1022418280818081818) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 8559982887014198624278) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 15436128358) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 1144016568390123578) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 124806918553656) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 990882088712699936) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 981886983952621714) (lf 918821190502694940) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004373065261226) (lf 963882476886474828) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 69825364418591) (lf 6493947545257412608012) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 936852082894962748) (lf 3277089) (lf 3277089)))) (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (node (lf 10773348921001831055364) (lf 9371729702649489375262) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 6493947549655459119124) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 927828393717252126) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 136350985551916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071971074416623758) (lf 1022420480244023328) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056403) (lf 990895282181341206) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 981896877879017548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318323159184) (lf 125358150811726) (lf 97318323159184) (lf 97318323159184)) (node (lf 103972048106303450790821912) (lf 1044959920871243838) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 115457101795695841518534718) (lf 990895282852429856) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478020867438799962124) (lf 963865983540641820) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150198956) (lf 981897974907617358) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 720652912501719052) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 8560226107782356140102) (lf 3457327) (lf 3457327)))) (node (node (node (lf 139271) (lf 3457387) (lf 139271) (lf 139271)) (node (lf 11745419427) (lf 138549069316126) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 1022413882368851988) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 720657310548230164) (lf 8389501029) (lf 8389501029))) (node (node (lf 6420178585566483398790) (lf 11543814188) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 136351119769646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912791199944) (lf 1022425978070679588) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523817079) (lf 7674566195271317061658) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 981902375437156438) (lf 3825475609) (lf 3825475609)) (node (lf 12819161239) (lf 125358687682646) (lf 12819161239) (lf 12819161239)) (node (lf 121510733439131) (lf 1044959922079203408) (lf 121510733439131) (lf 121510733439131)) (node (lf 3383707) (lf 936836689732173856) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 16912449564) (lf 52228882915343) (lf 52228882915343)) (node (lf 1144019321196232862) (lf 9371927891819419615318) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 990906276626694156) (lf 57731273252903) (lf 57731273252903)) (lf 3195197))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 1134993975838146590) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1022413882503069718) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 7674737328758622568468) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 13691297868) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155307) (lf 125356808634426) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972254741) (lf 1022420481317765168) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712016089) (lf 990895282449776666) (lf 16712016089) (lf 16712016089))) (node (node (lf 50031738724379) (lf 126450683084807) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 16643981408) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 6936642381429482881036) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 855780692532379696) (lf 3277077) (lf 3277077))) (node (node (lf 7010483411371519295630) (lf 1144027563506122780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840344261) (lf 125351842578528) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 675618015739559950) (lf 62129454243913) (lf 62129454243913)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 10805821592) (lf 139646433230876) (lf 10805821592) (lf 10805821592)) (node (lf 8486466157489704943750) (lf 1022435872064864268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 855762000834707470) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 102263507337244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 1144001175227334686) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 1022425977399590938) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 7010483406417541988374) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 917511) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 119860458373196) (lf 62125695688749) (lf 62125695688749)) (node (lf 972895731106496662) (lf 1022431477239513148) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549821) (lf 7010555469509138186272) (lf 16980549821) (lf 16980549821))) (node (node (lf 18143888236565) (lf 981871586225405980) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998013082) (lf 9371909871923351961676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 7305604284502109274124) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 7969930293024530235454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 11611218085) (lf 8412553054010376405022) (lf 11611218085) (lf 11611218085)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 7674539170375017906196) (lf 1958059) (lf 1958059))) (node (node (lf 918828891447050372) (lf 981871589245796382) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059301) (lf 1026915280557473836) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 1022431475360464928) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389599349) (lf 891795195900248086) (lf 8389599349) (lf 8389599349))) (node (node (lf 118208171532435) (lf 963883579015348302) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090965) (lf 138552290541646) (lf 12685090965) (lf 12685090965)) (node (lf 136354006221000) (lf 124809335308356) (lf 136354006221000) (lf 136354006221000)) (node (lf 17047716088) (lf 990896382364074016) (lf 17047716088) (lf 17047716088))) (node (node (lf 34636831121435) (lf 95665028186140) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 113257214640206) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 7674638245168773726220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 120960238469200) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335897) (lf 3375473) (lf 335897) (lf 335897)) (node (lf 8486285992611741450374) (lf 918821192918990878) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 1022424877485293588) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 990883187419037716) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574514024582) (lf 11678031918) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 9371873826633658515502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791167120) (lf 124805576376356) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800663) (lf 8560009910810986151962) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 1026938371710943318) (lf 10805780631) (lf 10805780631)) (node (lf 104465954029718) (lf 138552827412566) (lf 104465954029718) (lf 104465954029718)) (node (lf 1126020867820241050) (lf 15235514462) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260681) (lf 8560262115688654241824) (lf 3260681) (lf 3260681))) (node (node (lf 52231030431767) (lf 1026932871938015260) (lf 52231030431767) (lf 52231030431767)) (node (lf 13624713411) (lf 8486529212276024311894) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 120955675066380) (lf 131407277777095) (lf 131407277777095)) (lf 3350935))) (node (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 963857189192777758) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 1022425977131155478) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 990910675210141716) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 138550948364346) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1022435874480783408) (lf 1761367) (lf 1761367)) (node (lf 1121530463204868280) (lf 855768597904474138) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85232590831888008332066826) (lf 139646903238752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064487963) (lf 15301738596) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690001951) (lf 7969660049559096819724) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 936845485825196080) (lf 3227927) (lf 3227927))) (node (node (lf 855771900802154638) (lf 136347495596060) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026932878448541828) (lf 9150621013826612281444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 7010456380421731205134) (lf 66528037642313) (lf 66528037642313)) (lf 3457359))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 53328528793625) (lf 1117010363385823260) (lf 53328528793625) (lf 53328528793625)) (node (lf 98530627489893313900199942) (lf 1022401787203895308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 6493974567954688507918) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2885902347) (lf 3473789) (lf 2885902347) (lf 2885902347)) (node (lf 15637881001) (lf 981871587702292510) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 124804636852246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 6493947550754970746902) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 131404458746023) (lf 927843785336537146) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232641372183) (lf 1022420481854636088) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072827) (lf 990906277566218266) (lf 2072827) (lf 2072827))) (node (node (lf 102815008776331) (lf 126451354222597) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550600218) (lf 139653412798566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 6493929530858903093260) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 1044931877553291312) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 1117019159478976540) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1022398488803180558) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 120955809284110) (lf 811051) (lf 811051))) (node (node (lf 80999653353768227677749252) (lf 112155286536199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 113261241024556) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 124804905287706) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 990879889018322966) (lf 811091) (lf 811091))) (node (node (lf 10182981046451145187332) (lf 17046683653) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11216124826914795094032) (lf 136353133035596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 1044959920737026108) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 8560081971703559094304) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 1134993975837704220) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 8043744299713359953998) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457250336) (lf 6493974566855176880140) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 7674737355146901635140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 10846892702916925472774) (lf 117658348077086) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 124804099981326) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 6493974571253223391252) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 86870344990750) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 11677630510) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192721) (lf 137999447474208) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564565) (lf 1044917583902130198) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 1144027563976278094) (lf 1677910037) (lf 1677910037)) (node (lf 134153036562596) (lf 15301640276) (lf 134153036562596) (lf 134153036562596)) (node (lf 136354006106264) (lf 124809335324742) (lf 136354006106264) (lf 136354006106264)) (node (lf 2064632) (lf 8560172043696106668064) (lf 2064632) (lf 2064632))) (node (node (lf 34636831121423) (lf 14362001436) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911243935) (lf 117654187327572) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307497435301) (lf 7674692288364302270476) (lf 130307497435301) (lf 130307497435301)) (lf 3309881))) (node (node (node (lf 1646727) (lf 3506545) (lf 1646727) (lf 1646727)) (node (lf 7046766631) (lf 927828392173748254) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 138003474448404) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 990893083023835156) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 95666437783598) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 9371981913024715604014) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 1022424878693253158) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 990888685379911706) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 1135024762768031830) (lf 14563877013) (lf 14563877013)) (node (lf 1405189058262794264) (lf 14630649946) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 138553297944780) (lf 6493893502061884063756) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260685) (lf 990906278237306916) (lf 3260685) (lf 3260685))) (node (node (lf 88521357582479) (lf 963883575726948380) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042021443) (lf 9372062999808240975958) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071984270166999206) (lf 666610816484802574) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 119854284357660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023060679) (lf 1022413881831981068) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425576) (lf 7969714093854136991758) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 86868935573534) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 1022407285701640218) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 7674539171474529533974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 786439) (lf 1812111379) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 1035930175722487866) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038389123694614) (lf 1022435875017654328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 120956614590490) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868939) (lf 1144050653720461432) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 990874390789013516) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 990900782289698876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 94568603549726) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352521) (lf 1022405085873045518) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 990874391325884436) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017453136398098436) (lf 10604290078) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350157) (lf 11543511084) (lf 33538393350157) (lf 33538393350157)) (node (lf 936862535504150670) (lf 1022408385615937568) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 792716004097916950) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 927853682350473292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457409704) (lf 117661569302606) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769429) (lf 138003474792510) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 8560118000500578123808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 11677319196) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 963883577471844430) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 7674566187574735667212) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 120959433162820) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 126454441230366) (lf 11342766243) (lf 11342766243)) (node (lf 6107553867) (lf 1022405086275698708) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 7674566191972782178324) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 1134993976576671774) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812884133) (lf 125356003328046) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461164236816) (lf 1022418281489170468) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549861) (lf 7010483408616565243930) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 125353251864660) (lf 2214797333) (lf 2214797333)) (node (lf 12819308711) (lf 17046683732) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844702937114) (lf 120960238510160) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326211) (lf 8560181050895361425440) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870935) (lf 15435874332) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 981902372954128470) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 990896381021896716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473723))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 3825606697) (lf 86867861733406) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1022405086409916438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 990896381558767636) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 12483338298) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 117660227125306) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 124805710594086) (lf 14698569923) (lf 14698569923)) (node (lf 16712114409) (lf 7231970438291049119770) (lf 16712114409) (lf 16712114409))) (node (node (lf 1269787) (lf 119855827910746) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 15301640288) (lf 1515673) (lf 1515673)) (node (lf 16913244364) (lf 5903624713299868942348) (lf 16913244364) (lf 16913244364)) (node (lf 3260687) (lf 7969840213335401267248) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031895) (lf 1035941170838618140) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681079912863791333380) (lf 8486529214475047567450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 7305586271203111387150) (lf 66527500755045) (lf 66527500755045)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164750401552) (lf 7516979228) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7896134315035445444742) (lf 1022424876948422668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020815994978472) (lf 7674638246268285353998) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 9150611968144450551838) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 1022420479841370138) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 6493974572352735019030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 113263388508236) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1044959920468590648) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065690684) (lf 990883188224344096) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 981886983952621706) (lf 927828389891653660) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1126004373065261210) (lf 8412679180088710447180) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825364353055) (lf 6789095450437302304780) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326241) (lf 990910677894496316) (lf 3326241) (lf 3326241)))) (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (node (lf 11342749859) (lf 102265185058846) (lf 11342749859) (lf 11342749859)) (node (lf 14027399367) (lf 1022418280012775438) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 6936669407425293664276) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 86870344761374) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 138550008840236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071970524325265550) (lf 1022421579755667488) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 846759199626461206) (lf 1859795) (lf 1859795))) (node (node (lf 10671562903) (lf 1144026464464650316) (lf 10671562903) (lf 10671562903)) (node (lf 3959840803) (lf 126457662455886) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297584074776) (lf 1022425980218163268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114718399) (lf 846764697184600096) (lf 17114718399) (lf 17114718399))) (node (node (lf 1302559) (lf 981880382318559260) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 981897975981359182) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8560009903114404757516) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 972886377472131142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 127005338427555) (lf 139648580960286) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698520779) (lf 1022418280415428628) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 8560009907512451268628) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600770206283894702214) (lf 1026915281966759980) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 138550143057966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 1022431475628900388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 7969714100451206758426) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 117654187327493) (lf 5972959257) (lf 5972959257)) (node (lf 12752191654) (lf 126458199326806) (lf 12752191654) (lf 12752191654)) (node (lf 121510733373595) (lf 124809335472216) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 8560226086891635212320) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431771) (lf 17046683676) (lf 52231030431771) (lf 52231030431771)) (node (lf 1597507) (lf 1026938369496318038) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 936825694615896076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244349))) (node (node (node (lf 1384601) (lf 3473785) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 8043744273325080887326) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 1022418280549646358) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 990900779605344276) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 13825064965) (lf 10805715087) (lf 10805715087)) (node (lf 97318524510351) (lf 126456320278586) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308436063486623812) (lf 1022424879364341808) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712016057) (lf 846761398649716762) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738740763) (lf 126452897726560) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 16912449632) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 7010429357724455305228) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293461) (lf 990899681972748336) (lf 3293461) (lf 3293461))) (node (node (lf 720663361889681550) (lf 117653516222492) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 918844288368394372) (lf 126451354222688) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 5903651735997144842254) (lf 66528037642341) (lf 66528037642341)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 10805821584) (lf 1035953265466703900) (lf 10805821584) (lf 10805821584)) (node (lf 1646665) (lf 124809334849548) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 891790797853736974) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 229381) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 1022431474957811738) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 7231844335302459260950) (lf 958515) (lf 958515))) (node (node (lf 945840594210685075) (lf 1106032) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 62125695688721) (lf 13690994764) (lf 62125695688721) (lf 62125695688721)) (node (lf 118761685827734) (lf 1022435875286089788) (lf 118761685827734) (lf 118761685827734)) (node (lf 16980484285) (lf 7674638256163890004000) (lf 16980484285) (lf 16980484285))) (node (node (lf 18143888236557) (lf 86867861291036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 1026932871938179148) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 7674539165976971395084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260709) (lf 936853182406590526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 15369314469) (lf 837756399626174494) (lf 15369314469) (lf 15369314469)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 7969687075554907602964) (lf 1859787) (lf 1859787))) (node (node (lf 918828891648401540) (lf 86870344859678) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 1035922479812231212) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1022435873407041568) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131109) (lf 990906277297782806) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 981897977524863054) (lf 14429642899) (lf 14429642899)) (node (lf 12416491669) (lf 139651802185806) (lf 12416491669) (lf 12416491669)) (node (lf 119311374549144) (lf 124807723860036) (lf 119311374549144) (lf 119311374549144)) (node (lf 17047716088) (lf 855771896439357472) (lf 17047716088) (lf 17047716088))) (node (node (lf 52229017165851) (lf 12482723868) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216607263) (lf 1144027563506270286) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 990888684440387596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 1044956073788506192) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 7896134291938117009438) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1022425976996937748) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 6936768486617095995412) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 11677319175) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 9371909855430677545006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912656949392) (lf 1044959919126413348) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798679) (lf 7674584209669826576410) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1035945570965700694) (lf 12416393367) (lf 12416393367)) (node (lf 12752044182) (lf 139652339056726) (lf 12752044182) (lf 12752044182)) (node (lf 1126020867820175514) (lf 16846127198) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293449) (lf 120957017243680) (lf 3293449) (lf 3293449))) (node (node (lf 52231030431759) (lf 1035940071326973980) (lf 52231030431759) (lf 52231030431759)) (node (lf 14161584323) (lf 9150611998930776129622) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 1044956069225103372) (lf 131407277777063) (lf 131407277777063)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 9150548917749667250206) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 1022431474689376278) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 972858889681436692) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 688135) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 139650460008506) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775721031) (lf 124809335144496) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 7305793443383040573466) (lf 1024123) (lf 1024123))) (node (node (lf 85232590957989897477251090) (lf 139647037456480) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 34638576115755) (lf 136354743648356) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701903) (lf 990873291277369356) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 990910677089189936) (lf 3277079) (lf 3277079))) (node (node (lf 855771350710796430) (lf 981902372551442460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878649892996) (lf 127558583541864) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642281) (lf 7231817309306648477710) (lf 66528037642281) (lf 66528037642281)) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 53328528793617) (lf 1144031961552699420) (lf 53328528793617) (lf 53328528793617)) (node (lf 98531217785703672605851654) (lf 1022405085738827788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 6936696425724523053070) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (node (lf 1400875) (lf 9298140884738121613342) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1044959918186889238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 6936669408524805292054) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252850316) (lf 14630821978) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458745999) (lf 9150548933142830039098) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151174) (lf 1022424879901212728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 936833391197290522) (lf 2089211) (lf 2089211))) (node (node (lf 120407194820747) (lf 1144040758115811430) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178115550791936065562) (lf 16643981424) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938719) (lf 6789077436038792790028) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277083) (lf 990895284463042616) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 136347495825436) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 1022399588314824718) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 5903633724897170210836) (lf 614443) (lf 614443))) (node (node (lf 81000833945388945089052676) (lf 136347495137287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 11543412780) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 137999044821018) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 720658410059857942) (lf 811059) (lf 811059))) (node (node (lf 83572884127876) (lf 17046741118) (lf 83572884127876) (lf 83572884127876)) (node (lf 11216124826914660876304) (lf 138552156323916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348809) (lf 1022424880303865918) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975096895) (lf 6936804522011184791584) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 18143888187405) (lf 1144001175226662940) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423205656064114732) (lf 963883576398102606) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1859683) (lf 6789122472035066576908) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 8560181070686570725444) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 119857371365406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 137998239514638) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 6789122476433113088020) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370651179753903570950) (lf 86870479208478) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 117659421818926) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 1044959918857977888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980582645) (lf 6493974574551758274586) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797335) (lf 1144027564110495822) (lf 2214797335) (lf 2214797335)) (node (lf 134153036562580) (lf 15435874388) (lf 134153036562580) (lf 134153036562580)) (node (lf 1794139) (lf 124807858077766) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7674737335355692335136) (lf 3162371) (lf 3162371))) (node (node (lf 52229017165839) (lf 14630469660) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866543) (lf 117655261069396) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 7969840193544191967244) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 3288670245) (lf 9298086841542593069086) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 124804502634516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 7674692292762348781588) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 963865986695086126) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 112162668904506) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1022425978204897318) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466033208) (lf 792718203121172506) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 1144031962022789206) (lf 12416458905) (lf 12416458905)) (node (lf 1405189058262794264) (lf 136354072559706) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832845004) (lf 990869992742436876) (lf 14832845004) (lf 14832845004)) (node (lf 3162383) (lf 1044956070835716132) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282391) (lf 981897974504865820) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042054213) (lf 1026940568519573594) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 5682272792713718054926) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1144034160575987740) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486173379) (lf 1022418279878557708) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 990879888481452046) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 3959775243) (lf 1134993975838244894) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 1022408385213284378) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 990876590483390486) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 1106016) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 102262098362426) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748167) (lf 124809335210040) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 1044956070164627482) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 837756396002066460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399583387) (lf 7896134317226884448332) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364418639) (lf 675616916227932172) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 7969930291925018607676) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 95668115193886) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047094345) (lf 1022407284896333838) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 675621314274443284) (lf 2056429) (lf 2056429))) (node (node (lf 95117487743115) (lf 10603446279) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 125355869110316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 1022413883174158368) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 7969822184643240591382) (lf 2007251) (lf 2007251))) (node (node (lf 10256777027746147745798) (lf 112159112200268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97318457409680) (lf 119860592590926) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 104460249186366) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 7674692299359418548256) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10477894764999764770828) (lf 918829986595848220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 139100906021037) (lf 9298122896727891165262) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 7969714092754625363980) (lf 1892579) (lf 1892579)) (node (lf 3506477) (lf 7969930297422576746566) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 10604118046) (lf 11745435815) (lf 11745435815)) (node (lf 6107521035) (lf 1022407285298987028) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 7969714097152671875092) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198697611) (lf 1144001175697211422) (lf 113811198697611) (lf 113811198697611)) (node (lf 130303739076749) (lf 126455514972206) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858317001) (lf 1022420480512458788) (lf 114912858317001) (lf 114912858317001)) (node (lf 2072821) (lf 7231844337501482516506) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 136348368306260) (lf 3825410069) (lf 3825410069)) (node (lf 12819308695) (lf 119861129461846) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388194831515674) (lf 124809335406672) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 7969930276531855818784) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 917532) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 981902374027870294) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 990899679556829196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491))) (node (node (node (lf 1253521) (lf 3408249) (lf 1253521) (lf 1253521)) (node (lf 7046832169) (lf 86868935475230) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1022407285433204758) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751535) (lf 7674728321559367811092) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 119859250413626) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1044959919260631078) (lf 14698569875) (lf 14698569875)) (node (lf 16712114393) (lf 7674692296060883664922) (lf 16712114393) (lf 16712114393))) (node (node (lf 32437673631771) (lf 1144034161046044762) (lf 32437673631771) (lf 32437673631771)) (node (lf 2039993) (lf 15435874400) (lf 2039993) (lf 2039993)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 990895283926171696) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031887) (lf 113257214492700) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 1144034160576168026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 7969669057857863204878) (lf 57731273498665) (lf 57731273498665)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 88521290481808) (lf 136347495694364) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 1022425976460066828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 792711606051405838) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 9298185920734395400222) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 1022421579353014298) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 6789122477532624715798) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 917509) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 13690896460) (lf 26941189365801) (lf 26941189365801)) (node (lf 118761685926086) (lf 1022424880169648188) (lf 118761685926086) (lf 118761685926086)) (node (lf 14020088513050675347516) (lf 6789194540624220913696) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 981886983751221386) (lf 86867055984668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 8486466156383682871372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105784551419033653416149022) (lf 6936669403027247153164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 972880879913992252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 11611185315) (lf 7600896314765679738910) (lf 11611185315) (lf 11611185315)) (node (lf 14564270279) (lf 1022420479036063758) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 7010456383720266088468) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 963857190602063902) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511147) (lf 139649520484396) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 1022424878290599968) (lf 1712209) (lf 1712209)) (node (lf 137455329886418) (lf 990896381692985366) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 14429659287) (lf 113258623828046) (lf 14429659287) (lf 14429659287)) (node (lf 3959840787) (lf 13825343566) (lf 3959840787) (lf 3959840787)) (node (lf 136903762043081) (lf 1022431477776384068) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204511707326) (lf 7674701306558673305632) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 18144022454295) (lf 95663954444316) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576082975) (lf 9371927887421373104206) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 990882087370522636) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 990910679236673616) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335889) (lf 3539307) (lf 335889) (lf 335889)) (node (lf 15503515811) (lf 7600977379558972555294) (lf 15503515811) (lf 15503515811)) (node (lf 13758980235) (lf 1022420479438716948) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 7231862348601457147924) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 94565516541959) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 941365585509941392) (lf 1022435873675477028) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 990879889286758426) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 117656670437462) (lf 5973155865) (lf 5973155865)) (node (lf 12752191638) (lf 14362214486) (lf 12752191638) (lf 12752191638)) (node (lf 120410684874907) (lf 124809066037336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 990910676015448096) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 927853678659469340) (lf 34636696838159) (lf 34636696838159)) (node (lf 4765294659) (lf 117655261151318) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 990910674673270796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277117))) (node (node (node (lf 1646745) (lf 3506553) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 963857188119035934) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 1022420479572934678) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 990906277163565076) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 13825531982) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155303) (lf 12483166266) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623764) (lf 1022425978875985968) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16711884985) (lf 8560136011600552755226) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738707979) (lf 7516979205) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399019) (lf 17046683744) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690001999) (lf 7231790286609372577804) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 7969930285327948841008) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802187414) (lf 6443139100) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412634141899923931268) (lf 1117019159478976608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 6493947546356924235790) (lf 62129454227529) (lf 62129454227529)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 88521290481808) (lf 125351842578460) (lf 88521290481808) (lf 88521290481808)) (node (lf 4899528773) (lf 138003474382860) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 936826794127523854) (lf 909387) (lf 909387))) (node (node (lf 24740957921293) (lf 1089564) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758563) (lf 102266124582956) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 1022435873004388378) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 7305631311597431685142) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 125358016593996) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211594469526) (lf 124809335242812) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980353213) (lf 7969786161343779700768) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537319477275) (lf 1026907583170199580) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 112157703012428) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 7969687071156861091852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 990910678028714046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 15369347237) (lf 112160789856286) (lf 15369347237) (lf 15369347237)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 990876590349172756) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 86870479077406) (lf 1171471) (lf 1171471)) (node (lf 103915460059277) (lf 102266258800686) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412305) (lf 124809335013408) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 936831192174034966) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429708439) (lf 113258623926350) (lf 14429708439) (lf 14429708439)) (node (lf 16443187349) (lf 14362001492) (lf 16443187349) (lf 16443187349)) (node (lf 136354006220952) (lf 1044959921273897028) (lf 136354006220952) (lf 136354006220952)) (node (lf 17047716088) (lf 8560145022098342395936) (lf 17047716088) (lf 17047716088))) (node (node (lf 18144022421519) (lf 13690830876) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325103) (lf 9150611994532729618510) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 792710506539778060) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211577) (lf 1044949469739335760) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 8043708244528061857822) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1022431474555158548) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 7674638249566820237332) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 11678048302) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 990882088310046746) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 14630518874) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 127558584336488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 1044956070567280672) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 112157702848540) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161600707) (lf 9150621006130030886998) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 5682263785514463297550) (lf 128108608413863) (lf 128108608413863)) (lf 3195205))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 9371909846634584522782) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 1022435872735952918) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 120956211937300) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 1106004) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221903) (lf 7896134307331279798330) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775720983) (lf 138003474677808) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 990899680496353306) (lf 1040507) (lf 1040507))) (node (node (lf 85232590957989897477251082) (lf 1035953267547095140) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115739) (lf 139653278580836) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332689936415) (lf 666609716973174796) (lf 53332689936415) (lf 53332689936415)) (node (lf 3293463) (lf 972874282844225584) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 117654187327516) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 990876589946519566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p33002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c115839d0b7a1c44897c83f10e6220a896c15d00f544ae17b825a903320643bbc8790eed44a64248824a20f059c88351278a0224ea892c20f221b44343bd477190f61dc2891d10b0ead44863c88214a23f054c820511d821604b288dd11b0ade15c42b98bb0a237446c5de858317b1446e2c28589174d44665d9858f1799445e5e98577176d2e962bc857d174944565bb8b5f0b0a2d427adc7c10f6d1d867ad8760a227106425a5111809a013c1ae486790e6219c355481b90d6206a887c78d0ecf21e43b3510d90d61e42885c87b0ec1442609f8358a20f040403d5105809a440e0278358a203040c03d50ff80ba08c487ec7990ead1d6e02e875b103943ee3ac886b0ffd43e62328b1e8f3721ac3cd50f781f201ea413c16b00f5065636d858509ca152c41388390f9e22541c286210e65064e0ca8023032543d614583a1070943ce7e886c30c321c3a878c38521d21542877c4e707be1052876c35d06aa045c0ae8140a1d71c243428736a1d31f443ee8828a1cf1694802d005103d418e080821e902721cc409484f8c521a44831884ea1cb041403d50158e0605cc80a50e38fba1f42424c8631091222e44587c70e5b1bfc39686a30701438641885a2a1bf402443e50dd8d260c5418550db8c5e18ac1e78736a1b313942b78548a1af041426e90d580f20cca869d0750c8d1fce3f990d1910220c2828c5ab20a1433e36c86750e55433612c830ca19703dc06a50c98c7a1ad42af45d588061752863c65d014640027e4c70b1f920e620bcc1790f1a1e0e43c8782a18b1e4c861c75b00b93f263858645053e0a847e450c18f221f0643587c08f8b20b43e250bf89ca142285ec66f0e55214e4298628a17713b4017474f8e9e21fa85cc4bb0d2942de06884b0a16b0a541c950b38e160f1c3438736a163223440f47318dfe1cc2857c70b054206341cc50ad80e601dc10c50ab90621692854c413043920de33c87308ea31d4441b4fdd8e163f72853c2a1030a42961e0907287271c2c1c950a38a461422849c70b07820e5229fc65b21261caa29dc53b00ee14fa850c70b07921cda3d8c13f03ed0cbe82387b0865b0cbc038832ca13f1c2c1e18736a13b1c2c0c48fd2a13704fc1ae5099827e147222cc45d08b200ba2ecc5ab0bb1425e2d786810826179a84ac45120c1424e82b8714a12309e413985c8a11f16bc2d9825aa11b1d44413508b8b12113433c86ff0d2e1a6c39584d90a9142264408820a10f02640c5845f005d421622b8453005d420e39584d989b22082840c02b032141fe35b907d81320f8408d802ea0f70bdc1985079908e224283bc6a10e5541d62d885b3005d41ce385839aa0e31b6c2c7872aa0df22143fbc8630fed41b632884bb0892028c235506b8d2641a643f888110b9419e7e6885aa0cb194482986930f62418e446885aa0c319a4818505f8cde417637f872ca0b716b4366865f0b91416609f8356a0af411c445484790e6211a82ac28d05d9414e144831b05d921464288628a0a3100c2ec50458e6641141764ff98c522094431885287270f041c9461b9ff21cca170c61b0c4e1a54170849ca09f1384283504d89ce04fc28f472b8dfe1caa825c81f111a1fc2824c81f208f223443e47b390c61eca178c6ff051a0ee41788733208b1ecc4318892a087036c06c802300de0502820c36700ba1f0c3adc8590eb540fe35b811906ad40f61ec8416a077040411040b580720b1405a4211829a0434090821120731dc47adc87b0f1d05fe273855a82fb05fc005817c9e5b039c1064f25822a1ada78bcf2d1e2e09c47924f2d84da09bc7964f4fa0723d6c2178f4ea07310c42168f549e8f108c2168f46a06f00ec0b1807aa06b08941204f4d84ea09cc16a4f459972108465d4f419e823d3420f8f449e8310942158f40a06710cc21a8484a0631c2c14a8646a05f1a04816c4510c8d40ae1368360a0530a4433484550c8d409e028843900f540962d790238e0e1ada810c2cb202d407e80b80b70cd20b5280ec38d031d406e07d8216a033110c37a8612a02f00e405a479990f61e623f2c00d000208bc32b8232801f059c10f4007801e001c000805d080a1d543a9c8790fc91c5e3a9887d0e2d40561c386a90a9d404e221807a9fd31c247f4501180de14f2807c4e10a46141a806c6890969402e0c18187005d402644687c6a00f3fb42d05005911a20ba26cc74f111d134e269807309b1400e09f81fca00312e47ffc44908d53f1e7e385609ffb12e42d24fdf8cba3f7a7fdc6ff077219ec14687311ff33f8c1c24ff783ee0bec0fa4ff58a4616822e3c5ad0b8d3fce37f8679089a1cac35085489fe31bfc1dd816f073e0a2c1c24fef82ea0e227f6cfcd105d3fae38484e71fd3116c2ac4fd58e123f527f3c70b07253f9638f87409fc3160437f816f1fc21d4c43e87130d2e1a7439783831fc7223c3e4c8810f913f8637f87c711160e0c351872e9fbf028c15a4fdd85360e4a7edc43f0c253f6637f881f10421d4c3a7887d111e1c3c30b872a9faf05d4146854b0d520e223fec76710f21ff27eac45b1fa7139c2b04851910221427e8c70109c615227e7c3d908661b241fc4fcd911a222a7e5c3cb04353f262af8fc789da13bc017421d8b5e1a0c12c85e68437086c037821c9f8b15dc22484030935183603780750665182e30580790c19) (ReplayFast.packedGroup 6 0x45ea8d9c67f086e11142f151b1a11215228d7c6c322f946b62ea86e32357203c43643f38cc20fcc2e3518d8cbe4632895c3e9225546a604880d2a34f1d3c43751a58d7a17b437251a3850a184a870c523112e43828d0c7570f4e09128cfc5071026208a8cec7bb0ead466e04880da864b1d5c3dd8324a1eb195487a512ba256410a8ccc23f0689465e8248710a32b196c3884897a1121d3c44b51938d960d1a8c8c12f231f1ddc3a6518d8d9a171a8c5c09101a9462608b818ea30f112c4295185a00a168a8c1c5bb230313d48bfc80d108545f632c870e90d712e4435517b851a0e8c3889179a1be0e128bbc0f901b145ce3fd8824a2c714b42d051418896152289cc2830c1d44c62268548a25713d44048822a23b1afc29686e2a2271d5c3dd8326a20f139c2ac50f587d216ea879c5290dc543c61468388a1db0a0c30950d99026141a832c0f701b112b631c84aca0a70f6420c50458a4a1b8a821c44b1fa1407e0189138a03b1bf489850158e0643c2170c67d05c13fce37f90449faf0edc7eb4fef809645ca7f0c01f222514fe37e853e9f8f112c80a4fc5a22243b20cac7030329225e37e90f2911b0c6c832421183360842440c7091f8d21ee01c901e8bab1b742ea42f18cf60bc243cc3a31fc121ce2c48ff290e31c0c7f7486b8cee3f12434c5ab22c50e6e385839a8f8f06a43e34863808a4472430c04f22552166140910690af1bfc8a048558e0643d2429c70121b121363399052908b0134821483d811640721c2c703070916ee2d485ba824300cc0904231806a08c2119c035046508be01a822e87db00dc1f643eb806e0faa1f7c03707dd02a601880a8815700c405540a580620292053c031014d02b601880ac825f0114097412d808a04b2099c045026504c602281308257011409541238066048a062c0430189032602180c8818f010c06340cb8086032a123c047048d09260238248848b011c122412580660492125c0470495101e024840688130124204440580921012397c6ff0e5d175e2d585d6900f22044034839910220f2407c88d10892006446880e8e9721643a547e190b21f823d2c8590f491e7642c879c8ecb21643b247b990b21ee23b6c8590ed91fae42c88008fd321643f5477b90d61dea3eec86b0fd11e2e3ee878a902f20e440b480d907220323fcc8390ff11e2641c8788907f218c429482d90c62182410c87310e120264398808900721cc41f47db8fb6200a3f7c7db0fdd1f7e416884c8fb320b43ec47bb905a1eea3d3c82d0f4d1e7e416879e8e9321ec3a447d390f61f7a3d0c87b0fa51d1e43c87468ebf21e43d046ab90d21aaa314c8570c511d7642a862880bb1d7c02e47578eba01723aac75700b91d363aa805c802b1d3400a474b8e9600523a4c7490029186e1dc867b0dfe05cc146861a8fa31f443ee88970e650e0e2c683bb02ea0e0c35486ff070a189c35186210e66223c44088210aa120de37f883687031c0c1c043898e060e221c1c70307050e1e38183868e1f1bf438747158dfa1c52399c6ff0e651536380854c8aa31c042a845498e0215222a5c7010a95153e380854e8b7b16a42de45bf8b5216fa865c04b219543be02890ee816b03f405a50918b5a424281ec051207941c633c90709fa71c247e9417f8e1205fa81ac273206940661429018a2eb022c810425b809e096a20cc0510831106e028841a882f014420b441580a2105239bc7070e6d090601e82408abb1c242ae455b8e12156a2b0c7090ac1156638485588abf1c242af40bb807202ea05bc039016d08a62d98228824f00ec09340d78096035a06dc04b01b5179e2d785e6828301340a040d980960362069c04b01a5035602580d4817300e405c40bd807202f22e4c5ad0b9117362d685cc8bcb16bc2f245e38b5e178a1fbc03f07ed0fd601f83f487f700fc1fd43f9807e0fe21fec03f07f90e563858394872f1c2c1cb43998e160e622e5c5ad0b95173e2d685ce8e471c14391516180964582864c7092191423e027908e9f9f00fc7e747478e8e00528b9c0d3012645c604a8646a2df2e2456a831b156945b620c85b107be1ada8b5c6b7023a45928b4c63f05420a7c35b916789d213ac01751658c7e18f404d9074a2c719d42eb516181f2127c04a80d4a2bf0f0484d515da2ba014428e5157889212e424e4137826e455a889c02708ba444a8aec51d0a320f7c20b4e6d9b9a39b40d38f3aa2b705a411051598336069c6d051578a7214728aace7f034e376a8a9ced71d4a072c7075151803e00840c8514f9ce23bfc0d08dcea1a3294c5ba820313a51c5e37e871690773f3441d487fa1a221fa823c6fd208d453636086530e231bf4388514b814636c23d6c8630f5945262268fd0a28f068464451458806351a8a1cec71c8a06846d247138dfa1c4a15bc2b70c8d450627285850a95411e388888ba08e222a3fdc8630ff536a62c2872a9b2f1f1c6d481a11d951f1e0cd81a71b2d1c5e38b87c6a27f0784007513d8d9600ec01e836f069144ee12f8ceea247448c02e439b85ea0bec1cd513980ba448c056513780ce01ac195481f903e223441785a0a097412c233484190c6210229fc5730a7d44d6383870b05f60f4a3acc86b0eb201723cac803041e1f6c3ca44cb899643ee87d805ca26728bc1dc8a34a1fb017487e822ea2631b0432985a90692)) (q (ReplayFast.packedGroup 6 0x4cd636d84e51fb14cce8db872a8bab16ac2ea533182b60502997c70f209244c2996c81f22614cae8029162a34f1c3c8d386e2a6530f0c83945f384d617ca993d3150d214c9625b84aaa35b19c42d585f123594c8e3428736901f203c43e5321910a20b4348531f89ce145a6d4c6db1b5144863ac9120a63b17a4348509da13a06243229072a63717d4371502f8b5e40ba98cc4551fa54bee97d85bca62f062484947b581d20c84052910b0f694c56410885ea627046c2785311876a3f9a987c8411049210e3fc8842a61b181437d530b880641c42c788930ff6126a984d131211a221c38a53078ff22192982c66f0c9e130434853038bd20c5434950678cde1b4c2fa906720b94bd697a8892a6030d2c1a292ff82c6049a41cc83910b949ee93d8890a5fb17d42dd52fb907221ba97cc2dd05b208dc14b802ea5ef0e8c38a52f5905a1a4a41dc83b0b794bce1b78356a403198c90052158e164852833d0670d214bc6361870ea5df0f3c0a052ed9e4a4b62975c0e103720832974c1190d6d4b9e04480f3202e02dc94780d325cb114434490fea5c74b443a652e189e6048e0858122891f18ac31c8488890f123c318848688eb120c23a86468f2b03bc3ca84c6a5bf0a7c1cc52dd82420d8496dc7c50ee94b660b08126a5af174c12352d58cc61722969c0ef0f221ffc10784c7036a1244947502d87f20fd4330902ca5a31ddc3af812b048a06d416f80d2a59f00c4075874ca59b18cc322848aa597110c26e52b7888a4ada3ddc6d10b9d12ce3f78780895b12b425945f78cfe1cda191c7570f760c8a2f9c047006a088c2f982470ebe1e5c3a685f704614b2608284dca58f11f426e52c581fe136a961c07900ea14f291dc07524754b060b38220a57f01cc11052bd8c5618e424550ff8cd2486a2a1c1690a8517ce01a85f30bd643fa95dc07900e2136a95cc5eb07d94ade37c8612a56b044409352b382020cc403a8220a56303ec8ad52878c9a4a1a957c4250eb14ab608284db00f20cc2955c68304b21792954c6310c8a0b52953c667254b1b3c39152a388e211fc32352a184d200d4022814921854a7e0a8810b0a0204ba94ec9370b12252a94dc4a301ad4a66090800b01494a5e08981268b87170c1fc482b8eda20aa94ac08b016d4a4e04b8190a5231e7c3ba476980fe031c053910b0ed11e1609092490259032603f80c88ef7043c0bd812d0ef61e12125c7a704954a3e04480f301a94a36094816d017e072c0f9899c8e5b1c0c946883f0f9a224c396528d8d3e1a9c82e928b9fc60e02944c45b0ac14a1e835870ea50b1164923528384fa0902940c1bf028e49cc087876b0ef604b2009d0c300ba1df43f7812f0026101293fc42d0b3e03bc265527d89ce146293dc8210dc93e3e7cb8f8f0b3a3cc293cc6a3070149de087812aa4eb038c0708f1ca4e7020c063527181de0394702526f8ef604aa936c06f202d49ae2168d52a4d3088c12452678326047289ac0f705f644d47f75265a3fa032a301c7570fbe180a931cc7d09fe3542930c5230a522d2a92fd1670a31497614682eea0a710cc829525b9042224292cc223045d495e1618240a4ab1ad428c52538b8e0fcc82952518e161ada927c4e109ed493607d80bca4971a0412b85e6a4931dc43bc52478d02191a922c1cb1c11490e25c8b98a47f1c7c91f5241874a46563619194a47f0f0c1ca523d8a46168a2dfc6550b7d48ee0378330a4730efc14d9072a46f112c2364533a18614ca570c67b15c148d608d84f1004e0642299c81d0a6548ce12c835ca463045c0a0522f8d42187c2a4519386de464a913c829211a438c44a9226a45b01bc0934ff38cf63fca915c11f06be0d1a914c6810826178a913c3bb0e621cbc31086a3071148961de867b0e61488e361871290e30edc146882921c621c2910c36f0689487e14882d8a43b0a44187521b8522191a90cc4e30a9516fe1f485bea42f08fc1a55215a2d23f9a909c27b0661484610189cea41f1edc906c7c106d146663689198a41745a41cc51c98d024722904c661240f1b442e346238c461522902c089005d480e32d870e832b05cc0ca5201847e17221cbc2a1072d47fe2f485e4a18b431410651fd8eb21daa8fdc07900ea1512851c4e1214547e632282d8978f13942718bc6a3ef1134061867d093947d607d8488a3e701c403a8218a1a706340c5839121a541fe03983f6a0631cd483f90309eb73d6c19351f1881e00ba8f7c06f09b947b61c68192a3d73b040df8e22a3b70b3432351578b0219e441b84b923b6455a8f4c23f0cc6173a8f3c66107f14796361917d2092410a8f1c3ad0e4547861458384a3bf1a2432347cb90421f2a8eec4e109e921e61dd8878a3b707142d251d98d86148c389887f0b4543ee2178271099343ec26451d7a11a225439751d58da61aec7ec51d38ca61b0438751d18126036a8e7c2951fcd47360469016a39708dc16a51bd89c646f23c4c7890365472620984aaa38f1b0c36d85232382168a8e2c3dd07e93f667ec85490c32187c38790570e5546f636188971fb2152444791bca3873f8c39747dd8fba1ffa8e0c831105e1d3c7e686178e1e185c39551bf9f9a15248dec61f0e5546ee2f483ff0bc546e6846854aa36f415c38851b58d06178a406c80d110d202e32a85230d8a13841f484f508ce1fdc405517b82de) (ReplayFast.packedGroup 6 0xdc62d498586be16b42d7898492e30cf4115835f076216b42d78971058626164c28a13144a2fd28d2c0f705f60cc25fac9d1139627344e786bd0c961b5497d91a4942f352431a863d0b5e16cc12d82f9095e312424a89c09427284c60881a718ad284e0d48a12930b32cc6638c4d180e06b45124971867a1d6c1d88635054a25c41a68a1692e316bc38687d9198e32ec65c8cad195e174c3478b808fb325dc2d793cf18a2011c3ec8c5d18d2314c2e98421144a1a3c4c28bf504124e6a3ecc04701de00cc0a687d9144a10bc0d48cf30d1e444a3ecc14d006603bc6a4897108421f643ab4ce3869a487262cc01f00be02da5d1ca2519511d8635a85170c6a18f42558c4d197632e465e93851746330a3adc6670d5a0ec4391863f0ec21d6c62c833d05a9316633383b10d5a1c8c3b0875b0c7e0a0419e82db01fa31641984ccfa746049a62cc6350e862f9e1e6873692e7354c2cf8d588f6f1edc6928ca9190e31240cf928c8f6f18fc1cc85ad144a25cc3db8d17192a333c2db817317cd1ede2d6819f193232342db8b6c8ec3014431f85af0b6210d420c92c705b60b6401e827d020a4dc49ca807a8eb71ad42d785b10f6e105c20d84372792199c31f83b10ec20b642d785b10f6e105c2198437083a01cc20d86ad0e4618d435a93d127a631640459267279625dc27d93c70eb6331c626938527211d6e9e793bb01de1d6c62b8c691896067c5124c5199c633bc9e68c50a4cf011c0218c3098b316bc2d8841700e618d435a806d00a2499a3adc033029a1d6c3ac84f318b21e4464c93bf0376083a9e9c08901ad4f46186830b07964a3a3b0c6b50b5e16c43db8417086e1ab403c807308360ec431a863f054a0cc41a582c327924f4c9e882fb213603540488760a7a30c4c9e5c34f0a314f261a885188f6f1edc1a68635142f1cdc3a147b7892201441d893c927a61eda3b0c7611966331c6038c89034a28923b0d3bb02aa1d8451287c718ae284e0d58c008ec331a46998c2319521f1c0dd87608f6f0c541af85ad0b5e1d0c3db93d1279e4f2c6348d250352285c5098a11142a1b5433691a50c964c5434953cb850228949ea8c570356067c60093cb18954f5621780ef006605340d381a9033630446718c9501fa099494a875908c61ffc26353d380a21d0c9e893cf0b3a358463393cd1a454f461408cb3198e313451281ad0346301c64493cb807203f4045833120ea045c1e6835ca793199c35683b10e4618fc9e582d89e9f4f0c9e7859f1a3a4f346ac4cdf9e9e4f3c217842d1ab125de4bb8d0304c233ba4bbc26f04ca337a4b8d3c91a491ede023897119dd0c9e0778c6118d2314c193815512e21a3c3db89770eb10c9e0778c6918a61a3c19353cf9a36354c62f93cd835228929e5c03900a218d431e86b5096203cc0449267a0ea02dc2b19266a79306a41d453c7a78a32f4661859919754f169e28d4b0b3635429e2c59f0b3a355a9e1cc610b3e317a933c743213e1cdc1a783cf24cd4f060cd8ca4a77f32dc0cd8c988ec3039c0408760a77b0b9462453bb9ab2318464f819b14494ee66a793b78d1e33f29dac5f116f1419e32590669747124c27e8ba298b331642798d26a767078c0ef8356a76317ac5c353af825a206429847dd89fa1f729d6c5eb17054e462d685af16962d142f68b46943b17c42fa8a1c944b4e4451253ab937e270c1f489ca8ec302943b0820ea7531e343bb812aa74f192c97a53a588764dfa5f8d3a517e217d45fa53a58bda17c45f953a3804602da9d0c5b7196d4e462d793910be227329cfc14702591f863f0877ca73b01240228c7aa73703b488953998dbe4e5e2d685af0c154e560ae9254a72735543708d0ea71b4e3465f538fa71e16b42d78b810bda2dea9c8c5ad0b5e288c2f68a1ea71f16b42d785f10bea2de2908d211149d4e366a7859d1ab54e2e65f93899a9e167c6aa51838caa0fa48c1538789820fa469b5385996e13cc65e53838ade4e06272854aa6ff16b42d883f88fbf1f7c3ab537d88ee10ec1fb537b843629440b7820319114de613c8354a6c700ec9b153778b5e16cc1ab83590796096a513c06700d20882512c5ad0b5e28865108a270bd628929bac43b01fe11e426e5367983a069c6314b0f83ca0d5a586c5ad0b622c2e21e83f892f3059c033822092e716b42d78b0d161617ac58749718b5a16bc4b889730bd625e2963c0ff258d46768ce8320a28b16bc5b786350c7a1ad428b84ab16a24d9c8a28b30a6e305ac03d828126e14dce09e8358a6e309f416b536f81fe13529b6c25b06b14d9e4ba863d0d6a44642b0936726d229dc9b5c58f14c14da60c3818320e94d9e2c9935b8b2a2e9a4bac6350c7a1ad42d7804d009601444ba851f096a25649ad8940a2331c9488d9118a6cb351c6ab850119094d8e089808b20e94d862d685af26bf01dc03a860ea6bb01c4110535b8b1e45129acc10509b54d5e3668722a6ab19bc369905ca4031b44900475b8eb614c23eec42d0b32124c20287dd098d4d4e3ab87c520554d463158633061d4d3e1ec83f8a69b116c25845158a2a1ada9a5c0fd202d4d2614f8fe6a68f173c13f85c6a68b19a416d52fd8d7a4bf29a1c0fd020a1222378c6f10d6d47d608191f4a683384475381d71e794cfe026804b03f94cf60c4933ba0e64ce6322829f0542220299bc10122b5))) (q (q (ReplayFast.packedGroup 6 0x138c99647b781c230fa055c6670d5a0ec431f80ab0f6e4f341a340ab81560ec4193836f17ed02ae1d883270dbe16b42d780ab058632bc3ee8cb7006e2e5466386f504fe32c466f860f04da0da420e843908861f0c65c8cbb009203c48614b9581560b0c65783b10d5a0c9c152870d0bd209bc1b78b950df52e5e3478cba972b32c465986df0d5a337c1a3836902ca1ef43df92b5024e1ddc3d08c6d0212044c1d483a7191205bc09547dd81560b0c33386ad07624f5439140ab87620c9c66f836f0cce18fc1d882d9062a301c65986ad064e1ce431e86b50b5a16bc1528347196202ac65e86fb0bd244e421c843f088632e465b8cbb09120f5c23280eb0fba33cc09485010a362e5c5cd8b95173219b49d390ce81571b7c2d685b10de62c2c0b28cc7196e049c138811319120694040920d0ec632540558cbb08c61ffa66fc6ad19be0d1c658814919e74ad46364cdf867a1bdc62681511979325623280eb015931de0a2810b02552c960f481e506b91ffe22092c88fb320b441247d7a53234fc2138d528fab4dec89d8cdc8f730044117475b82aa0534630432787620a94386875b164a4e5c3ea83270fb21ffc5e5939b02a64f5c5128d03195209b407683a90fae1e843dc878f06424bac10682df189206d4628c0f3186f02240694bf5a75208325e5c667076216c42d686ad0e460fe41528c5727be4ad45e5819f258e2fd25e5cca9193231ac648842b008a2f2c34792c719392fd66928cf318ee346c94c868f008a2f2a3ffc7d907621ab43ad93e08fb30c9c592875b0cce0ec431f82db05b209ec9ee93e30ecb32540ce8c10864f0ec431f86670eca0c9c16d827b05b10c9e333863f07621d947a6825d00ea01c403185b10b5a1ab439187d507f24e5c59281ff0b5e0a94386929526c6118c23e8bf50a8a261413d93cf18a2337c7a780ef008e0c9c0a687590ffe131c24884170fb11d9635683b10eb61d9403093e88ecb1ab41d8875b0eca01bc9f447658cce0ec43ad8ccf0faa18fc9f5807b2226050c33383b10eb616c42d686ad0faa0fe49cb8b250c7e4fac15283470226059483a807d01221d949f693e51a4a345c6088d1d186e10c4138803701ce1b840219040a7cb06ac6118c1518362ffc218827127c94fb668281ab181d1d963b293d6a7d700f401c82da8fab1d6c35683b100ee1f549f4d297068d1d9638683a90fae1d945128c2301ce02929f2c0370dc2010c0709040a2271ab49f04ccf8c7e1ab416c9363068d1f5620e807700e64e5c592875b0cce1ab41d887230c7e0a943ea8c5727be054c9f282d927aa4f9c0cf8ca91922326413880ed006e333c23e92b5193a444c63553e782a61074039806d00ca34946798d1704e203b401b93e7016e41d423e81111a3631dc889c68f008a444a9f3c07725194f961d88b250faa1d6c35693e3192a06749f08c10a7c71ab40d5819f180a4f861618344a7bf34140cf8c928fab01e43ea93dd87624e5c592875b054a1c345128ca91a4a16b42d986ad068a0ea492b87d718461d949edc0e727b3020405247d587624e5c592875b054a1c349cd8153144a349468183a90faa1f0481553d7944a34929cdca251a292f2e5e5826d19e6067c6484d199a32067c64d4bcb82a64e6c0cf8cf31796345a9cdc153192232645e5c03727352c9635683b1164a2f2c95f875b068d4afe0b28544996b049c1a34bf78d5a0d125e5c6ad07621d6c5e5834697bf01dc95f4bcb964a14ec21b92b50d6a147a592c75b0cce1ab41d887230d6a16b42d785b30b620a9459293d507f201cc03b8079083a10ec21f843327ae21841fd8463090208846588cbd198e32b465c8cb50dc2174c95a8bcb17ee146c2918bdea7af1ab41d8875b27a34f441a353d58c7e16b42d8921d05b14f461ab92b582b24ad29e6d3cb02c240ec16c4b258eb60ec459293cd197a32dc2d685b30d5a00dc2148345068e08ec01e925727a204040b08220a7a316bc2d6860b196232cc6638c0702ae09c43708a25034a3224089812700c2056483a8c6d0122011461680df20814f3631a92b304361d0c9e4c3d10e6d4eee0ad8358964b1d6c33386ad07621c8c31f82d927764f2c65b8cb1197a16b42d7860b198e4f24370847d27222c941f48b7ca797058407d8220a79316bc2d6860b196232f46578cc719761a3c3708b86a7770ec43ad93958d5a0d1a3adc5ad0b5e182c333863f07621edc3ad538f88fa02da9c2c5ad0b6248729bdc26b04ca33229b8c037006a334294cc42f085634da87ec22321f9348e691819f1949315e62b81a9033e312a62bcc5703363252933c163252d32d66598cc7180e313465d8cad197a00c40d680eb015a011c132815122452c0e2d685b107f5285e07380ef183127763b8929892e327742f689da8f6f059c110810101f60b623adc6670d5a0ec4391863f0b5a16c43ad897105aa0b6c14080fd066226140b1921d26e2158c23e8743024e0f3408981111fce0d7417c81f316061edc9338d251952354c0cf8a16960718d431e84af0c7e3f9c2d68cb3198e32e46558cb7191230b465a8cbb0b6e0de424a8b02a6e3199c1d8863f12e20b6c16a898502c603f4667528d8046049a933ca25271e4dec57c521d89020fea4c2c6ad069525c63ad86670d5a0ec439186350c7a08ac19e8971130a11f407f84d3016e022425a4bf58066) (ReplayFast.packedGroup 6 0x142e292850aa843051ca10530b8cf24c2a95bc285256d494e3309252a1c315bc870512b8d8a44aa446c673111908460198210a927052ca495433884650ca880c04d220152b60a792eaa89711f4a2553d581ca4f5294cc0e925314f5e07293d6880f10ac203532d82964cb23b4c0df0ed14b860a592e0a5af099496b54ab84d208baa4bc0fd292d518e21c9462a89f0eb4a27544588ae5112468c15911a1496612f9258a5fb192c97e53db833a4f6aa54c36f06a9175633b85d48193037c064525784f6495a93ac0e524e949c6078927090d31b644344863828a218a430c27510c152460799490a73702249cd54a782c24a5a9a7c433269d4f4e07993d2a94b0f3c99151e98da247a281ec433207940d601e9034a9471a240688312a94350ec04c8198a93f0f0c7f35345847e47a42409344a3ef162c8fb549d82e61532a4dc8490bad52662228544904f0a04413549784f60b0c199433f82c60cfaa1bc3f5286e0fe2a4ac0ff01790cfe19f93e8a9271404087812ea9230224947868901a5523e34491a8a86713f42498404802701242808013000a000ca19548d80f201cc198548b808a052c3ac5207a40e0902a44c2650b6e088c11854878d9217225e5c0f701ae2f2c8b85485892e076406554838c6212c2a40c689095d51fe2cc8497098d51f613881570eb151ee093802327de08ec80b547981fa511aa3bc0f7235151d631d8645096951ce0818220a8e303fc23e9294a8df06e41d4401982ca0064093546d8c5618ec16a546b87b60fd2a34c10322b526161418984a8cf026404b8646a8cb040c26e54638bb6128420b542781fe509aa30c881031600baa2fc6590896119a880c15b220151769bd80f71fdd516e2248466a8b341a434a54578b6216bc35a851728ab10d420b545382c2085a188c7670eee031c005812a86130c4431d830885df19cc17754518c0a4aaa9abc65f26ad513e7f386cf289b18cc391544b8e1211fc04590c901195106a208484a893479c2454fcfa0ea3f3c35b54478116405a8d6c6dd0a4a46b2999c6bb266551160589443852e026a711ce231f7212547da54418cd2405c243543f83c61572a1ed0c3103a14d2125c24b0fd950ee08d86b6a87301fca1c535d80ea4d72a1cc0df014d50de33085c8a86b0af432354338efa04baa18c223048950be95180b68033008400c8165088201eaa16c43700f54f5604193d4a85700c40778147036e011416e5429886a128c20a542788f202daa12d0c30f26083aa11c42b0eb14e3e07f938ea843066c0db820ea813068404080eb2246502216ed0c30efa04aa169c2d30c660b72a0fc4fb025d5076097929f896610221f7c4f307ae4a7c3f083eea837008c80b5419a73e443410954178342501aa0ac43f07f1504e21c8418a823120405b5039824240e4106540f81f6405aa06c3d908660fd2a05c43d0a7950260758465014d501e04080a6a24b051c0db91250259501607a821ea80704ac1b394018f8a1dfa9ffc63109694ff60ef9230a7f7037c06353f9a5d205029fbc43708291e3e3c78214a7eb022407980b691a304440f88140919f2344467807aa7e7022c43d53f182264042957c049255d4fbe00c802100f5005e00b801f00f54f8e9f18126a7d33c9409352db8842124c26349dda2162772092d2db02494f9e03780730a894f9602281b721891356220810309a94f8e3658f24a7c30a1430853df83864e7a9eec6810bc90236046808f0c8d4f5e24b81c7018d170e21f85c2a7ab125406353cf83960b94062440787ae174c20353cd83de46a29d4c2c706594e9e0af9230a73703cc80b5395807203ec03d449f893e129432353878882137261bc41f07ae10141f587d30fcd2006256845109564af43448c368a171b5c27086bf0dce21b4400850aa54f0ec495344a9894e12a4323537b85ea0bfc323532d8a0204b2975c10d02414a6615580a8a503098c1b0520d808e45163ab91138f8a0d82124c7a70491404e1348360a02305940934f4f80e640426b5c25f044608ca002c7e9218600142024bcb81260bd406b4985820a404a3e3c0370852430a1d4c08301890c9e3e38d6b033e35ca055c6670b6616bc31f83b1130a008c1d483270222348c19e80ab05b22e541ac47658eca06ac0cf8c0481570c9c33383b1130a008c1d4863f1a460cf411d85ad0b620fec08980ab0b5e02dc161807301fe183c5e589bf1392270c4e59387139d348e16a82db01fa02da193c3b123260c9a1d4c3b1064e0ea41b793949a3314046434b959e9a21841ab43a98cce1ab41d88723130a008405583270e7218fc9f5863d0b5a16c438692b502262e547a786f7161605941a2823b075211f422082d9268601ea1d4c6ad068a08ec0b284630dbe18fc9f5863d0b5e16cc15284890fae0b0c059807b086e444c1ac825b26ee0d5c18183a906c6324c9ef8c35037226421b1c15306c50ea63df87c30f421fac1d48d19033e348c64e849301de1674263513b96da17ac5b75113a7ce34127a7c6ad1a352e5631f93eb0b5a16bc35686f50de60d1411d860f0872110c5ca4d1d9ab2166c6b04d1b86de1bea4c2c3b1064e1ab468d898519be464a4c2c6ad130a049c1b983449a371ab437a93611969337e093833d02ca1bea64ac09120e92fde07092809737327c2cf8c9c973334940cf8ca8972b4f148a28b768fbb)) (q (ReplayFast.packedGroup 6 0x41729b5c27304b54d6e9ad859326d54d6e9ad8a76abe70f2c1ab55f183f603448ae55ef89b24862af5c71f1d952eceaf595ef0b2a16345d955ef97d6162c5de55ed83f607dc04880d6abd72a44540858914c102a603f80df015157a613a832aa0531c1c3439028abcf0e3c32355e5879e1cdaaf1c3af239d57862b891852b89577e8c7812cabbb0eb49bc43c7875a0f1aaedc345067e0d2aaecd217067e4662aa8d4672aa1575e0d68d90abab0f3c82c55d3a7ce456aae8d1852431536e1d69357254e1b3c1d6944f0e460f2431994daab9f12f42b8932b2b89535ea6b955cab9b05a410f554fa9321114aa7450b82520d7c285521b8cfe178a8bfc6670156486a375c6bf0bea192cae686eb06be0d148bf8346ab9b21d44378841100e16f427b822b023e0d2aae5c43d07f957264168834a30314b435f95630bea460442086a110ea1b8aae3c03f007a173a8bfc11f045613dc8bf85bcaa0b541421f43c7878e3f728c0c6bf07d24604ab15005a00a410aae2c5712291570e1e785f6a7931a1c9e4512b89c644aaae0c3cf2b7f04fc0fd55bd86be53daaa2c4e12a8956eea6f8253210d56e622a848aab6f149482295b5ab2a13d2aabc23f0f76555c90b55b3878242940c29111030241d2ad8c63d0d6d56be218943caa6b54d41c355ad8a42568aad5c6250d4e0e02ad4c5e92b45569e094824306b9569695a92f2a607095498155a38d96346aad0c6610911567e2db83ecab3b1abc37d559b885e1d62accc1a11b61565e34484b0ab2b17a41f185c6ab271984a4355918cfa20faac7c19b09ed563602780510bcd562e12287a58f4a1df2a8fc66d2a3d56260c49518ab0f08941ac5585844a096aac1c66d0be21b542eb558187865482abfd10f041d55f633085c6aaf717c436a86e4a6530a5499455798da2482a9bcc3c326f1527e14a949eaaef0f742e1557588b61572ab9c4bb28b555c622d90b6a4431b2c910556f879648caab6c11f09ed55ae09f81f4aad316ac33b883ea1d343a41c2556789ce1ada822c6bf208953de35f94f6aacb1a2422d8646aac70fa497e55618116065aaafc3f9090d557612c8354aa2705cca89555b84b20d62a6bd2ab29ae0872aacc1e3042d555e1f1811f09f1555634484aaa08b1b5c822555381de4492aa8d43b032d553e03a8614aa9b12ec348554b8ce217d432583e909764bf441cc8390d21552695a81f6a3ff090c8ff4fdb8da208fc7ed55478cfe17928d5c24306be46aaaa2c52509ed550e38188231052219c871862507110fd621e83f4aa83138c226854eaa631c0c0ba844b2a61530614994c0aa7f00f401c82d297cf1a1c5f3443f8f7610fc2e4553d804e00ac0c74e13838e384aa9dd1e9240210fe21f83f4aa7311442455537a876066290bc6d1242d54d6353883eaa67028c32e82b2aa633fe4a89552f9cd237240d38f32aa5b197441f552b85020caa706cea303b23832a94c1ad1e65549e7078ea503b23d72a92ce271ca607646f05523852a0eac1cc55218756473a2a8c4e30b1611342a850b98ce242e2755cf8103863aaaa8fc5f10d25547699c8398aa371a1484f5519878641cc31d909eaa2f398c77281a11b79544e2719512aa2b3bac795819d1b85544e225854eaa23023405b4d239a46022c16d550f875e42d2a86c0fd0179542e31586390909536ea6d8398a89b51341cc55098ce61a4aa83c6050bc9541611c802eaa070efc7ee54fda9fa3c62840c027210154061e28fdca9ff3b1c0d28da4a9fb36e40ce8ee2a9f701743ed84c6a9f305c477254f78dae149437354f59e42398c0cd8ee49ccb399477581a11b8510460288411005d53ce13b825aa9e33fe42a754ef81fe511a7dac4031f6953b60af8140a9d70a0c19954bfa97e1562a74c0990116122aa73d43b03215396271854ea9c7041419954e187c213c285dc70b20e61adca1d818d2175537e18590cb06254d1e9a386130b8d4246848825aa6f33f9c31d8736a3571b5433685f10bae46ac37251a3890e122c01f90849fb717242e7843f1fb6468c9bc45d990921762a6ed23909ce06342768fc504a600ba85bc689216d3f1e14d83c520e518a62258629107e438c4128fc6a36336a427285852362223aa6dd4b71969536604580ba996b32d4089834b25060d1a65ad301048201d413e8cb4a9af0a1421c8614a3970a4c8e554d584b252ec1ae83550056534e0ae8140a6071a0c18593030bc953462f48692a99f04440a054cd8532094c11454cb8ca61b042de54c988aa1572a63c55b0aba13bc230802ea98b13b422f8558a98719a4246506188aa4182a60c237045152fe35a8646a5bf52dc96f527b8bea49ec9aa54bd850a185297ac66f0c964d542fa92f4a1bb1a0c95582590bd2437280ac58d02ea1cc439786210c3e1a8480a54bb843a4aaca5cc439082952de0128029032152d637f867b051a0ee441f87cd104a0e24354854ea96700941498d22a36f46dc82e53e5828e4f92942c5af2509482e385920aa1a71c2c86954a18c825282009c4230025500e0a49402999f18b4667400580920012984c57126114b760a792dca4ff055493f51698e1645a28b6c05122d93f5e3818fd6a68b1b449a254b180de4a5aa3fc42d28fd51f6218947ca3bb1b0c8ee5125821e4492a57c14720250fbe21183eea6671b4c999542b821e50aa9e7c083279d) (q (ReplayFast.packedGroup 6 0x5806068900ca8b712e4a2d53158bea4c6c98a95f8a64f19b42f89326abf319c425e8690abdf19b434855b58cbe1b3429686bf10122084ada55d987c617a48c65327a64e4472adbd0b12b8956d6ada911cab2b2dfc2fa8b8a8f0b042c3c250b98c9e42e2aabcb710ae62d92597cb2f0ae62cc2aa2c3d907ed45063529140aa8712f434a55358982193c34a552d8cde1a42283c6790a0d3ff62be8ffca75f052c9d755058d22565423454b3846e52ca98dc6bd26352e4625e84c1172146b638291aca02b12e480a54d78a52168280ad4d720010e0e1c18fe320293ffe051865d1ffd53e62b99140a9af06742d254bdaa86153a981c4130a3d3c9e2be84bd0b413ba633c858f0e6537066e08f27033a3ba297fc29106191e263c487ce8f571afc3d551798746586c0b79178a48315b42ac522b8ace536a8ddc6d12a091c5e1468716a35b1a248bf51ab847e47a424082d28e2f1c5c1c046578cae224a208c4110bcd41162c681712bde1caa7efd24102e2584a486c6bf2a89215e3158856921319343874857a57a123421d84da902b11542b195f92bed1fae014818e8fc3112434891bb093517662ec88148dd3139c2b086e902fd1bae14c930287131f441c446e988aa15b232bc7030516141a311c4550ac6441a283c4492a590ad636990bc832b0ad44e4819509c62bc428383b5077e0f04b138acb14922ddc33d858d02e21b4c83387328a0f141c5a8819515e20ad4b0c83ad1fba0e54565816d2bba2ddc33d861b90ae13646d44507832a2bc4b0c890f12160df636783ad24290cdea338196866b1c0439588910c46223a0cac6df0dd614ec15a89c916a205cc29286d7032a0ed419a91d716ed0cd64e4817306ea151c1e78a490326161c78541958dd62d4436b8525056a27240b9890d12121b7c29d84e30e02586435f85070b521ba45bb858510ae209441188291012204c410886721c613dc27a90bf066e0cd408f83e502521f841ce83b1032a186c1c18aad06fa2b2c63b865724661de45b787490cea113c41f47e18d9e56f41a346e9856a586436784e30d7e2dc432585f50fc220944118841101220842de84f70dd208ac08f835f06911f86aa093231661141e4e4817316a21b3c271854716da197c3f58b770b0a215c412882310521eb4404881321c613dc27a90bf0a0e0f8c20f83d70b9e47a41158aad073e0a2c7f88fdf18ee1f841f647eb8b5a272436783750e0a58049158aad073e1fac7848e438e3e3bc23f5d43b09e2009c0cb46eba08a0ad48d583b50dd62ddc3f58b708dd7586415a9045139205cc8d583cd079e29245b885f50a8e0dd40c9821b0b6a1b3c27186df235a0ec437585211c86182c97f851d081a177ca5e8358a5ff4ad41a783469c873c4477b8edb038606a474992b51c8546ae15a90450b6a138c35f86df25fe2ddc5b887eb244e0ee45248acb027e535c8d58b6ea5ff0ad44e481730b521c049918b711662192caa08671089a209441f828d25fb2f9c56550458d7e586415a92ff06ea151c4e48b6d16ee41141e683cf1492064c8d6922b8b5a1c141d895d8a35b2dc45658173155a0cb41cf831b29f21c7c77150458cbe05cc271870126462dc459895410ce2113441288231052202487187af155a0ec4aab47af873e0a2c3289534856b4bfcb0c82b516ee577457842b5ac321c0c3d782b516be2dc45bb8b51235a0f34565828d0ce617d432585a9208a21d4420882d107e558c97e8691088e2c741f184b70cca48aa8d6d1ad0f5f1ebc97fc7250dbe1d0a915c563090941b681a83588f5f2dc415a85f50b6a2d7cb0c86df16ee2f9c56584e70d9e581cb079025155a0cb4305831b1a051eae27095b6856b0ad45b6961916be4a9c1d8856325fd0ad615a96190dbe2bc41d693790e850ad65b686df0e862ab44e4839f05161eac2d68b5f2c32581c5b886510cbe1b3448787052c0213bc276922b163a10fca8280a30456118415a87af0ff241b459886850e3e519c2ae522b86ea2d7cb0c870508aa158c8d683cf0e6a49ec2ae51ada64617dc8d647abac32197c36685ad13922d7c36f93570ac61d0c9158b1d2c021eac2768fdf045610fab16c3bd20b957de33295f6abf31abc2ac51c387763fc42c991c2a5eb139c928527ba8ce063a915c8211012586435f960716a21384292922aa0cf13642a547eb8bea1b4c35f935524f64bd483388931122223c13680f11082208484492fd2ac61b8c214815706c257e43e187eb098d58ae43388230a9158a685b8645061d43160dc90c4a3570d5c8d5835c90ab0e8442a9194ac4f0f0c5785591889a5642886d10d0261436686c8890ac4b18ec16c562384a6537ab10c58514ed587ea81934904b558768bc8712ac370e8c38956198dbe1d12b0bc455220d585636b852509c2204c410850723764112b09d049243146b635f8b7116a22dbc8d68b30ac23192c41f553b8d5a16b481a8344a5ff54ec8cc921700564bfa915c4f7245653dab07c0ab2c0158364ec83e91421582e38f8ed690ab437c42a5505ab8e5412b04c56d1fd5581e38484e72c05581601e803b0695580e36786b6ac031b3c81154cf82b2533aaffc567254d420e8419042a0070f2c801522782ea1634913854a979b164c5e655fda11a410aafdc0fb258157e62c49148abef158c391462390ce422431151d78b0a475c42b55f58cf6) (ReplayFast.packedGroup 6 0x404a9550f7888243dab67c19516e55b362a596cba092488aaf8c57329072b2418d8aaaa13b18aca414979a13a04fc1e0801b24664f24036905912f257c437b873e92f30f044bc9058a13b006c29fc3ad2a05006e1e0801b22be416413b825b0bee4274b6486cb2c0a54841d6839d11a6241c46d891f124e248c33d86d30a7e242ab64c3c12d8f04fc97956c58cb21aec2f8932122f95b0e54f80a313794ffe31593fe9f7f1aec8d34f6b9f623dac39c85d30c263efab60c4e72d6d5a7e22d969ead7f1a1422884b4ad7b0194030853cad7719fcac656b9886e11042555601a16e5a74b0054c7a98a402ca6356b3ad6615e42c28be8ad672f5c2b98bcead5f1b1c92856ab95ee5aacb5696b32d5d5ade02680510a3d5aceb5988c717162a342be8a651faa0634462818b20ea5ad636592f4ad672e2c2c08b70ad63533c8c956afad5a5aac5c58b570b26293ab56caf72d5a062499f891926795ab61e08af6ad572bdc1e196a726462dc4527857f166d5aa62cc8f36ad4f562457b48ff91f623fc03d542d80a250b2b52c6670e451e261cf80a30f124782b51c4910aee12e42698fb8a3c30e7c8f051298d960ec41a34853889a214c8949050a08f19ec82356a186aa07b41ac4e1b8372386ab4fc6850969565e228959690d341e4434569d886a1062828c6dd20a156c638495b10ac15a6e365870909ce56c47e947338db21cca8ddc4ed09de18c48dd569988ba033425a5697863642e2b08c5a92c2159c61469670a51703fc96546118b5e16b43085047a08e5a5c34e928aad2f417434b9046ad2b1934388569384fe0902b48c29f20e55a3e04680b4a0a319dc82852178756548c90b926723315a36045802e9a470eac69150f18e12559a3e8c6a90d420ee43e890f0ad1707dc04881faad131b2c01e803b06915a1e5b596858ae22cf288bd11b222d576e36595daa377118422a91baaccb40d42f396650bc9348e36596051a455a0e36595e50c6a408a7cdc59d1f3547fe7b6871f1ef91c3e339864d0e1e22143d9831b109a47fc94356818bea17b45c0514d879a4c8a86fd0df22994ce61c893389a47348ca9150f38dae43caaa6c6712a99210e21c84168cab195442190f4835f1e2c0d74207840a081c8a25183a1ea210443a852d223a1a848c1567f8ca659aa8bdc3b722f5348e6919520abd303dc17c95e8976f15fc5db567d8bea19cc18d9286aac717a41ff921aa3bb23b446d888b113d20361f491af101a4772897d563225e46bab16c67b2c5955362fa954ca22704ac889877eacf711548058fd2a37f42c48df5663ab8a136626c9662acf314b40ca50c1a1820d8292dc6d3056a496c98d56779f46071471256758b024892b39c6db1409516e32992f09087210ca2d524f8a46493ab38c3b7070959be2c5966eab4f0ee4398527987760e12925c41326064724925813d08b11886398872f0c4249e2253c645094e0c4a286d5a70a19517e8e98883101222143fb84e307d24794a2f859909e959be8cb9148acdb15d476c530f852a0eac1c944f989c213e2300c893244913e629184f488db112c271865507d21bfc2d4930f208644ac412882310821fdc41f880921ea11b4233867509f209ac21780eb02a218022ecc12904861764286506f8c960fa483791aea097192c1f4844b20861304825523d8cde1cc243fc87f247959ae271932eacd312f4978887f1fe9599e2f58faa8f6b17e43da506fa0de55cab09d61325e11b3ea528b388d971b2c3678744a073053481c51f18d02095c25884ab019a47c27ebd0b120123f5ab32c43904fe1852ac1c64d25e1434e22a8560a10f12242b64d238722434c6918237210d0bc612182f0911719ec14683b90746222cb0d51a78daa19342f891a6901f1934ac1880f0e1d598e33c85890e55594e226965290172d245a285f516951f7e25c8449101518063ef8600acc31304803530fa0864c3c2df565f8d0a12aa8c4c09123115976255965b886e106291ec57b24795966048818eaa6f519ca9b565782020ccab2ac595106d594e33c91b0aca319bc8d8564f88b65802b26c4b90aee3fd2b24c5790db642f2b14c2992ac9497e2b991bca00715cc3988897111d21661138358881704fc34480d10796400c0fd96292c92094c127964d24be426404b840b061e21641ab564d82d201ec21b964b888212b2b24c3cb213558a6068868902060404b1456478d361c3ab22c0250052065a87ec25f21f9590e03f80c4ac830b14a3c563f8d6e50ec2a98196a84303dc198510f887a00fc02580f7104d0ea60df80e12842443c1d4523788961974051846b084e48da486c0fd066514962b7852510de21dc84488070ea24864486819b0b45477e14d91deac7b13942c19130a997532c89791d2ac77448c9ed5639889620fa1c1c3bb0705586e361961aac071c14b01559f8856567aa94c1a72a5155963849564a8ff0394a3f548581ca52129e7c0e3279d4cd62b993349dd31b6c77445bf8d8a16fa8bfc70522fd56ce31f95b2a1eb1b1487a52e3808e4b8a818c70b20613f3e0288fcea41b00d49065307a60e58de225846aac6b57b407b81faac671954a2d5155a2aa3d72312c8231052219c8718625070d58c62bd8f7eac5f422442947ab901220843d556278406030c2bf8e10ac1f197cae347f38fe61682a2dc3e928b5581e44287f728b5))))) (q (q (q (ReplayFast.packedGroup 6 0x31c25c820ea7c35ca41a78c788657468461d828105d61e640658ce504ee011c9dd80330b5a16cc92b80fd19a2097c9f082c52c820cac64c82df01064b0465b814d03721d643b580c4a7c316cc2d6925719a246840658ce505d61e643b886350c7e345c92c82a52696022c64c810d034604840a68145196e31e4a95834f06254686175877100964f8465b814d234200e4044907502125c6c68b81a9024146860658ce505d61e6413b968727764f8465b814d0c7a18b424491a12e3b02ac2b68d3aa343334412f80f705020cac16f91a0ad0f012c14082eb221616b42d9803d0482495c19c82a5182a345c0d689dd27b2051464c8c9518f14f860658167164a418a13bcd370b5a16cc07880e501d633d461d8c1524ae5c7466882a524b1032e9dd8d3704ee423c06580f101ca33d417c8c3aa77710749f040cb81960d4463c810b028a4eec019972d2321032e13b908f05be0d34693835118f216b42d997310efa1db4b438cf505f230ec0eb964301963054248849524ae34d466883e704d634fab43c5ad0b5e09bcb4342eb8ef20bacb98c351069a31e46938c7703b634f2b8cc41d0d6216bc3568d3908464954b8c53e18b5a16bc69b842d0fae34e437c93e0ae5f16b42d7868f2d0f5a1c69f42eb99ca1e8c31a85ad0b665cbc1a787372e6234fc13282eb048a088c668836f04fa0904055873e85d7349c16f82eb05c630ec67a828128415cc62d685af2d0d5cbe3bc8c79028a042c097972d9a7a5cae27d85af0b6213fc2828d392cb634d2b94c1b52e5230ec07b82fb279a32640db800f196d5ca60ec8d3cadb3011c1328754a777011c0228ce506a231e29b8c24326e204041af96d8a6e30d7c9dd51a1808e33449b8822323415c2e20e970b084a5c9eb738d34ae4b1ab4b6f8346ae47053c1b05721858a0cb2b8fc2cb27355c76044934aae37022405a53fbadbe5b7468b82a5035602929ebc07f0b5e16c49eb93fb1a6e124424c94551a695c668b68d34ae2f03840768c32a76317b49d85713ae2606dc0dc8c26ae2b1a4c8349694a8a703d4a29571398da072c6165711807616cc2d88091022600baa75c1f10239406e80d94eaae1b069c60453ed98e2321c2e98c7a9a0b341465881a927da4d8c62a4fcb9f962e2a935d70d197110c69358431085e352a935d26b1ab14df62d685b126f95c3e0b3903aae1b32b42e98cc6ae1710ac2188d38ae1334d42db8cd2ae0f0a04a715705a742331ab81c181030a41d2a0dd41b19f55c060f4800ea3071b148c156ffa56a5b8a8a3d1471897069c0ce8c4aadbb16b42d996dca6ef4b04110815b043601d49bb56fd980e32bc1558caaadf7090419c82d8adf3077c1ae56f798d630a40df8c88adeb09e412d56f3991a32441558c04a28f451c62656f1888a1842b77c275211d5bb667e8cd905563072b75c2d707655ba623c83f6adcf16bc2d885130831332666485b719c95b9610189d4adc716bc2d9835710c20d629d0d3a11955175e36e85d6adc3033425856db980631f42328c78ad0f1bd4305424f849e56561b78742a837314c2798cf4a76f4edc6af484384f2423a127c8430b5a093c2d986ad0e8202ac38f969306894d8635a86b10d5a079c0f1916aa03716b42d78ccf80e601c43074843849e16b42d9874101565a4c2d793610bd22e2c31e862d16fe2e145bb864b0cda210c667880310be1a4425b84c1090a2ca2667cb4d015616b45bf862d0d5a18f487a8b2906921214246812701fe506a421c5ad1086093a587c5ad108716c4a0a43e78b5e16c4421424f8e862e2c35686df0df60f9c12745f98e3e15621f3c5ad0b5e2dfc2f58b84849f333c5c58b0f18920f9c6638169049e340c2fc8fcb95ae0c6c55b45f98c6a18fc7e5830e849f0cb4080906306660f2c127835487cf010c68a85f919ba09a401a80e102a616b41f38b7e961f34542fc8cdd04d200d466785ad2036340c5878cc702a603b45bf892907cf2d34820841d07ce4dfc69f4b0f82d203d410f81e9161d4d4e2b78b6aa0372e6419645f98b5a16cc2fc827b0482333e055874097330bec17c83548bf31ab4aca83472db618fc2d6862d0bf20584b43903504e6423c16c96d1203517e63569595068e2e2c2d692b506b2013c81a8ccf015617e49a9937f087a1bec39e45f98b5a3c5c5bf89d50bf22e629a9c5ad0b5e2dfc5c28929124a2d342f58d151a06331c69f815301da0f9c9a956df8b5a16cc16096dd84f60902b68c6350c7e0f2c9bb81e5061d5a1e1aa835902b6079c31a863f07a65014186559586825b6c2d685b32d0e1cf4055871f048240d413d835506b25b441e581f12b2a340c9de8ad6ada301d4038821707a65b4465f939b26ce2752b43d6db007a16b42d986ad0df61d04055871f048240d413d83552d0e0d629dcd3b91abd2e5e6638b97195d5a1e03a806300f218f435a853d027e04f41e990750ab2356cb6880cf2d0e2ecab6dd6db075a1d02acad59517195b6e35683470c7e0e640898cdf0e855b6610b835503ce0d62b6bccd90b6e34eab6ac63d0b5a18b42d8843b2da7122c1fd563b996e305464c80e7029a58ea64ac11719295b4631a863f049e0c329ded3bd19dd587e9f395b38882136a90ac6cb2c0a48528afd0a712f256cc8af83c12222587c12b91672d931b2c928561fa2be0f0482c82772c3e0eb4b648744aa57) (ReplayFast.packedGroup 6 0x27fc5ea8ab9103a027c861825d045a090466842e380fe002462d86b50d5a05949f895b105c651cc65b42e38012316c1758c1502ca110429e84fb27e232640ef80e7224a0b8a175c47d0acd077e0ce80ad8ace11f460a407f80fe34dc69e800918b61ad4356859d0b3232dc69c93f105d501fe69e800918b618d431e86b50b5e16c403f8cb702c202b40da90ad043203d461d84b103a6076420b8c9918f2044c9f88517266102b60048c5b00fe32dc35a85311932044c9f88d39015a077c28c8b5083bf34dc69e800918b600ec31a863d009a32540ef8c3b0962125c53045318012316c35a86ad02da0baead882ea86c70794a0242eb8c7a18b496c85690ace008c055848923ea405a03fc00918b601fc0a382e3a56a31e203fcd3d1a6e01fc64c81bd01de002462d82130f1a1e443bb881b05c634e4808800918b604240888c792e564e7a171cd371a7a002462d842d045e5cac056811118f108be29896790a6902b669e800918b600ec31a863d0b5e16c427d972b09fa31e469a804d299e106cb70907480ff03bc0048c5b27e234e40aa80ad04261e443e0807f24ce341a056c00918b600ec0e181c718f230ec0268c9480ff05541b082711a7e4e641b1400980fe341c0a780ad001208bc67a82e3182a0bac65b93bf01da34eca388d371a7a16744dd8d270392430410949bb815a00241758cb70352345c1178cf501da01fc68393bf05c630540a789bb107a042408b8d3d18f2070cb959418937708bc67a82eb196e03b403f8d07015a00249df814f036a07b41098c791a7a1e34085972b0eee4f7a175c2e3182a03ec9bb42e3815a00240d081a7193232dc17181e304350b8e03f80ad001208bc0d08c99034e32dc1aa8277276647ca13bd08f2da2086a117c0ad001208bc60a81a7196e04049bb422f80fe341c01c80fd045e4dc4672804f04ea5b8c0ad8bdf00f508be0568009196e4efc0d496411a2d02b603f8d07023e09b41348cf52e4a3342004c0ad1a6e01fc683814f001231e40858121045e03c4b718cf4845f042c0228d3700fe341c0a780330b5e16c43b787730eee430c20e84211a6a507c20c400980fe047c3568009069102962d985b100725a32004c0ad1a6e0bac01982e300fe341c0a780091876010c3aa910b04ee1dcc026811f0c6a18fc2d685b30b6200f4b928cf502420424005810d005e32640458c15014a0a94b4990351a7e3394186868f05ca26ea004c2770ee6013403f8d07029e0024668803d192a4bac64c400984ee1dcc89f8cf5015a34dc17582e3009a01fc683814f006652b40908c990012004464a875500721e6460a82ab045d44fe03f8d07295a32640f58b9928ed0bae03f8d0701ba03c407280eb01de33d461d8c15196e4dc404481e519ca0be40694277815a34dc3ce82eb01e2039413b8cf518763394809c27509ab0be484742eb806602b469b82e300fe341c0a790c3001201fc96e8d0685c7107421684212e4e34e2056c0ad1932043403f8d0705c64b72056c0ad196e040c9bb40ad80fe341c0a780ad01ce038460a8c3b0072012c64a8d3d18f25cac0e18784815b01fc68380ad05c716b42d7825d04e234fc221860e815b01fc683814f05d608340568d27036a0b8c3b184d500fe047c356834889ab01fc08f8d07029e00cc2d685b30d5a0d1c1b092dd0f860424004800b0216430c41e8c792e16305469f80a5054a5a4a171c07f05c6341a175c07f1a0e047c0658cd12e4a33d4136879105c71f04b9140cb8f221f040a79012815b072469e407f9a7602b467a84d5196e03b4171814d019601fc1759471182a46844ee44d580fe040c96040ad80fe041405682e3258232da171c0cb00fe069c60a94711a7502b6065811f0b5a16cc35680ad182a495cb20834a815b01fc08280cb015a039c06f8cb7227e30ea056c2eb22160b8c056846309a949fe17d93cc89ab01fc08282812e3a0cca195c0ab0ad90b8e03f82a52e0d032e1718cb705d6442c64c80cb182a06841958cf502ce043403f87710c6a18f4090805502a20514a0b93d91a7231e423182a508821354b7384b52a560344831432b81d246849ec42e39932032c60a807f05d6442c9ed82a523425c1c67a40cb993204341758771019632dc9df814d0241032e03f80ff258101fe1758799023e00cc35a85b30b6234dc9dd80cb19ca011c13b832b19ea098403f8cb7029a0b8c693928305be0b9461d804b24fe4f3c01c80f3011200bca7580d2a79f49fc03f80cb19ca0cac67a8261008e4eec0198c15234258ea93fc32b19ea032c6728033008e0bac3cc827704c201fc65b814d1a6e4eec1718d2725060b9461d82df2e5e07bc9e6919b00e601bc248927f1a721bdc2a252839a6e5cbc9dd832486171c7c1d942e384c2011c171972f064901fe960832b19ea032c67292831a4e0b8c31a863f06160bac3cc8277221603ec07a8c151876468403f80a503423264b7c8c3b1a6e18d431e8d3d0962077424b8a30a507047c941806700be03ec07a936104354a0e0b380cb19ca0cac67a826105d61e6413b8047277600ccaac82171932079c0f48c79187605148fe93cea34316b42d982a505564a0c668432b86565c3c65b432ba34230ec1958c1500fe0bac3cc80cb19ca09dc02393bb1a6e442c019814d27f6069c668943904be1d643c8876b2d0e07149f08d26ad0f)) (q (ReplayFast.packedGroup 6 0x10bc1918b0d197a235c6578aff01e226ac3cd948b18da044483a80892dfa0d4492c8cac935714c46448763197e16b42d8921d07f6301c23180812531235e1918cbb009600fc2d985b111ae03ac6038089005e0444b718323009616c42d9803f1976235c0758c07011200bc0888c6d161a32f480980f70d6a16bc1409037086632e4935851b0a022d5246bc4d520260c8c6568047198e32ec2178cab04d600d446b87570f4e32b4663826b0b5a4d3c935926891af2c3465e814b19e50c8e6638cbb085e313463c8c0701d60c8c46b814f02a232c48878cbc91af13546559013195a088c0238cc704d600d401f85ad0b621d5488588d719123394a0b48d7a02632b407b804b0b6616c40488c95005e31b408492e2864732ec63c8c0701d63134663842f09aa32ac1358035009600fc31f85ad0c5a16bc2d986ad195e2e5cb7e82d71576235c55e93b113563254636814506460b7c58686fb06e243f412d8cac99cb118c1fd49ab980e451c4d54c99a0260d7263cd3f5090232fa57fccb1198e1ab429086e10df62bfa26accc709aa32c413893a5197610bc2d685b30b621ab45868cbd0df6055c3708aff2e4a495cb6f96dd0a62301c65982a507f64d3c64480eb08c632e40d28049203d2bfe5cb8b8689ab331c9d28cbb0b5a16cc13e833d04820ce46268b0d197a054465f84d509024fd226ac03319660a94217863f0c5a301c16c80eb035a2774b6c84d5195927b635a81e503c20472175c0090b5e0bac248903d26fe10ec4aa49eb97be4dfa3c2c1450f092796248857d1765278e248857d22310fde60b849918410bae17583f700124e942d685b10012505405f86350c7a16b42d78cd1095e278c6a443f785d602fc00486350c7a16b42d783ff07ee2c3c9d284af1aa6278e4f689eb0bd627ba3b4c5ad0b5e44e21fbc3ff05d602fc31a863d096e12bc1fb8009161a0ffc2d685b113c650543b449e3997a0ffc35a8c6d0a3614044f247698b5e27b42d689eb0d5a331c93585ed13e20d4437d43f78c7a0ffc31a80bf096e12bc17580090ed20fdc5868d5b07fe1ad46aa851709fa27921fbc5ad0b6212045ef83f68ed30024175863d07fe18d405f84b7095e1da458686b50a2e2ebc57f476980120ffc31e8635017e12dc25786b50b5a16c41fd8b0d13c6118c28b89e50ed2148c4f44769993e355c60d81d30ed12f066aa850119012bfe60a89e48b7703ecae642eb801216ec1758aff270a32fa57fcc89008602fc31a863d0b5a16c43568c070062451c06f81a5161a32fc6598cbd26fa334419d8f47197612bc65c83fb282a32c437d849508c6331c0ab86e117810bae2dd80bf001218d431e82eb19322c349be8cd1095e33d457f92b5182a25545964aff801202fc64c8cd118f233d431e937d0c6a12bc672800926fa2c3468381a11836306457f8c209a0f00249be8b0d18be319c6308aff892a2bfa67accd1161a1ad428b4ce5982e068462e4cd18b5a4d3a63cc00919324df464e80bf1936125464d863d00124df431a84af161a327c35a8517194a2bfe27e8b2c85d702fc00486350c7a16bc4dd82eb096240f2175c5bb05d51ff603b937e85d7002457f89bb01f60bac8ad85ad0b620fec2318d551942074c6a28d4f28fe1ff49ea42eb8d5a1ad4ad8800901f612041754aff8b5a16c490e8d5a937716b42d8843b2dd116ee05f80090c6a18f42d789bb0b7631e40459427096240f44aa8c7918761ad42d780090c6a18f405f808b284e12c481e851f18b600fc57f85af001240f45868c14996f356c6a2850519012bfe31a863d017e12c449d8c631ab6353c64081d910c629743be81e32e061db439b8d2b15fe52141dc824e98f3002463c8c99adaa4dfa5d2cba5223131e605f80090c6a18f42d7937d096240f463c895592aa354424a8d4698f3002458685af207a1ad428b8baf165a30569b28c1509fa13fc63d4c159a86141463f4baf82b64ff22ddc9bb008602fc00486350c7a1ad42d685af198631340198c15096232ec81e80e5092e32e47a28cbf161a32f49e3851702a213f45d48bab18b6301c0d68cb30e3e2ebc32986c123a6221442085bb0bd617bc2654c5b8b5a16c4045848120fe504261dc04d022e029260ad37d197d2f062d685af17822efc2f585ef09912ae638f8568937700244b8c11326fe01dc0934955892e12646a0482b8b6200242d683fa903b1ad402680510a35206e02592048ef7110429e426384c60d92171c47d0ad9077e0889074815b16b42d78970813f11f4a4a407fa51a405a004cd3b1a7a002462d807f013e02b49f882e2815b01fc35a86ad2b62077c05642eb817a02ac2b541df8d5a1ad4ad88c99013e01fc69e800918b60204175844102ca14f42a284fb103632dc0de81df0dee341c0a9800918b64ad42b48c790e721dec2b9824e90370594a3942eb813e01fc69e800918b60b8e69c859b196e08be0b09472813f34f403f82e31a720bac0048c5b0d6a1ab404f85472b6251c460a8531187608bc2cbc075252d14c6025971085d713ec27e822d1a6908be69e85af0b6208bca2b8ba70836126469a422f817e34f40048c5b007618d431e8491096a10d41169255220232dc0e393d71056165a116c5af0b625a7204fc2e31a7201fc69e800918b61ad42d685b3256a15a41758c792e3214640558c15008a5cac0a5822f12aa) (q (ReplayFast.packedGroup 6 0x9bc138826b075233c202dc4212185002621290c2800f002458680090b5a16c4a0a8009016a16b42d8921d000d002e2d685b312ee495c3ea400785d6002c003805b04d6020412e826f0752029c50996df2e1a313a1d4c63f0b5a18b42d996fb1995029e1b78a2480b7002c003805b00ae09740408009016a4df417585ad0b6625cc63480a704820ce41528d250352229c61189dd0f1d058e07b927e814f015c17580090faa2bfc66e834d05be099c1a88d331a06321c0e0901318ee31243be83a90eda32a4b218c5b1845002e0038081001202d49be82eb0b5a16c490e833d02c64d3c3ea929706a2002c0538973184625c44f540a7867a1f541a8805704d6135460485ef18de32342cf819d2249002e6ac826b19ad001e0408009016a4df421882eb0b5a16c40038d4b001648740b18c1b252e327ca1592b518fd002e00389bb1a86002c1758009016a4df46a580ef1ab216b42d8875b18c200cc957879107f612040538c1a801700242d6934f01020d7c45385ed000e306c1758009016a4df46a580ef08622e8c415846326fe002c64f942b178231fc3b18759256a1d6a005c009016a4df42188007114e306c040835f0bda2e8c415846305d6352c0778077252e1d6c9e18755034e442c3b8800a800f280400342158eaa442c5e04007801216b42d88ce5001202d49be82eb172a02d4004937d0862020458789bb000e2e8c175815506be131c62a85ed042a1d5402e910b0fb62f042668c5d24ce326a266d37d19260cf40b1937f16064a5c0398079099a12546468c290d1e3244199901306620a9464782df0be5324e62f849318cd08565d182eb02aa0d7c2f6805d0fb6085262ad3850011131e05a800926fa10c404089bb17460bac0aa85ad0b6200cc02e87590fb61e44053921d042b00249be8c19182e4b6c61040a785d6069c10a400797460bac0aa835f00124df401f85ad0b624dfc1fd806500ee120450b85ed0eaa017488587db098e350460c8bc1160632740d380a72872001c61f8501192a31f25e0c19d280d17b60198035006217b46004ba399ce0d449ce4b9581ba1edc50b808928212c3e00485ad269e0bac00480b526fa354c077897302aa10c42d685b11a9201244538c23006225c43aa805d0eb2442c3ed8791041e06d49bf83fb00e6118c0539439098e01f4624849101a9229e00493850169020600480b50b5a16c44538081161e48746114b0f801202d445380810d5a1bec175937d0b5a16c41fd84811836306460786e10b3e2dca453c63f0b5a18b42d785b304ba229c137827104d609946788ccd19c20904b6f9725256a2e52453cd1504da09a46818cdd2dfe5c92040ca0105d633cc00480b526fa10c4040897105d6039c01880090b5a4d3c4538d4892e30bac00481a7033a31a44b88ca881030bac0048081161e069c0ce8c5512e2324a587c009016a4df40408a0105d6039c0188cf30862334468488a780924482040ca0105d6039c01886ad0df633cc00485ad0b62229c5878c6126fe0fec9a7807708c6350c94b92af193e1d8c0ce8080961f1b845b94b0398be4a5c64e48a794020bac07380310d5a1bec6798009016a4df421881a719a22c0c37088a722412c0e6a1827105d6069c073803100120124957876300621d543b885ad0b620fec231800b814e002c0904a0185d6002405a937d278926ee6688008816b00249d280b4935716b42d7860e8f2b09bc133826d19ba0cf468a4081814e50e40408c410a62327a2f7c33d0faa334c280835118dd17b6604833d181d02d600485ad0b6218b405a863d2da51356138826b1a160cf466a40b585d600244dd80b501de353a05ac4d51abe17bc2d680090d6a02d49a782eb0eb626ec26a8431271235546318d45006601243ca8ca11876146c5e085ec8f2b16b400480b5269e35140248c63006635544dd8d4f0bde2c0c23182eb0eb61354218938913561e5462192d3255e51f41328d0f06a233aa3cac1b90f2917b62d685af140617b450049ab99022f0489245ef801202d42d6934f09aa26ec17585ef0ffb32840cd8c628bdf1ad461d851b19ea1ff22f6c5ef0bda50f23fecd4f18c606a468f9641276e2d5a05ac7fd252e02d4175833b13562af6650819f1a3d26ae26a89ab157a32a24d5c0b5067a00244dd84d505d64e244d58abdab4628920efc04d03bd26ae00489bb08620bac01f85b30b6235646868155009a0444587802f0112312205ac0091376135421882eb271200fc2d685af0b6616c435686fb19e602d45d18a25009a0444654802f0112312455e8b0f05be495c681936b277902d61758cf3001226ec26a84311942067c6a78d5f1a1e347c4d58271068202d41628cd901120cb401a8c4305be010c8fe946e97472e8c5128d0d85d600242d78c8713d6449427d90528ffb1ff40044d0781da039c6064ce78092011c6734cf597823512679c15518f3054c6864b0f80860bac00485af03722af410782df0f1a1e4c3b39273092240f457f90c3006a33549ea8cd295ff097484787d4957b06e4abf946e8f6f03bc3db4795892a1e5255dc6350c7a12ac9e949eb9952354c64395531ab234646a449ab8d5a1bec9c993b7170d235e07a82208f371c7c3a242eb801227ac17544d5961e0022191c10f275d0bae17580090b5a16c46169415274a331c26a8cab04d600d4025803f1976) (ReplayFast.packedGroup 6 0x2ffc2988c05021e308424981cf0169029e0538bff01c6303461084c718462ffc1ff86350c7a1ad42d685af0932147c25a8ba9175617ac5d640a7810a301c0b0800707ae0ffc60180dd0c6a1ad43568531180a043c05380b51842147cad889e30432093c0f48736814f14c460281cf1841021602c800701ce03840538085142e2ffc26390131846302c0438c1707ae174c0908c0302ee301408781b704221024259939e8423021c60b817b8a0a30820bbc007010e305c1eb8531180230840e18505253e218a090c0e7010a029c50b84c7184603845ff90131816021c60b85d302ee012c64a812082ef001c2d685af007a05ec4bf4121810a039c05380e117fe404c6058a17098e308c0438c170ba6012c00386b50c7e16b42d78c05024200ec0ac817718220e6457a8379182607c44688517184243dc0de827b152605ee2db8c0882ef021407380a701c22ffc8098c0b142e131c6118087182e174c00385ad0b5e5b7c60485b716f104860738085180a029c0708bff2026302c50b84c71846021c60b85d30096037400385ad0b5e0484b6f8c090b6e05dc4bf85ed20ea304c0dd8139152505de04280e7014e03845ff9013181630241118007142e131c6118c01021a066c0438c170ba60f5c0298059006e01f40bb8c13037600543a587ef0f0e101c204817b0b0630820bbc6ad069e0d22090cc051802066c8098c0b098e308c31f86ad18220e64090817718260d3cb92834482ef16bc1bc81bb15ea263c2e980cd02fa305a090d0131816131c611804b0b5e17b460983790376226c57a898f20ea174c09d822d182d021605380ef00aa037400385ad0b5e16cc01c9257010a1edcb8d8cd500960224809907519d204240bb85b71aa608c41a88c9d05d6077c2f6812118be34a43ba81bb0f8a08449408d0b256e4f121a8c5b30b5a495c66a9259054a51e2175c0ef010a029c00385b30b5a495c66a81770b6e354c3db9013009600e4044907501ba1ad408e835d050600e435a85af0b620bec55d9413204e059428c423181de02142d980a70b5a495c66a87b7202633a4111804b0072022483a81092e36015402b80dd0f2e1e743b9812125a231f2090c039024105de07785b3014e16b492b808519aa1edc8098ce90446012c01c808920ea0424b8d805502ee1e5c3ce8773046231f4090cc3b03be315c0908c5e8463015402b80dd25a105de111805704620a949a540858b66029c2d6925701c2001c2d786ad098e02146248c2f0b6e0bac61e839b02ee31041d4804f10c230e41f78c3b06a230a437d8c3506fe06ec3708bbf152a100c09f8bdc87df30e46208c3d03fe001c35a85ad184e146c28083ef0382309453c936303e50ea6070808502ee0bac61e8007014e131c62485b30b5a495c61785b700b2015c06e8c310ba60dfc1d485ff10961e64b8382a529110ea614086350c7e1b7cb83833101560c4c1e6873c86ff310462485ad0b5e1ab437d8c350dc22fea0bbc0e1010a0bac61e8007014e131c62485b30b5a495c61785b7007203742d7844107520dfc61885d3130205da1d4c4410736001c070808505d630f41eb80a7098e31242d985ad24ae30bc01c80dd009a057c03d82751862174c1d487e32b3e118c9b743a98446015c124439b810a0bac31a863d09690dfe0278176816b015402c80b485d703840428435258e310a125c6b50a3205de41396e2810f128c0be4085810a51c40258c3b0072022483a8109010e32046ad81c305d5021e61d80a70112404c86581ef06b902160258039011241d40539013098e16cc2d6925700a603741d480852196035c16f839b010e05f409c8109000e18f435a85af18d631bc6388c7b27da4e3c11183d725ae2bd42af81770f4505f62d785b128a9021e053808901ba021406b82df0752012c01c90750212404c26385b30b5a495c02a8057190e33bc6548cdd03be31a40cd81210ede1d7ca1840858752012c01c808920ea04240539013098e16cc2d6925700a6015402c805701ba001c01b86350b4e12442518431049635246438cef195233745fe83d703be17b40de822318d21cdc699819b049e1c9c39481210ede1dcc3a987830e8e1e742028087010a1f946b585030b0a20fc2dc817d06fe1aaa125c5b3014e16b492b84c70112012c01c907502120ea424884a30862037426681bd0495133680980070c6a18fc2d78c8f191a31ac64d8407044617b42e987ed0e6e41cc64b8af50f4e093c1dc92d6849716cc05385ad24ae131c044804b007241d408483a90922128c21886ad0d6a56c4809805701ba001c1f1863509aa17b439b84cd049e034c16f85ef19925c2420385d3049517be2d68a830ae62a2a2f6c1f105f6034a26ad38f19011336044804b007241d40ff813903ed05de00380370b5a16bc11185b70e9205dc5f644318d5a1ad4ad880a72026014c06e8007006e18fc2d685af19da336c6528c851a8e3584111843107ae16dc2e9840715262fb43f381f10e9241cc0bb8b10898f110c3b44431836a06ec06982fb1a610ea60538089009600e483a85b30b5a495c084938f075102d605a812c87f70f5c20243a9814e404c02a805701ba33646758ca1044606dc17580d705be562c09542eb8252015402c80070922128c65b8d45025a0f5c05ac77d0fd21012053c0ed01de5c5c6838cf901124e3c67e408184ba)))) (q (q (ReplayFast.packedGroup 6 0x65c51381f6864b04fcab7915c8493060c03d823104920c941a8801d17ce0de449a85850b1e24cc496964f073610621bcc18300f608c4124832506a22f9c1bf83a906f10dfe11883cb030601ec00e80d108a20dfa1a8cbe712620d441cdd2ab227a18521a8c01d06a21144b00435192ce24e42be8956864b09240c1807b064a24c4330803d007e1eea192c18300f6092411883cb003a0d442bc858f064a007401e803f2d9e1b242e786310cc258044964351807a00fc5f389350cc2571c2e586c9131a0d443094379928a15dc4bd435187960874aae923307fe142a124c2310796060c03d801d06a20de412480d108b60dfeb00824784b2091a124c01d17ce52ec1bf8967127225744b082eb12ca196433c803d007e12ec8d796c5110a09244b1437f803a1054a5d846300762f9c1d48945130e100c26b898b06fe12ec73984f31f5e44f42a0437997ce0de41fb896686f32f9c203837912dd0d46118818300f62f9c1a8839b07de0fdc203c5790b0a25aa1fbc9530ae6255a1f7c18300f608c41a8801d0832593c1f7895b07d225744ad893908c600fc26b860f12c212ecb3343ef97ce060c03d823106a20e6c1d4c58f0af224fa1cdc01d0832259c4c3898307d20de44b7964f128a100c1bfc94508c600fc26b898b09763e921bcc56f12f50d461e5801d064b0964a5d80d1048f528c1848291066508c60c1807b17ce005c9f78231064a233c1a88247116e15e445e42498d9220b498e85cc848f092412388ca84933f5429f818e848f42a446088b5049223141239679234d0d46458857d11790c96118818300f6005c9f7832511fd0cae36590f0864b0c942c0913d2d9d0c965f3832512f615ec4b38fd517ce093cb5a818e864b0c942ca8581127d0c964a2857f12f50bae366960e85731b2cb02424b97ce249a124c6bf048f44f44644231830601ec5f38907124e1634456418397ce060c4954211809e012c32286390625060e0c1821111ee163c482422d845a22e42c788b2845b164c2ca893a84230144027804d0a3e139c1ae83cb042216342ca893c842322cc2c488ba83070144027804b0d12403422d947506260f2c0c188bb0ae622fa0c1c58d0b0225b20bbc2790872177c307412f88665512090c1811f8d039621a84a309b50306a559291295902d6347842f0649029e56b808787762afa041c6cb27d1015e0db814717e90156b6789f680a70ae48e640158ada434c2b44011810a0054636801101ba001c1f1863d0c5a015463e80e5184e4fd49cd8485044205840294055810a0054636801100aa11f4195924c80ab320400ac0dd26ee0052029c06100721ad405580b10ad241d408e81830435005600880850b5a16cc0538c89021e021c04280a71912043c02a8011016a02146448011007203742d685b300b230b40718083195e495c2638cab00a60054028822d086a092a029c5b30b5a495c00383e3098e5c1464480592e2600e431a85af0b62013cb778861005e48e40f98a3b133e0e8c0b98cb315060b14a259494802b001c0428cb907ae331c0298057006e32b49358223002a1d243f787a3080e030412340a7810a004409080a71975048604280dd025d015604280dd00aa048465d812f81ca03c46168caf24fe3262090c01100aa0214053d471197d0156008808500aa015c06e800707c616b42d98c89021e029c0908059185a5c4c0718caf24ae131c6559705025e02ac196833305be09d4656812b0f4a50c2097cc892e2616b40fa8a968243029c0428011016b008c9c78cbe814f0214644810f002216b42d98087997603940788c2d195e02249cd9257054a02146559013195a088c02a805701ba4964968879680b300e42d985b11035004605380e9010e05dc92a822d002233dc63980e919f6140400383d701be30cc0428caf01ba18d435a86ad00b214c40b08c910432043c0da81e9016a0484680405981d2037c6198085195e037400383e318a6506c4fa81a10142324461b81e10922462a008d6e3014e037c04280dd0022404c9608c2c80235b8c0bb84c7010e4954116808500aa016402b80dd000e04bc1088cbd195a49ac65c83d70a021024a0e87ed00220922108c00f05025c1c19880ab02f74f243a0412fadc6029c06f808501ba31b40978c2682ef029c07480df01d6021406e8cbb187e33e4b719013025f5c041ae4087814e021c0758085197603a499b8cf8810f03748ad80a701d2037c0428c2d195e021c04284c7202649ac6638cb9009631b422080dd000e0f8c35a85ad0b5e330c28f850517b625749d0882704f65c940b290f6814f04bc0538c17010a301c35a85af0b62084428c8177086e105c0bd8bff01c64cdc606417b80a2021460385b30b6227b406680d1005e01ac0bd42118c6a18f435885af0b621ab4116841b22da12c485b807902f7423c5924177810a301c0b080dd044104be0538c17010a301c06e86b5025e573428c412f8d6216bc35690ad22d9029e60180070d6a0ffc1eb80a71802042c61085050a3e05dc0bd812f17fe076424c80b4825f141400383d700aa016406e918b092210143f78781025d05ee0bb8505000e0f5c35a86ad180a56c40e780b514ee15c453a41778a0a001c1eb83ff010a301c31a86b50d5a06d405a83f717fe07a40f081218e6e56c44f1824e814f300c0bd800707ae300c0538c1901ca) (ReplayFast.packedGroup 6 0x1e5e51a83a114591e3e3c78a550afe2cf23c7c5810afa29023c3c3a32c3906565b9819516851e0e1ae83550232534a3c0c665205d1dd600d818d0c72116cadd477382de59c23b7c6c70e451d8e1f48fa88eb736c47a884651e85087e10f87268e970eb49ab474982aa054c37347478de6463239ec051009a06fc394cebb092a3afa393c05100963d4c70884951e951be68c3917310d51b86ac190572c911b369bd94208183088c06043498d960d22360c6c12cf22dcc2918a7c8d8329b4535852914e11ae607c84da8d5712444f28bb30ae22a2210ac0310429032e0a781a701963cb2329c03101d61d5a314c03101be1d322a8c4a301a910be00d860d13090fae213842f1f4d020e0b2808286ff0dbc365919306920eac81a42eb8c961b5c2949314856b29145278671147e112425d864f056a295437f858f261641c452688930ff620b41f582b90d0628bc1bf82e12c220bac52543eb949e28fc32784bb0ce229548388893105a1a442f487f70892294439e954d149646341f18466856b293c52283eb056a2922236c6d70a524c6a1f5ca45149220d4b268a42856b15dc32782b486ff28bc51a828d0e06293c51f864f089219c452a83d30b1e41c41dc88931a5e20fa175c64f09761124364867105d6295437f858f261641c45268893111e0ae43fb87fb105a1d3c315863b21720b84a828315063620fc04e8a2d0d320b641d7839d2d2a294a175c64f0e722924529837f14850ad63fd82b510d6293215cc671105a1fec25d87e0856b13043fd882d2bf2558c157c4490ce2126a124c0911fc108c626091870ade42c441794d683071944144831b055d033e013802b032d01b607c929a80d710a41f540698cd20a5c05882d680cf052c096403f853a033c04d403d80360134896403ba3ee45cc2a8401d8c5618ec16d401bad12006c493913d123e00ec35186d5003a244c1da85f680770ae41ce82eb007a1b0432987111106208489e835f123e0bac01e86c100d2019c035806d0461007615c839d007623b400e88db051a0bac01e90df070100f601d88ed007e00f48f48910807b234c01e913d05d60e8415a82eb0d96244448f86bb12321c44339831b0492221201ec2eb007a00fc32487bb030500ee175913d123e1aec00e88db0d9600ec01e834b0756234c144865b113e18a41ce8711110a1eb4a9988f308da2444b3e89188c531b2c01d803d06960eac00e88db11a60c6c48c460f8c8a12222f6c3c306a90bae49182b90bda0bac00e806b00da0ec489b87390e3e185446d891111a6247c48c85f506363e0a2ffc1a70336364a2f6c01b124d1736365902284971c043144039889a3fe4ae2401ba27a247c369824b112620b400d82eb056a19ec48c89110c9617d4349831b0072234a125c2b52c5a57d448c88ad077223b44bc89012c92242a124c82d007a00fcae385cd0c925342118c6e72cf223fa00dc01b124500e600e806700d60ec4198953e8037092c1188039057244f4b44839d06be006c47d4039803a019c01c803d00d619a414a833105ad08c6125823104920ed415c913d2d1254842ff4231923244f43078231129e17b49aa4231a27a08c4b67460f8d761b0c4a742b5803a236a118c9190cde08c4366824b8c1e2464326801d11ca23c41dc824b0d5508c6326803d007e224c447882d0e9e560c49784c122fa0ad434886b904611b3648c864d0cde0074b2486cd11c2239447384c1235e221444387fb105a1d4434885e90dc225e445446e1803a16048ab90cf11c648a447446cd92325924480967522be22b2355c28d208d183e00e91dc8bff0e741af801b8d86007448f88db11a61b4c33d865b232a46dc44183bd104222b4a7b801b120117ce1ce92228bdf1b0c32c9197208517b682b89088b9740247e68581077618822dcce531cf2167c73e45a7912620b4a96401da27a0072236c03d007e19842e743518d8a11b215ac6c122f9007615a887d1f9a007215ac3510b4e196c48f86bb0e22092e1ce82b8803b01ac034806700da0074125891f056a24622d3c8d312320a441258351123e01a4033806b00da19bc32685b927d60e742d345b984920d4448f86690cc6244489788f28b4f0074999435192460d4448f806900ce01ac03688ff049601a4033806b00da0074b3c925b123114fe02291908a370a6c91c90a904b2528c7e2450b8d4242f2281c4c126410fde1fb848c89af193498444d59c9e36bc0d08ed4899b193438a41cb83a6072c75344939c22073c6f444399d9a491474d44318d861934b3544158c9a0dfa203ce512b323b5a1fbc45109b50fbe6b98e49033a38d21d4c5771f690e6e76a84f31c610dfe2bb966886f3100c827435185d62442184c6d50be24472124c06900ce01ac03688fe846317a42e6894c8307194c32d88d4803b2f9c0c1807b049225441a882490462060c03d8379003a252c2c28948848f034434483cb061e0c2432282592c01007606883cb003a593c123841886f308c41a880d1079604fc11081fa86a309240c1807b06a24a740c1807b003a08c41bc904d082e16bc195437986a209240c1807b126e163c4a443518492060c03d8be712a10926124818300f608c409f83cb06a2034451381fa86a34fbc00b818300f608c41248325027e0f2c00e854506b6105c826835086b74aac12c86f906b50d464bc813f0796)) (q (ReplayFast.packedGroup 6 0x19cc338866d15b129d60d681ab1ca529c65388bcd150129c62c6962093df130425c89ee94db28544ec84bb13d129ae6e58e6b034e3cd24f6c39f13d9297e52f85810af615d45e94a5f94be2a242b78a7e94bf15e42b98a7494bb15cc8254a3b82e6186a519c57f0af62ec2513d35b0b0215f42bc8a5c9403446c5004a2582e625aa430c8610ae6160452f4a179d2206fc7004a01974a445c5f549ed8516197412549eb8602458432343878f9242240b9949d0a96189c1c3486786f6219a4f2d6930689278e36583ad2899277630c869b0a9126ee2aa8190935752a481a8988931f139c811498d851a0ee41c2498babb61b2c03a827d27d20d1a4c4c36f069106060c08394930f511c244498582260642401c44b098225fa372c6bd100620842de86e504560d7c1a24983acf257424c0d00522c525fe2ba81710406439c2a6497b8ff2119a28dc70129e10c4e341829b077e096491c851b29be0244189497380ee47ba142c27f050a0d224b8c64f098257ba46fd6010796191422c82532945103e12c840e82f305e4106400d801a031240cc0ff057a0234a174535808a524c211918e80cf052c29a881900cd1f5636985730e55129e27384a68f9717d436f8acb0f9658644b88ac911be2b0c3ea874291bf25c45649619159617d41758ac70c462b0432a8ac48fab1f5446f8ac692e31f2c56586df0aea15c44b9874291bf188c560918315891f562bd94a5145d1f2e36f87450f9625ec56147cb958a2b2c2fa86bd11be59e48c1897124b62b045648ad70cca11442b1862321d61a143ea855d102a2b1c1da8287126a05b41ce90f3157e1f2c1c2497b959617d41758ac7158a460c4b88ac10c462b224b8c971159525e6225965092e32b4436f86bf0a5a1d0c4bc897b061225c456195c5097a4caa4bdc4e310de21dc84488070ea248642d1958f135925e62ba857112e728bca528ac292e31b7c3a18acf0f2e1b7c3a186850e8a14b409b8ac70a7658544118833243216842d184b703fe3f0438f89ad033e3e3a09bc5af026d1d2607786e70dc61d2487d461d8c3e1874b15496f96460c6c5604775853648e41df82110ee925b62d686c90d6d25ae39985732371259e39985732bf91cc62b987330e5e1cc4846922e92cb198ca4340b584de02d24b1c1652815103e34085e7081e03441e58313053a0a6401781392add20de0b991e08e6715cc44a872f112a1b6c2b9923d0e662e0441b87310cf62cdc5ab90a915a125761d68af68e6719d43994933a1d255023cbc24712662dba2f2c15722890cbe35d85e90bea17945258243240228b43cb884d065e5a523c3c1730f0d24ce499867f2bca16bc5f38a490b0e04dc5a849338cfe5794524858b1661091e2ba8571048e24cc33f95e5148219fcaf285af17ce15d42b78137148924ce12385710aea2cd4a528a4c8c2b57ac76b42478ae6091c5c2442f84724242209c2732b09091e12385732d09091e12385730ade093c16f8b5d026f1a04ac69097082648a412b8279085e129c35988f308ba472425a844301f201ec7f792cb026e198430a44a7a452425c13c825708261a04ac689330a2e4c0c09e815f08b2252425a442f827e10ba123c5710aea15cc2b7895d12c61a04ac6824715ba28cc84b8413027e095c217d69911e6147a123c6812b1a4aac10e82592152103c53f83cb048e0344a5184a709620a4421749638ae215d42b9911b14d22b6c4b0c3cb027e48ca4aecae517c2262454c840b1785256e2d095c90d21255e18d950892a71c04b1c49519e92067c7c6494f806200d401b80331cb235bc2408e56929b022c0c7494ba56a0d22234c031006e112432784bb08d10e1e3548386918307340a488c1280240aa0efc14b02a238b200dc01b03bd252600d90f6928b006c9b0493f803650b249ec01b267524e600d94c6926f006cb3d493580364ce2499c01b249524c600d91f08823006c208492f803655e2496c01b2a39249e00d900a86fb006c1be49238036537248fc01b2175246600d91009227006ca3048278036209a488c01b1f9d242e00d933c920f006c4c2490580364da2480c01b25f123fe00d928491f7006c90548f38036459a478c01b206123b600d916891d3006c8b548e780364592472c01b20f9238e00d8fc888b3006c22c48e18036421246dc01b20e9220600d888091ab006c813402f803600ba03dc01b00f5234e3858709032523466de8f7908ca3dd2205c01b0815233e27684e70835232e33c86db0aee1cac7f6964c91931a1c33f825a918b006c22090e49183052409548bf88c65a8a45ec6c528bd22de3619178916b1b2c9e8405b8092016a39ec1c70e79015e087805691631b0cb3748ad8d8a59fa454c6c32cd5229e361917a913f1acc04142af89760aba44dc70b23bd021e1de808690d7110c4d548618e4a27923e8c67b0fa1129e34484a6901f1aec40748578af2471a2a8c0f90aa10fee20f83fa807f117401f451b877e146a12fc25f2861212e06f9642868b1b2c1a2434b8d960d2a1a3c6cb068d1ebe38187ae9057198c7ed481b8d9632d23f6c26724191f9e36a93268fcb18e442b47e3a6fe40b23f0c6cb2039141e37f85068fb71c04ac846d18db6470a21fc6d1087d1f5638494be8027052c00947bb8c7a52823dbc6cb26011e962b98fd88f47193cab9479d87ba505202dc0ef00b5) (q (ReplayFast.packedGroup 6 0x30443798cef0cc60b341608ce11442116c3c98d33079e43444cf8c9d1d55267e4cb899d1326267c45e899a94433d3c29d915b0e0e020c39c856d0dde30443798cd714423d444fe82b4856f0b1c15b4bb19ca236c47958f511dae3d0c7a4814f00922ec23c9c7931ea133be29d86f312c610f467789889a67456471f819d1af933be3838ce107b648041fc4b9598f607e41ab815f19dd0fbe72681ad1b590c9e19383ef172a575c7184d318bfe38ca697ca350746294a695ca3504062bc2694c1a9035635e2625d0230c6a56c4602c38d0e6d30068a38c07189630040cd8c049a4f06ac6d04d259e6636c40d28ed699bb36340d38e2c8c5333743144d199d4a3cec0e68ed69a2f1144a614d0d932613044ce4d09949a17ac5254d07834e3742680c0b10166510267dccf7010528864eb94f50d1e288267cc4c116412ee66d681a51da52e76a1d838d066d2e465c88bb9172212ec5ce4cf78c5a18fc16c4cf3ad06533a677c70727f1268e4d085f1134533b6a2080b699d3399c0cd8eee99cb18c48fc4cd38c56589262fccd318be3942669d52f035606a46be4c5faa5236c260bcf5f1e1e066c7404a6d982e317a4ebca6d13de12f44eb4a2199a639546da81a11db5287650e8a2099c30aec8ed4cdd9da6336e0d08dac9823057c6084cd78e6a1c1c0fa83d101ae0a5c8b84cd58cd2122a669d1591d0133460d38d66999b192c35e92fb26352b363e58acc9847308c5594ccb87860d5a167c2cf28693326561831b154932de21584251f4932d6160832c995300cc01b80311aed03860708ca8991b3ecc20f8faa981701246054c5f98be389c0a48e4694b3295c52c4b7d991a4ed45be4cab8832597a070c0ed01c132a607080f101d236b2652c033006a00c46b74c9d993a27f264bcc971f79327e517831b145932763478c9b993606dc0de8ec499373a4c0e18f1097fb072c5678bfd19331a3c4fe4c978b3a3f0a64ad7052dfa2aba649cf3f0d1e3cda5bcc4bd09822c52135c26b04d209c47b341d796f2075a648c033006e39ba46dc11d11b5323e1e781fa991b17d49d64bfd97fa380a643cbe718f652946284c7b81e602245ff928e93fb27f40db81bd1d7d312674a868f1d511e4e790868f1ebd0fae6fe81bf1d15083e0e38de680b703bc10787910f261d6402d83ea93fb3c1c0e18e8c887303b462441d7887227f46fa81d71d0518a63148e4c98e74dec1964c6f8ece3122635ce85037a3ab2629c1b70382070c77d4c17829a314a106c147221a08323b3c0f1182d18a6722868f1ca904961348124819318a43b380c884d73d841358f8a98d3013c13a807a98c316742cf8f7e98bf053c0a681451d2d2a4e0258a9298bb1bcc3a24b7993fa2de40e281c11bcd316e087940298ab4c8c3a040eb84f60a041a140e181c2039c0778dba81c336940758f1c81bf038470280df1b49295e26084bd14ad08d611a834898a7054c0a38e28989f012c079807a959f072c5674c49a4ea49c470a4c3984f60a041a440e181ce03846b242b5856a290261aca510bea292a619c64d0d765c521fbc3f709b930c63178641091530be4b78aa298470c6c5694c1b8d0656325f6c14d17d904960a7812506d12c9e59384c1183312ec5984321a41e0c8260bc0e31c15304e30996bb00f52c9e59394cb163d304638392e925dd30360a6820c9817010c6f64c0981c603a46b14c038dee1d125ffd3c901ad2ff60e381bf1d892fee0e381bf1c5d2fd60df8d8e97db05440a28ea297d7051c0aa8e2a97c316cc316920706910026024800897bb2ab418d8aca964b03e45924bdb81fe1372460c10f1181198e3318bd38d92171a5e6c5790ade283a5e1c04500661d343bb853d09f6218a5e0c77718ed2efe38387050e812ede2ba8bb69763109ca044bab8c5a18f42444ba99b5e069476a4ba59b663b640d28f348f7309c4acd479984d252bc3de87bf0eee1e643dc812a872f0e5c0174ba389c625aa193c3ef03560c9a5cac1a3034a35b21f7cd9707dd2de67448ecd037e37ea4fec9fd03a206ec0e68de893fb10e40dc81b71bd526e628886b68397124c0e581b7037a37ca4dbc9bd132205d44e34493936e072c24949b79bea3a0c0ec8ed8936b3d3c8ad481f8ae214a440f963c8c3b15cc4fe43358c3a0cd24d9c65b05121bf4226867d136620fc412888522621a6c90149b38d4a1a6499749b1888e126a4d7c9c1139e27244e289c3082a274a37cc9b5136e26bc4d889b30df226e2592c43b09b92c46272919f2c792c3e327882d0fee119caec869096071b2c57fc5af0d6d2b9636586b692931c04260844b0d2a2174844914110a10c8e0258948861f09ec160833280cf043c21683232cf2019a063c091012e0c3a000c0450622031c000874c95b7110c26d44b38a0250cc25993de95b305a429e4ad78d96478a0e5c1b903952b3e6fb8ec7037e3a12560c5232c9215e48034abb8a4659242bc9660953338dc76681a71b312a5e0949153036e06fc6ff49ff93fe16145044a95834206747254a9381ee01ea538d68b032d161e52f8a7115222f642c38bea9517376c78681a11cfd2a2632784c1260e4c12541d33f03fa07dc07a807a8b97172c3d7c82f0b451a3605186510516112ca898173104a20a43fb87ad21c611aca99868d0f5d2a062b98387111e433a53fc893247929f6803923c94f3) (ReplayFast.packedGroup 6 0x34ce7a795b29a4f3d2424c8e0e897712ec4e04cdb99b638ec6a08ed299b7336c6a0819d1af1336e66d8e4c99df0e7c1d18ab499db05ac29e47bb9a021eea649caaf15462a945538aa90fbe2ab2646c0ab2875016e02d94251a7232324d2c3dd09e110c64d2899b132e10c44ca4c6f8162236c635c669057e191a2ffc5ff2285312635686b511d13066b8996f6981303b46044439887231ba608cc1916392ff617d9064972b06746e943fd87fa47144b649d9858a5432468c68722fd032e2698d3313ae374c73b8f8901963d92203cd33080d1eee46889d88ef739dc6e981a11e0902e678681b71d85006600c81650ef602e4342801902ca1c1c09386cb00560454812965b095618f404143d9a69a1eec258401981721a1400c909f07b21d141d9919294c3177c1ac49af9996064a4ccc9991e6e3a840e68ed2933331244cc868f1926073476d49999e36073476349639ede298479047e38fc626646b881ab1cb91f8e78c8da5035a3912241d3b901050f6639c853a856b121c9668451087a1f8c1ec84aa81ab07d402580cd11b61ada05ed4c5210102e605c92b50172059494b8f4f0172059400c807f1e9e02e40b280bd0442049c0118bff01a902f696196bd1e9e02e40b2807b2366258c29d86f32b661ce4383822127c607d42d68bab056902e67a78019017a511c7a780bd0172120c29d86ef0e721bccad9801925860ccc38389af07d6317c2b48553172a284c35b4b95972e1ada4ccc1a7035236e24c3c487161a10f4a1d8d43032e56e4a6291e6817302e405e8f4f2b664b0cb5e80190e6e18ac31c8c6b02be01ec21e89868c531ce462583b281b307b49d340b980323d3c29d8739017a036405c848307d6349a241c1e32b99036600c853b0dde1bcc39b862b18d6057c29e843d0b8e26aa05cc08b017102f629d87390dde2e5431480bd18221ad400a40bd8c52006429d8739017a2e5439a8f4f0e0e03642419017002a1ad404640d98a761bdc00c8739172a1cd47a795e51332036485983b3068d266600c853b0de61ce45ca8735136a57947a792c3066656cc5fe89988c1f18cc3074999933233b41934629972a02f429d86ef1e9e56cc3148c11193b2c3467d4629803214ec3798739136a3d3c96183332b6618a463d81f517fa3d3c96183332b6633ba60bcc9d1ea118a600c853b0de61ce405e89b51e9e4b0c19995b3090e10f46a18bff01aa2ff44cc8c171a6618a25ffcbff03e9350e243802708ae51225cac53b0dde1bdc39b8635136a2e547a795b3017a14ec39b8739003226d4343863b091e10f429e815f03ee03640eb907313320ecc19340bd80323d3c29d873922b602f46768d278ada317c4d74d259a4a349c6e4819d1de5349e0cf8d269a633a040d38ddc9a03340479045ff9a6217fc0ce8d709a83066c0d38d9c99a333446f14d019b7a069c7314cfb8c5a18f42424cf98c5a18f42464cedaa320eca60bd4f50d1e305a64dc9c9097a27021cbd34903020e5a593cf511f2206ac6e94a61835636f21f5c38d076502de4d4831b1359006600c853a80d31c1ca1d95510792064200cc3eb016e02cc3838739258601a40b28963252e006404186b50c7a005468048db8d6a236a034c6f700d20d1a4fec1a31dad02de05b853a8acb4aa425845419f76070c75e40b79e9e4e1c37983eb27ea02dc013808f0a8219fc90d84b127ed150637983eb1e9e02dc01383f50cc6008c9fa929522b64e1c39c965b095a15040af81f5056915062a081f525de07e22a0c14105690fae7a792c30a822f9c19842b5856a124c0e58c9b13fa0fac5c885b70ac9150603485410e0e33ea52cca5714b212ec530456597222c9c89d85eb19f1150603491930a7501a603485af0a8215940558b0d0c7a1ad47a792c31a8205949f88127003200540118cec9a8301a40558c030b5e15042b28d3d85960d222a0c6f30a81159603486b50d5a34f40b293f12b6202ac58686350c7a16b4316853d08825ae424485651abe353c9db8b9105825b5a69fcb7d1abd34f603480ab18064b0c7a785af0b62596c586863d0c5a16cc8ad8d3d0912110429e815f1a7534f631e93870ada597c6318c1d1a9e32fc0d389d686ab1cd43658354981701146054d3b97ce4db269cc05b196e509264cc3ab03252a5e34387350d0a57b2510c049008a3a7a2a0c4450c2601d42a042d183962a5c74742cd9936326451040699e9e14ec37986ef0e7201a416682cb057e0b4494a83550c721a14ad985cd1a6a340469bc5530ad134d621e83dd286d0d5638387370c8e11545ce42cd8a760d549e480690d0e1bbc38390b301060b3429d86f706910d5629d870700d2020c37783550e6a34d2166c2cd19c22b942ab95369a6b26241668ce115ca155c5ce43559e9e4b0c29d83310dee1cdc315863b06a901a603487070a761bdc1658d1781060d22677c99919af53d460b87930d1e327673b819b1e092ff65fe849298d74bcc29d4069a58614ec37b8f4f00d218ac31d86870e6a0cc41aac2d706aa267e11288c8933326544cb8999133a10544d24069a58614ec39c8f4f0e0e33bc4cf8441270e56cc29e86691a2e4b942288061066233843238069052622042b4499f8a7633bc39c899f0cd2121c24484550ad1288663581c3036e3b9a4cfc53b0dee1c1c04183491e9e14ec8ad870701061ce42b686ef0e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46cc220843d067203842e4848703de35bc50e94a513ae325c7aa406d802e024c03693e72581024e064806d8dee005a02ccfeb2c2e134a019d39b057e127a00bc033002e4ac402c87450a721bcc04992b5024e008c08a87410e0e4f240fa848300da147a049c0590e8a00cc11a93f50dde00cc11a813b193a024c63d84512cbe143c811423580664ac4425413b80b21d140198441258a2f6c23892b1002e14e404993230276012c2518089189e07c428f823511e504ee34281f501ab144c25a40938e82016601992b1002e016424b92b501e607d202cc0590e361c1401992b1002e024c09d93f518f61144b2f85130a1e035209dc09300664ac4ae04093812600cc070c3b12735024e02c80332562005c3a186f319ae05fc0fc8093076a261a02cc033256200cc2208bdb08e24b1438d8705002e038428885130276190c0fc80590d6d190e0f884b50c6a1ada070c03301fe125c00b80e103e9125e0b283b100fd038622092c5094a012c5ed84710e0a31bc9cd403380660594151849701c24ee432144978066059415180e127721c1404140e18066005c22080e128ca4e1c07c92b503e90386019849701c2190e0b28127022a190a3ddc6ef02ca049c1a0802b286e33e4041862f0c82123224bc705010603865868cf8812712b428981f48067005c0498033092e1eec07084ad0a2607f23ddc093092e2efc01981ed002e07a40f384ad00a2143c4744497a8d2024a019c0930066038607a915a806704fc019801703f900ce04987bb02d20a8c00b81b509f6079c01984970e821cd485080e090f72c2c9a784e90a3d03861d99201041a275c24380e119a9125e04984970e72574a24bc1b5002e024c1da817f02d20a8c3dd898700672a2c019877b092e21ea3ddc4410f63040c26d4093802e024c3d843db9f763e043478fc2871727244e389d50ae63eea151c6f32931024e04983cf0e81083673b87851d7903861ed8b0a8127212c0f88017036a1c7404980d1019a0f3c07041ef97ba1eea070c04b11b61c7438284070e861bcc0f782b501c213ec3c98d67041a3af20f7c04b0946127c28f838b11e60a4c15140938e0a07c41da804b080e05fc0f789870e6a1ce49f38bff004a008c04980952346191c4eb8d4e930f14844f48da49097005cab541ef81f256ca00bc01703d607bc1ab405b8e0a0ebc02d476d93d2326c7dd4017802e078c82c4017a7e2032400b91070c7a139c38486ef0d6d0326ae08742802f07b40648bbf002e10e6256850f0d6e093631e8635096107b638d86ef0e89005eadf8bbf03da0e3400b87430e8a1cd438e80cf173a16bc35a851f086e105a00bd5bf177e0e3412680170116536469c805b991a065a00bc24d0a721bcc29b80c92b7e2efc0f68a6d071a10e40da81071ade033c4eb83f51ea232443b684eb0a1e065c605801704ba016c64b8e77196e2f0c75e476d871a033c0f6851f15fe105a126c0c92b7e2efc1c68c9d2876558406495bf177e0e344c340c9888203243b695bf03da032422086ef0de6212c038824d094227cc39c83eb04760d224f9c38d0e821c1438e8d9907ee4dfcaa8424d888201c426e8451049a18ac25a484b81921bcc37795bf03da212c4f984a1281a323c1c687410e0a1c74aa880ab17c127ce06495bf03da1bcc914851f09d607b41c683cb06b2096c0128196909714e422084d1220601ea3b6c54527ce1d0c3a289730e361c74b5f850f0eda36641fb476da6fe408a126c44100e2018c28f835904e6093469a88f301160fda1aacbdd2be23f2a064d61f0de6134c2318441258a06d427d83551e2e39446d88e0f1e563c847af814f00861db44318ea503da144c79d8f491a4e0b9c21280c88edb1de43be910b0eda02a418d884a86ab0d54adf49e993d22cbc4f9857313cd2cbe2b8857d141d29f64ea89c10afa27221aad61f09a6110496284b70a420ed41c681ed1b5a147c35a84eb032e025c53e873906aa19a41f54a7d94fa45546688d0709322cbc59e4a7d93aa27044e4857d14f936b60f6961f0dde143c0be8c8f0e821c1435b49e9943627a42c48a089b4b326c53e42b5aa724af431782b49b3353bc0558d978e0a50ec0459447075e065a53ec9c914fa2752321c34101065b2431786432dd531ae63590169073191411484588b7b20e42de4d7d9f76376c2328fac9a0f341c73a4d7987964d425e6c2cb204201c41204b79a51e31449fa939b08a246b24ffc5b10b5e18f431a965c8f732de4782461d8336328a06ec0dd14362f3450340dd93fe2f3430e4033a66e456ca3492b101ba1ee4019887a8f732de43bd4033808649cc3b5877b0f7206840198dc28f73398c3478e80806700cc0d0814f0f7237726bbcf991e1a067c7ae49fd9aee27f4728819f1c7d27f66bb81a913f935de7348f3303363bca6b9cf0d1cfe066c7ae4d219bb63c340ce8f5c982334840cf8ca296f33b943478f0e90b32de460842a390b20a8a6b6cd6d1ea135c622e94429adf3404604868f0f2635b673b81a71ba5359e4df84c1139121ee6f18d67034237fa113c025044e21ea6b5cd6b017302e40de81c31d1d35ae76b8ea5039e3d726b2cd911b06073c6d94d5981f246a26abc113032d354e9d192d89a9311149a3860a9a8311148764d279a4e3d7269ccd3d076534c694a81f4981334c47af49eb93d63fba06fcc0901bd) (ReplayFast.packedGroup 6 0x18a42318927054a0b5c11d832300f6037c268817d07ae0d4c5f3897719ce29e41028cc7189a3d0465c805d19610816868864d0e2a22144168691000e10ac01b85ad0b5e44ec684911f040a080c80f8c0e89af3f4c2b4405d829e017224fc6f31a91124e09f821a890718bc3208488841f1164aaa41cb8396124c50b81c3041d11ce2388ca7038e30aa238c1b9037a311a222c5710fb9102638f856c87af147c273856880bb01243aa805d0fa61fbc1eb92b908110f6e51c8571146d0b4600b871f065615a20ebc0170e3e04462b493190ad901662418110802f005c02c87450156001c1f185af0b5a182c31a863d03ae5ae42a2807502ca05ac5f041d78b5e16b4305961f2771005e00b805909ce1d0c0f6902280ab1c1c4dc401780aa127c3838471002e086c168805901060f6c0eb8193088a35bca4c816b02be332a222c08b032207b4a1d41d799ae101ca4c92e703ad0f6e383808327ce1cd40f687450e3a2e7466b840708e6553a02ac49f00b20154222949900ea184c2fb849f00aa0164222949900ea184c33f815f0e0e11c400b821b03da1d1438e8b9d1ad5015602c847105a201541ed8575138d075e0af81d68907120c50d858d1411120e2ba8581141d11c624f8483088a005c02c94992a9e01d403086130cfe1c1c04193e7043607b43a2871d132211cc20394b728ce11c2239c08d2a22024c81084730b9d127e02c87428907005c10d82d100b21d0c383808309064c8c342922903da1d1438e8b9d19ae26744d18c970f25120e00b805905a21d0c383808327ce086c0f687450e3a120c2fb849f1ade365c66b449f933a26544d184bd1f79120e383821b0e6a2e7466b899b133a26542b883da85a3120c00b80592c3e11042a2815f27ce086c3a181ed0e8a1c1c99186850e3a2e744f582d0890f1aac5d9886114d1120e22080590a8a4f9cb0f816512e6114400b821b00b21d0c0f687450e0e1a14991866501262e74203899088e323cc064443183d2251213ac27520f5072e0b681ca87fb160451943bf8ca2255a0a2c64d2bf1048e0a28122876f03ec6a9430181da1d9a166c14d17d50ad6139899e847b17447b54235877e248a10ac0e7042902d607880b483df1c2c488419998ca1874660417f838e072470c4115814e549c0e481c31d6d04464cd89a70ae62672070c1c3038e37c2053d6771eb9016637b8059014e2efc041853905464ee2053c0a709a63fac00b853700b214e4151946917b61374038805f01f248a407087410e0e13ec9f881ed09224ad49f48c81194232fc5fb8c4281c34fc438280830e721c741fe85b30b5a239c05592070222325460c8a2d2de6066405cc19d1839029e02c946903da14e415193f10a6e005c05380ff26ea4b1424b957d24524ad40938741022a35ac0709022814f016429c82a30a6e1eea02cc0b900b214e400b82a303da2efc053808b02fe316406a94b7277223cc35b417f993a585ca7340a780b22efc0f685390546005c05c85bb073a05fc0f787930f720f6c0de80a727724b9c21c420d932a266c4ce8571086107be05c8059002e07bc287820c83df02e402c801703de144c106c20d095a03cc40093f4841b14e41518017017216ec02c8cd702fe1ce43b641ef802e016439c8539054602e42dd8cd702fe083411a81ef260606620f7ccd702fe07ba106c017017216ec28f871d0e7214e4151805919ae05fc5df8c9d041a264416684931332314418084a8841b335c0f7c9e907b502e605c80d589ce156431e870903da1ada064d251032502e606480b9047a0ad2064c0590a720a8c064801701aa14e415193b90e82005c27d821b1ade1e4c0f789d70a82083206ac73904360352106ca5904190e2e5d98861176d0ad6a8d874081730164064823d0a720a8c9dc8741002e13ec10d81931ade1e4c0f780b91a1a083211ec5390546016406480170e72086c6b78d67071508d616687928333269c4cd899d0ae6264c4d389971336268433786d921050326b0b80170436016415a80c8827707b43a0943b180a0662064c13b00b230c429b8d43193a005c0f694e700b214e415180c9090e0ecc66a920108a62c2a09dc0590a721ce415180d59ade1db2053ca43148229245298a4709c6135a043c0a7010e0edc57e406d80da3dca02cc1ed0a6e005c02c80ff258a3fac06a8d9923da315206ac539054614dc02c92c524522f6c0f693752afa005c10d80d50c7e18d41a482cb206a4e6c186813b0e825afc65f8d5f0a2602e4684413b875a1ce41e989aa81c334246af40d58a6e01645ed847f258a11c407f80d50e821c1c342809281ab14dc02c92c517b611fc23880ff002e1c141d6873901aa024c34483d306ad024e0468c6a80b314e41518537002e024c02c862d161a33e41fb84d300e23fac64c8be080b3024c00b80e10126005c3a081ef00b226ba070c8d3075a064c2738ae4812714dc070862d0d622c3467c83f709a6017c07c809281c3005c10d84070a6e04ec26e80f9046a005c10d80d501c104ee00b821b027608d63a081ef1ad626420f7c5110b9904ee00b821b0a720a8c38e80d501c24584191848d10f608f482d40e185a2264206ac5112c050326a8c8740812718f431a80d5189101b67098f1a802f005c19d801700da024c07a92c0812701b400b816b0dee300c15181ed0e86151438e83b12792)) (q (ReplayFast.packedGroup 6 0x36c206ac0ed01ce36f2040c0d70c7a020406f91068103020406b85af002e1ce41278b810db219d406a814f17922fa454690451429053e10d824f2422029c66140d581021ce48af80d481bf1c7c04040a9800e00dc0088c81008a052408795de8103005c5b8808103da0ada040c01716e2035c2d885b30c7a0b1c17b8007006e14dc9bf862d0a72005c7e9828107661bcc601821b27e2484423182a51a720d246038cc71962313424482c1047610ac040814f0646037c6168043224602a217bc2812d8224da163c01716e20ade06b85690e82005c6ad82b7058d029e2c080a685eb012c02884ac83db07b43a0426b95de15cc13542a387964bca06bc0d7002e2dc206bc0d70e720a8c06b801703da0bd45a441ed89ce07b462542f58546035c00b915f05ee07b400b839d0a422e245b282f5112e17bc34288311646408c2d084510a1e4c9217bd51b05a10bd65c48b65166e452482485f285a30b442ba857f17690b46542857114c90b1e527857516c90a8e06b8739002e0cac5a482a3002e0e7457b8a4f17122d940ba857509c65b32151c01716920cac06b8017073a0a8a15bc3cf2d8d0a8e5c48b652d965714a528b368503139c920426b95ce44ac579424b8e2a2774389420d86e201ea0bfc3cb2d8d05f6845871310fa42c47e6887281af005c3a080d706ea257206bc7410e3e005c1ce852101ae05f47f58b8b15ee2dc4527878f2422172a0bec0d7002e05f45c540d78e821c140f6956701ab005c1ce8b4915ee2d944e78b711716035454080d682fb2d2457b8b65139e2dc452783bb01a905ee8df882e81af2e0409f83b506b62bdc1dc8ad081ab138c51240cb804a1faa064c26d223d029e2b98a8480b3296c25c8a6480ab15cc2d04017802e01542d780591a821d1438f85ad0b5e34fa02cc01700aa016429b8539014e03244ec80ab065a16b42d79139266e5b7c37b871f01962e6412640cb800e0f8c2d68d4f1722275cb8280b926ce4a5c65040c9800e0f8c31e862d0e3e1212053c0550b5a005c2d785372272016400383e32dbe029c4ec856d1abe353c60e96d721f1029e00383e30c7a18b45d584852c82135a02cc055002e016405380ab0e72035a053c017020a110402a86b52d6e209c00383e32dbe18b43a28539118a029c08883f7058a01fc1a440a7a7e230e202cc01708820154082800707c65b7c316874101565c1c38f83f7092e0d2202ac0d500aa005c02c873926460f3406440598e86015436380d50e0a05f400b80590d1210e402580f705ea0be4068830f0e3a51744dc84a90a3e13ac41c4059802e029c4ec80550e0a14e404180d501963fac99b817d196a0cb41d782a320b6572c0bd8193080e01646be89be82f714dc29c801702fa015438280d50d8e1bdc21c80f718d24422053c0cb014d04ee146824a81ab015400b80d50762035a06ac0550e72015438280830d8e032c00b933702fa029c4ec90f101aa21646b641158d06554206ac9d713d23eea053c5390a6e01540be80170cca0a8c06a82c50582259405340d58a72015415186650a6e1c140be801701aa416ca4b830f1a86017c11c88f312d90356053934b2d1e009c585950a81971c7c02a40c9a47652342a240a7856e122a02ac05518aa032402a817d002e1d0439a80a7226a0bec9d440c980aa315400b80c9234a0a0402a80d1196a1d043838d16819301540be80a78d961d04383843880ab05f400b80cb00aa139c05382c705820b140f6874118ba172462586e901aa54f42b6855516161222053d6c9076501563a087070e8a020c62e8c0303da15a400b80cb07ae05f41ce8521027627640bd80550e6e1a1c65a832d20ca32941358965022a029c0bf95cb0a22144c0648bb080ab2ff48f6805482771d04383808303da15a400b80cb07ae05f417b813b0e6e2ff402a82d104190bde343972125790b468f68407058a0d4cb90417b862a05ec33586710ce60b4439b8a3105ee551a0bdca5902f504ee3a285370e821c1c0be80172c82350c09d43d782d2418a02ac05503950b46336867114c505ee1028a73040a299c5438445151d035e30693e721aa1512065c17b05a215b400b89d9036a05f491d8cb5291a0cb495982c703da1d046018c5d25aa1c1cae5808319520f5c5e580f701ae2a4c54b809104ba144c0658bb087af005c3a092b32b810b460be801705a205ec07b948d27a6035c04881111a850b4600b8741266e570215bc4532abd075e326906b099905f600b844125924d6422881d70e0a19940be84a5056e31ca0bec01708824d64964845102fa075c33283d70e0a041424f8907118a09ec82d871f10f61234162968f09420b4224fc06300a2403419842f385e60bf432343d78c1a46b491d41d7802e11049ac8c55002e1104964935908a21d040eb832d06a742cc1d940e1aa4e038476181bf1c4908163269459099905f6220851102be05f438282050d6d0b461968c7320190816363854482fb05f400b844118aa4d620bec513002e1104964935908a205f4196874103af1c1c39a82b682fb0bec806405d83a6382200bc01705a21ab435a8b0d0e3e1e6c3a08c0300ba15a437486290ada4fc469e8baa80bb005c3cd85390a6e1b7c38f8c030e820b4435685af0c5a2c3424f8007006e18d435a863f0b6616c41ce84fb096e4b1ca3481d727e215a42b687372d6e) (ReplayFast.packedGroup 6 0x5a2a3b6ccc318ce069c61046ef830e0fd44da86ef1e9e15a488a8d211aee35cc162816500fd1bbe0c383f5136a15a49f8911522aa3d7473f964103523e62245d0b706590c3e54c8a951b56066c6ba4237876608dc1a4418793920fd44da81871e9e4b0c1988ff7256a122c3a0871f0f360c9c1e593f503f1061e3b683f50e821bbcb5e8f4f25860cc4199818712725a9418794cc830f061c0c487092c7d122e864878c87eb272424586f307ea16b42d78b71222a44ec6b043f58e821c1437b848b07ea26d404187bb0e821c7c1a347bba22a35ca245c48b13911e6e2b194c889173d3c3a089b52d7a0fd436387090eaa020c245878d880e173c2ae448b8e3e122a3aac6b50ea9122e37b870901060d1a1fac9c90e820fd43c689b51e9e122a3c9c567252a4552245c6c727e21bdc3b3848b068d1e361fa91148917022c02d944687eb0fd43b6818703121d0436393f102da3d3cb5e89b50de61d9c94a85cf0ac657dc332855912720e742458d332c522ddc5788ffb15951d9e8aa871f0eb71d9c53543f58eda06243a086c702da3d3cb5e89b50de61e34a62893907ea57dc332839d0eb5122e22a9441087a122a3adcb5116ee2bc436d858f166258a456586410e8f57d47f1898c87eb4fc494a938707ea34046048d6d0e8e1a3c5f98bc9173e0fa43ad8dcf034e39c23c6c76d030e0624382963e8b8b4b0c2e2476f879607e23b6c24f12ea24123b3ca751b6606a46bf45c59e9e14f449f964a84530a7c114448b88aa154c2768d3507f245d42e2848a8eab2414ad8425184a24f72320caf116ee0ee456546378c6e190425845cf8e1218c431c84552a21073e76581cf1d3107360e685cf1e7913f627f84fd1d3d1c6e2f78ecd03b63a0a38ac2cd17da393a376c8590dd91336266922314dd1bb659b84b916451ba600383e317551aae5be8b7b2d022e1a317c6ab097a18ba358c07700de136a141d4e32e0e0a0c37d46ab9692148c5ab405994ae016232bc6ad0df5190e47e8523120510ee21d946a8c5f2cac2918b2c839b173c0e64105a4761a24082461d8956523c256410580ea0414199923b21fe25ca309c551004e50a20ddc6130376386a309cefb038a38022e7c5cf18a63a440e48e888be74d3494484ad0d0213b4a09959c8bdf073c0ea8e9a8b9f06ec0db8eb888a7114c5ae85771679172e5fd8de48b9336cc5fa8d688b7f022c6ab45bb944e2f645488591177914b6296852314090c462df89fa8007052c2dd4001862200043a6876b000649ba2dfc52913e915f607f857d292916ee0ab8e968b4f054c0a38eae8afb473495141cd9db20734753450f8bd2143a2afc0ef00ad15567c08f7d0b363c822a0cddb1bae166c6d842b793ae0ada24fc49f1f45144e33295b88a231bb435b450f8b4e48f224fcf9f0b363cea24bc1491d4511e6a8189ac86f72f043c64351a02e11e4012920684d70954186418b8b3e3c2205dc7410176062c5a88b5f16ee44545a186db2d9e1dbc3328b71163a19bc841418b81761d041a8818b04d64d5c5a184972d9d0d4605d874126ae09ac0ca876f0cca2d445788b7716e22db45a18b1d0db60d4482f83b5077252a424b8acb04a624e21a8c893108256a487a426bad4a1b1c0ca414f8af24d4a05dc7410176053c24186330725062e0c488e2829f1d040c58a5f029e2d745a685231f81053e52f9357029e2d3c5a98b3f1f8214b45ac876f0cca2d5c8258b18829f297c13586650ede053a135ca5f1f82148c5a08b1712f22d220c5c18b16ba29544ea8203169a148c7ab418b8176238c3a0818b148a2cfc4e282031eae14b45ac876f0cce1994a6c8aa922962c620c5c7410176238c0c584830cce1994a6c826b18be049c4b983d684d7270c4df8abb139d053e9308fc081771d0405d9357029e2bb457e8aeb0a4609ac33292a4829f053c3328482829f4d5c0a78b5d16fe2dac5948b4d0ade148c895414fa6ae4a9c3a186df029e2d3c5a98b19167e29745ab414f8af2127c145814f06f6112c8d8866f16f6246c48b835116910dee5b28abb1681053e36d870316362c5c58f8b230a461b140a7866f1f2a0dec30d44a18cde186a24fcaab154625e455840bb89422bf424f8ab701760e7c4ea44a1902a128226bd261167e14b45ac44a1893e02ec2508aed15520e7c4e244a181764d5c2508af315ce2a7c57b866f2c92224c420882d2a6a0aa42df8aea894315e405d86cb0e4618c49ab84a129b23f047ae8ddb0a4606ac4e144a1aaea157c2698c9309be128426b852311963edc2608b3689af2d245a28b2b0cde59242d486568943134c36d86ff16462c5c58f964910b2148c36285a91122219c781449f8cce120a24bd6b1090b0dbc836922089071dbc3a1420d86e608321d0c3a119de2a7c1d28afa874326f44d483a113a50f5e24183d70b3616747db44839eae3d742cc8f5088a715f42bc8b2c888b0a4c01743d79f76167c7e04371846e576a1adcb75155a0e944e440bb9f2a3ccc2cd8f98811f4e6c05d9495011e12c21a9c483091e554219accc1033a307a191ccdd1d490bde57b817316c90b1e6688e0e856f27bc4ef41ed83da394c6d981a11db10a066ea8e7903423c1a0f6c1ed1c8206746bf41ed834e066c6d1414f8ae6138c19a40df9a32037c0e081b71df1037e74781bb1d6d035e07680e71b7d035606a8f2101d2))) (q (q (ReplayFast.packedGroup 6 0x18f42d68761095630549478bd512b22f145d383e5014a25540848c3f188a30f461384b31881287635a86ad2b621bbc55c878c85c70b8c055809e943730a4616819b18490b2e1658240942f055c0aa8cb0942b28149b1495d928a004400383e30fae00dca7d8d4b24c625724a2c047008a31c2377c6ef18ae32240d18c4c8ecb1d944a28c07034a322205cc0b9197d284e6508c1d0342318a507c06500be1372504cbf116e528160108061024d27ee6088cc093eb37840d68d6293e7064c9498fe68ba7174c4af49efabf616b42d98349059627b69ae82408c2301940318610817302e465049eb93d632c40a48c6c93d7051c0a98c7482df05c40b78aee93d32944b3c8a42934f0cac2b3405980b2269a091d2490245237e35d88de93bb11dc2b648479bae211c78449d7993e293a42cc85929f926664cc8dc09373284c6038cb3035a31322e2c5c506ad26be9b38cbe933f05cc5234937933e3d5a24bc497126e067c0d48e328b4f13cc61b44979e3239740cd8ee28007000c2d384971e5126ae2d7870908b6491a4d3ca591519005e00b8018927f24fc1cbcba90356067c6cf4185872e061401749a3a7ea34c22e3c47728c6171a4d0c0cd1ae125966cd8e39034e3b4226ac96509a9267e0ce8dd6933734dc28c40fd81fa266a4cec99d0356067c6c0499d9b060694741499b80a654422efc5df2de926664cd89991b4d266e0cf81ab1b2926660d28ec8922306a4730859f1cbd236e7c7891111b5265e2ce859909a91c5638595e6859b0b3438a4905920a0fba2e7c63d0b9d26566118b869327298437d490b9b92242c77940e581f2039428e498d9cea066c780498781f203924bcc1a51b6525de0cf8f0a92eb166478f471597da1c540a58e2692cb25946bd819d1c7925960d3819b1b3d24de49b8ec68ddb248c3764565a8da1592001c155000524fe798893f1de12576a1e95af08523eaa482c75b120a16742cc8daf035a393a2edc51d0bb656724abc60517a504562d78114920b24142cf8f8e8ddb33a479743ef8dda34a41f749458eca32ca49fc19d1b8d240e765859f1de11bb673386ed120524de0d18e44926324c45dc819f03563672498cdc51dde06744814227844a089a23ac0ab08e9249e14988f29247248c0cf81a91c75248e76981a31c991bb60d38dc4830f1bb40c349118b3616647974475852a199c6698ce50c8d014e07e805308e9242e0d08e68920f333c9af8220920b240c25b83d70e3e3cd42cc8f3092073d4438f8f2e908f068473d43798dba0de2286c4df08061b7440988470a191ebe8df87ae91d323a45c784c1175923a625e924291cf15dc25e94d691c712f456048df8be224248348144903f12f440f48db9f26167c79a47f389721fcc86348cb967a100c5c2487b8e3e3c32439c5291f2e1c7c7e04609a9062d9209dc67302750fce364860907e516f632585bc90cf0c6c56248619e423b940ce8dbc90b353fc0cf81ab1b25212ead289889083112c4f6839f0a9d20e61cf8aaa905f033c989482786362b1a400cacd15a50ace328831b05120aca3fec5f519991a361cf868c8e5b0a341dc872c8a9f1a642a7426b853209aa0fdc1fb03f204e4ab047efa82612b2303c9271101094630382508c4b1aec371440f9836103a2a7c6a50d3e1a9c312854e8bcf100c2ec42558d0609542f345d98dba52a42ec92f28e8f1ce40ca450d8a1a414202dc19500b60ad61e794a925e60dbcaf292b5056a0d22320c669059e1222199c3b90e8d016e4e48b7700b61d042ff83ad2a020ccc5a8909302da186c5af45ff875a4c5a2e2d4f306b90846230845f0421094e1e080d88423084401740d983124cfc485405b95e22ddc2e28b7716a2065406c874100b617fc1da94a9121e0dbc12988b50e3e24e22ffc6db0796568ca5485e9048609643f742b98c9e0ae22f9c36f0b1f0ec445a40d9832a2d443a0858f15961b6c19986410ac6417444787c90d8e03644c6816d0f35163e3a0805b0b1e2b2c36d8641051a17cc19682fd1fe6090c1b794a92d420d640f392b529ea1c7c8c945f38d8e1c140558667254e0ec4b01919309de13b42a992b525da4f8c3fe81f500c248ec9e989008b1f2b2c40082fd065a163c36d86410666016c598836f2b46417444987b320aa497412180bf29525a841ac85f303ce4ad42218bdb0bfd20063a0858f00b62cc43fec45b01561c141d8836f2b46580c8c9919909de4ad49f1835900c225cc498935e8e07103c46f46258e0618923f7cb7116de21a482f47eb823e0d223eec5f11865156e00a855a8f771b24986405b80b614ea3c9cf51172a3c123c6c7fd197d1bbe62b8cb28b8b2dc43378b5f16a228ec57843f5880e1c7c19343338cde2b8217fcd0105fb2f745b8418790b22dc206cc39d073e5a94556405b80b600645b8405b9392061c1fa89b50dde3d3c961805b0e0a0ccc19880ab1fee0a4495a80d925ca28040f68d7308ea0bf417f81f881b3159c20389d913f9016e9f892c31e9e5af437786c70e0a061c1fa89b5066602ac333805b02be03640f581170a7a2314af185c5087a55440cb8a010c72022c244879280b73d3c1fa92c306660cc414886ef01564fc43638705030e26d402d96a50ace4b94500875b08ea0bf417f81fa80b71bbc7a783f525860ccc19886c7030e26d41d7866701561c1402d955105fa) (ReplayFast.packedGroup 6 0x32468740a999f60ca2052d3b9000e16b44fc8a1f07d2277a03fd5890ad501c66858cf10d1e345202cc00b010200047f28019139d006e37b800b8002001c1f1836f0cae01c4165886b07d6006c005836f0cae01c4142805880e3006c005836f0cae000400383e30c7a18b40389297140a01d49b1886b09120f9a038c36f0cae01c4263801b0c7e21ac13c81090c5a0d0416b871f076617b43a040718e3e006c0058059800e0f8c31e862d142a421a00dc01b06de195c05293c680370dbc1a3836f0cae17a4000801b0cae0294000800707c633ec166401b8b5a1c7c50887e11431002e000836f0cae002c00d886b04f209fc02c800707c618b4038844307ee01d403f836f0cae006c435827f0016000436f80071aaa343c66c8c6309e6049202cc2a51a1e32840548cd919d64ad40608c628037002c000800707c60faa005c41700160dbc32b82cb10d5002e1b786570016006c80d80578156001c1f1863d0c5a421a00dc36f0016105c2d685b324ae0d12005c63f082e0dbc32b85ad0c5a16cc00582d913c9002e20b836f0cae16b42d989e505c60dbc20b824f0862195c000863f0c5a0b5413f800b003632c41368cae80372e6c95a80570965002e152824f00160dbc05c865700021b7c0038037003632c4657836906421f0c16f90c31086011c656401b8016001c01b8b9b27ca12cc00d8159011202bc46a827d00b24312259cc7d0b3e31fa218c36f068e105e35686b50e3e56c42b443eb99f60f9e9c582cc8653000400385ad27550b8e00089c8859b001c2d6960d13ed09f66168c3f0b3e310212ec00707c618b42d9827d240d093e0428cbb01e232ba07dd4cb149502e650b8c791979016602480431879002e00384270852352a000c0b90002002c2d685b30dee4cdc1a2805919ee27b205cc00b010226d4000405980024ac400540018016016405c824f01720164000800b05c64fc407d40b9801601640b280010882020429e4059800201644dc86ef28e2347c65f81a918c5016600580010882020402c8ced135e03fc3c691750691016638f85690016020435680592d7a1d5202cc00b0dee016460085af01021ad42d986ad274e0d243a084310c51016617180018016000402c808127e203ec0058059010200049f8876502ca14dc166800707c618b42d986f7068a51ec0389207015602cc2b640598002002c02c80b9049f4fc43b240b98016000402c800707c618f4316848908124fc405c405980020b3400586b50d5a4fc4ad880590dee03ec00383e30c5a16cc2b492c3068a02ac90340598d5a1ad4005800127e256c44ff800707c62ae467d8d5b00b24fd45008cf303e90166005800127e21ab435a95b11572001c1f18cfb13fe533c94781cb00b10046162807e8003002c12780010016001c1f1863d0c5a1ab400889b9135e122437b871f0ad644143aa4011801616b42d9825d0116004212ec00b13fe000431a86b50d5a56c437783e714021bdc85087391a71093e040919280231bdc1a38bcd0691000600383e3059a1f5c00586df006e1ad431f862d0b5e16c400080812d6e14dc29c89b90dde30ec008851f082e093462880f32736313c194825d1e9a4fcc4a2827d13d641046824001801618d42d785b313fe00044dc89af18021db49d38a27049e1cdc37b871f07d60d24218c23b1a75000600589ff0b5e16c4b2d82cd251e1bdc2188c3b0002093c96185af0b6634ea000d39d13d6004400383e30fae289c6618d511a26351c6b08c45190a125413881bf000110c600589ff251e16bc2d8965b0d6a1ab4ad88a1b12aa0f9c2c3801905a22eea1f3ccc32782319a166c6f30015016602c8d4e8017002c166822f0d5a346c166800b000e0f8c31e86b50c5a1bd410d83e709124ad428c805b07ca35546ad85991a9d0f9e16693cb00150f962d685b30ada02ac38f89e4859b002c16683e50a620dbc32b83e70b2e21aa1f3c00707c618f435a862d278e122412683e70a2e016ca678c1514ee2e9c5c989552db630b40e18c4487cb0b3435a80b90eca1c7c00a42cd8016285400582cd0cae0f94435810904fe4ad405443e58d6a4f1c1f2805b0a2e14641f3801b019a09321f2c6b507ca006ca6780890a2e09341f343e5a78e18d431e86b50b5e16c428c94130956305494781cb14ed0b36166800b067a4882166c33b00150b2e13f8344850b16b42d980ab13c902a600880070b5e16c46aa8cbf194233646878c81085209a4950810f036e1df4054932d09f6504c6a2410988fa4a2a07dcabd197d002e00580fb02124ecc10d410981f6002c00383e30c7a1ad431685af0b621ab4960807300be03d408191f5049a105c28b821b175e016c3aa8c150ace23a46a740fb81f6001c1f1863d0d6a18b435695b10212195c142886b0912159c50941098d5a1ad4ad880fb0016001c1f186350c7a18b42d785b1258201cc02f80f5020647d41268567082e2a2c28b821b140210c439b40fb801616b42d980fb2582195c142834905960d1a005c0070d6a287400589af1aaa30ec28c8c631ab632fc64084f30b3613fc5e2400b8d5a002c68d80a5850a21aa005c00b1372001c1f1863d0c5a1224204400b943a1b7c35a85af0b620b8c61d93c70a320b3402d80a52826106c248824d16f231449fa84630e824c8c181800b12b9029635a8c3b0a324f1c00383e30c6a)) (q (ReplayFast.packedGroup 6 0x2e8a2e9c1e32a4517362b987ae8b97159ca274589a3a2162406d45b38b5217d4427455fa11a1d4440b93830b4616842af90be8b63193c3f345af82c20d1a2d6d4a9044a212a2c2c88511061eb4404818304561fac92744458db636a42c284e521b107460e88a070dae28aa0e9c62b0cbe1c74b32834a838f0a5c22241b9837237fc71281bd1c1d06e60e981b9038e3c320e9cf5d03a63b5a0e6c1cd1ca637840e98e30839b07346f281b91c8107360e381bd1bbd06eea548413244102a60e681bb015114e620180068183030429c459791e60faa2c4c0950595160e327865d156115f68af8b3e8ad7540c5684471aa7a00b21b3c26d1eb60d9a164c2c908e2331229ccb5d0b222cf229bc0f92315000600089a68a6b000438a40538002014a07ec00101f914c60008640820b00040824511800214421b8c00106e114be000857c86a700041a9451f80022b9228cc0010de1145e00096ae8a2b000493d42f380020bca019c0010065024e000809280d3000403442cf80020b3a289c00119c113660009550898f00044c7433780020cda259c001131512a60008818891b000436644738002226a237c001113d0cae000832a81070004041446580025a3a22fc00121e1110600095da8877000484a44378002580a218c00128cd10ae0009028883f000448f441780024b92204c0012ac90fde0009060867f000419f43eb80025b22046c00101190f9e000943a87cb00049f443b7800212a21b4c00127c50ce6000851486530004973432180024bb2186c00121fd0b9600085cc85c7000447842d580023c92166c001207d0b2e0008646859311cc64542858b1213648a4404790421934361866d2a3e203c7df957b0be20984023852f0d2203c42f2427f8e56433c36d8a0284fb1a5c484427988063d2a13bc001204509ae0b98840805b009c016845f1101098e08b931f028105be0b7825d933e28d20c2d3490309093e0378140849b172ca924241848238340e381c31bdd09068f58f58846b09bc8ce421587462bda107c8271551073e0e781bd03863a1a054c1cd01521c6c6298e8883a31b4cb3941c193ea381a05cc45b251212c484e84ed0c7602e20ddc1c90e35017602e81bb03aa07240ee8df4837701740dd8ed903a2384202ec1c1041e0174766420f837a071c6fd41c183763cf20b5c45b134222020afc991077626f20acc0010d6d052e00092f4824b0004928410985925432064c3b9137903062c98595165902e64d587ee815b19ec39640ab85ea083a00dc147003502a60de85ee814b04fcaf940858292098a03fc68304d501c62b1851280b311bc21d40378c9e252200dc1c10f3100460a58534801713bc11a40078b062c42000c001001601c46af8037266e006c01b85ad0b6602ac9ae92b104820162000c00b006e001c1f1800119f608bc0084001801600dc00380711abe00441db8c1d000211941178d4e8003002c01b94a71942000400383e30b5a02a40d28d1f06760d049c996d7174100de01b806100ca00042a280a480b3002c00383e32dae016201bc00b197e021403f80010a764f9c8fd84fb006e01ec22080010b5e16b400591fb015a357c9c68a08806f001c00580ad1abe10ac01b814302ca05ac0af8c631a1e320408582710a7d02b600096f0815302b400089e0814b2074000861100a2013c026800b0b5e357c6758d4519ea174a008c0010b5e16b4305800b000e35546af8c6309e60042005c00b000218d410d95e50e85002e005807f80e200042d685af0d56331c68e81948017002c00086b50a764afc21b92b50a3d015e96083468017015c038800100fe002c055874480ff015c1a5407180024e5a02bc71f003700043a2401180024e42005c25d068d0006008800b266e0004008800b0dee18fc2d6862d0b664ac49ae82d904820d12008c0110cae002c2d685af120d0046005800707c618f431692c123ea0ca2000c00b000251a400840018022002c02b92b10dd2102400592b10dd216bc04080010c6a18f435a863f22b64cdc9ae80f50ab209dc126830d00361be202bc6f70023002c35680110206015c96086fa80b318fc2d6862d05ae5bb45574057801600449ae886a8023004435680570df65c3c00540578022002c5ef87688023004435686fb0672002c02b8001000e0f8c67d80a480af18fc316871f2bf6086c3a082d70dd201fc1d9401b99fa33ac1728c428023001c1f180a900161bd400d93cb0021006e4f780118dd20f92005c01b220a016400d8011068a002c038816504f623142d685b324ae015c3798001252e001c1f187d70c7a18b42468cbf1abe343c6a78c1d1942054c1388465114a085202bc00b00e2006c02c801102ca16b42d9834524ae09ecb6e88c500ad01c600d8011068d0166008800b000e0f8c194805919f633e422080ff00360d1c1a2816528f501661948011001618fc316805908fa0b6400d83472a7611040b2853d26e6404202cc0110016000436f836f068e1bcc45089cf00e201643ca82711a05016600383e30fae093c01b8b97223e01c2008c00b000e0f8c31e862d00b202e40608165019233e49a180108193002c05c96df00b200044ec86f30ffe001c2d68d4f19b2357c60e85b708ca276a060c00b01721bdcb6f8348817301642d785b100160204b2d86df000e00dc65f8d4519fa0214024841f0dee) (q (ReplayFast.packedGroup 6 0x565405c40cd87ce2532007c167001e418c07a8ce325fd02e6aff874308b646b43638705254e0ec41a38001116a10442f7837107ca548c03086fb12e60f4c06680b88c8f464c3a1445d852e117416543e98b520fa44bd875c8c831f643774315905a1fdc327846b0d2a027418a921e8c4b06ec28f4087810e44cc52a423b86d608ec1a24607ad662fbc2b78be2890f18ec39a8fe6849b42bc276848704990b8e22584c1161d03a6365952107920b8a06bc0d71e4603a46d94603827a26b2300c67b2b4d126614a84988be356948c945e5847e1102299c6650a2a1e6a0aac1550a65001e00386a88bab001c30045c9800e17922cbc0070c8d071e00381c68b23001c2cb4471800e11c2016c007005905ae003816a830b001c0c24585800e181a106c007041902ee00380ba8a7b001c8d14501800e24ba25fc0070e05121e00391ba88b3001c49e441f800e24e2205c0071a450e06003893486fb001c205432f800e24b2184c00706f9002e003800a85eb001c20f424d800e244a116c0072729087e00392148433001c48041fb800e23fa0dfc00711f506ee00388f2834f001c476407b800e2392032c00708b1018e00388e080c3001c440405f800e40da017c007005d0146003807a809f31847bb404d98c23dea025c04b1f42167c7ce404b8b363e6a023c6cb098e15a2020c01f17ce28bc025801f0082546c51a8a53051a546c9918d2f076a1a14326804714a21aec19786410e221e1c3518883148e208425386c10dc5012e00f8a4d003e294c00f804117ce28bc326951b264634bc1da8a35051a011c52886bb0daa17c438887871106291c410832b0d821892023c007264619341da951b146a0b941468d2f0d0a1c1c524836f25ee21f48048381070a1a740b6825d005a3f54aba84ef148629142b68585145a071c35540419482007e5f395c3003e529453c8b3b166a23d4561804115d20e8c0258b390d765a544428883008e2caa025c64d166a0f3c53c86cb25e652a40dd836f027e090c00b86fb25ee2cb42f488850dba526a020d15f26f2560400c839d154a0c6c0eb87dd0bd2568c59c403d88aa0b2a00fd5c3003d008679186b51e39007e00f87392bba529459c8b3117ce17c45618021154a0efc42f882106122caa010d4a5167217c436a95e517ce0f3c86d8b31254e0ec44158b330c961b9442f951f12e20c5458a91cb19a651b42b185c518f607ec059823b116a2f7c01e401fa94a2cd2003c041000e00843928062800f013400f854500c2013c02f804d00c25aec0258051008212b400f88b9116623344618577043e001c0df405f80be018637c873a80bf007c02788c6809b1be425f404180be019426d86ad00431be43a1401f8042007c17a81b500c2017c025804d0432072c502822d28e2069a010c01f00a2013429e851d0d5a00842c9857b12f900864ac858112d1007e028804d0a7a14740da806100be008400f804b0432072c0c7804100be019426d8061114606d410c8051009a14f428e824d040625644a0853d036a018402f80510096013471184870a02387439e82171e9508b6026804b01c10106020822c8a7b164403080652d8214f2116c1b5045916460da806100be008400f804b009a064410b81ca845b08b44a3859112d10936028804d1e963a9c7ac8727224d069e4518021003e06d40c7804b009a1724126875b034e0e349a0454580b6292225fc06100a2013403285450a3912661d7839882f705ec2d0435da00e1caa132c6db23ad08f628e84f0809f013c02683cf06b901061e19110800f100c36e8677089a0104429963d000e2094846852b0a4e1fec4248887093617548e984bd097e099444c8602843f1aec48488870ea2087c4af88df1275087e29488e71f7e250a0dfd6bb00a206fc45d88c32d8222e42bb84031f6212f446341bf809615fc0df8e1f097a24720dfc04b00a20134243806100be06fc10f406380960144256806100be013c0318065121e23dc49596bb0e72304c48a8921123a17c425e823d1f66126471046f9809e01341b783588de31964b0392f08ddf19c4aa146e98ae244c2366ca7103ed1ade2cc8f80846326fc4e889c50462271a35ac59d12e91aae22886aa8d5b012c02882f52d7e283a355c66905951aa633482cb052e249a300c6cb0c02071a314d22900321bea300c2d5068d16562b78628866f044c19b40c38b2a19e406186008c4315d47eb450b8f9a224c310408d8ae62094449850b0a9100fe046803e8d4314d428a46979d6a06dc79a438395e20e0c5bb41cd83964ad40e646579db23bd40d481ab1c82368c95a832903950b8e1d692df0cce5484a91915105c5191e00585168c83193435d83a30e2d1046382851f0aa64a9a12cc553032104de8548136827b437412c86830dd60a74208813d246518fe21692ce8c7b13fc098437b86f6303231ac3b503f10d8e0a3927680cf13fc2cc806684e3056c1b1400984e20022316c3e72ac1121e3948df287170e2c2434047905a011a1c4c173144a1ccc35086a9211a5274313861f071118a60b993808bcb1b2c1be88fb096b0ed42f2410983da47b43ad40fd81021bea029c0fd00a60422091c12310c5119e26f82e4888f118c1f1940d08ce111c25a8b25095518463a5881b13c5180624e87fb0c0117be04183468bdb4d5cb528aae8abf148c2af45e582da) (ReplayFast.packedGroup 6 0x9ac3a3828d1492272401d817116bd00ee5ba8b710c9a4bf41468a4913922d0c4538af12a362dc41468a490c9a4bf44e48b43114e2bc42b48b5f166222c401d839d06b612dc0c392df0cd21644a749522851b57545a1836f2d9d09ae36584c6812b02542b042018be61d0a09dc577169d028e13e81730b06112c051839f153a04ec7e594b507721a9434c869f0d4e52f209dc27d01460e7c5588a9d06ea1b2c1d0839d0b06118c2a3828d0ace17b2051c27d027609ac05186730d1a2b12051c27d027609ac14580a30896160c0b9891b122e2b4433d8317063219f41748fcb166e0e143c494a50f9a484452787f7040211ac91b84ca8277112c0b9854f0b062ac409d8a9c851b0a34339844b02e616a4233851a84fb02dc4e7412f8c021f4483340ad910a224c13e90bc811b0234231856d011a274c04689c10976118c26989c30dfa1124338864f20de46bc6a688850fee20b441f87a308d61a4434a82a707c617a43a289cb0cc626a2046c9c109760234056812f1396272422486710c9e2c3c41a89c32cf21f9c2d0857f1322570c4e6408d811a1d0a097d54b138502b64e8808d93921b1c4e084490ce212ec05689cb0e72275453e8b0f011a224c4de90cf0c022734a2889ac815b1ce409786c71382112433884bb13aa29f418989bd074e0a2c146828f015a0c741bb8a7e874f1bfc32783e9138502b64ea84490c9e26f405689ad05160a3c18e88930a1641c4867815f138a25844e6431d8892193c3fb882d08d64c143da86ee86271bfc2d484490ce2193c04687f7105a5844189846b0dde0ebc15389a886270c4c18e89a8811b224c0469071138e052c4e2431d889219c43fd882d062a0b844d6431386260a2423c412f9382199c32f89a9139616a439c89d514fa0c4c1458289137a26b409787212a0504be4e4846309a6197c4e5862b138212ec4e186550ec617a42f5812f0bc62732189c6ff089219c4327850710a2224c42e9071247a433cb4b89c5076a180c4e6421d96064aac10e8961081e0f7ca5c42ef89de00ba176c685087503a61d8866701d2121c1fb840a830b06040c242e3875a540208ec11d005d00e63808038848b09143d38652806f2d2401b83af293e00dc33383af090601ac2b34037abba00da090c825112641dc2a540bf8cde112c171808c806f2d043a18121169a0eb45a1803702da02fc1da95a50c8d02fe382896b09be25b201bc5730cde0eb43658501072a0e641da82870c76191414d923d0622224c01b87b3105a2c5c188866f154e2b1459f865105de0bb41df96530d2a02fc12185e9165612dca839253095d04865a2812116850c464338aa6824304845a085b5154e2d34188882d0e722d2c40583bf078e1f2a188c7390622290c2ba8875154e16d45a5880b0d7a43cc59f8313165642cc1968801026e0c6c3058f84862712f4226897f13850c46553864b0e02529459584bd0ce2113439c8b4b0b660a249e487ca82432d045a18311154e0c4c09088932c9215f2090cb4316820c4455383130bd62d1c2f4866f0c9616d42d48705105a0c7458b866502422b1414487db16564f7481a839282430a6c09083c50d061bac03182ca863b20b43fb864b0b520e9a189c5eb168e2d042b9866f0c9616a4521831311261fdc3d9882d063a2c5c1d3c4c10896254ca9a82a708d50c4e521922506262b1218ec6650bd219bc38287fb105a0c7418d868f158a0a6c34191b50f020b2c1ff89b116550c76332866f0e0a1bbc59584510f024f74239828704862b141de82ec862315cc325831110b63f3491e9649076a0c721c9c705075a110218ec309167d0c4633793050d2657e458b8665154e2cac18d845108e62b1216dc45108e5029e16380a717d10b1e2b9858d14910a56260898084f70f6c2ba857f1601076643f9582838313043f340b9858e07748aa406b88c601ac05c40c983463cd205cc705076202e43a1864706de020c1b4919926be568a05cc7050d960ec432384370e864ad404182d507ca0cfc22083712b461ac41ac957700c61774298406b817201ac4ea8705082e03240e081b50922199c36592a70762191c3a18563256a020c36f85f306de488428f95a306e20c841f283c106b246642ef879d028648ec9af9099205e20bc15e8999127e216418e8b4d0a462b720e0c70500b604dc1d8823b0c8e0dc412d833f221103265bb89d514aa1c1420b821b0e86032436382030e0a105c33383af052a578c1cc85172bee52dc91a81bb0162024423a82db2476523413d836900a2070426883ef0406042421c84ad03b2166419c8ea282ef0654296831080d702e4382841700d61d0c1d7829507320e4c38286c72bee0f9c0c880b108ea48ec1b4864680d702e438284170e8601ac064c3d30be501ae0da80b90e861b1c36f866f08a21c1420b84910cce0a9438680c9254e0ec41b786472442147c45a8563233217bc95a832107ca08ac26f83b52b460d640a1923b26be17a43ce8177205e1a0484c85d5057a1364298805b07aa24fc4cc8859096e09b41b287bf0f421f4c18e83a7082210a41f6806b0d8a16f21d3c3a7144a2b2218ec26d06ca1f0c18e86430f8e10444ce94030026043c77e44119d62316c77640c98e0a105c4d680c913921d0c36392a707620dbc9108563233217bc37d89c30456271c4e585e90e62192c362883a8173))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c51a8a491322086c06f81930e7229444f495cf028e29049f380170106114434289fd07ea0b2c029847d16f2473415e8564828f26447848147145a0e7c72141479e12390c4c88707073a0e5c0588010808301045248a450a4600640a38a4701be064c2b78f0a828f1c1c52484550ac63f042bb879b0ab2290408d86850a6501065248a4514a6105402089908267220c4488616826320144048fcd1106185a096d0cd07a5019ea4f80670e8101ce8d4919b1ab201cc65540fb81f6294a00dc47f003504ae9a480ca819306d41648657039a066c064404b80963ce4b548f3c824b04945da856f175904962bb8571179d048e0c992350249043e2788436820b157c39940f38a461b6c2b9900f088a204430f962e81e352944c840ed85e60cb2002c00503c2086a073c20f16ad0396469851481bf05bc4db40d586fa0c92049c6af07c902263928086807f10c401f40078d66001a042c573071101e6129859680cf1c2c23a405f851a016a02cc1eb231101163828780806700a408b85c4803703fc1a840138c56171a007c37d097d0026365870906420d1a002c00f00120ca46ae8009001e0ca40028d2d19460754384870b04b9003e00480132736003c953971f256a321c4c4873e802700140fb800901e64b041ab40118a3e0dc40dd400f801e09c495a89fc801f0014004939b00220ca4628949113f6003c1ab40118012001407981f704424b042d7400580124e6c9fa866901e6011403381b503d207c403c80d527a6006c7ae8ea5002208ec4fe8013000a133c25284a900be0d12002cf1504763a942288669000a40cc02f8358800b3d440878f5d09222544255850508420cc4099946d1e421df419e826101e200140a48f2a8023043c9fa8451273619a4079971f057e0b1404980331e260edc790950b1ea200d41338f4901e2141400884211eae14fc21e81430292313c1b58f2a80370024022806727ea03cc9cd92a703e2548c06a93d308a201e4a6486cb0cd2066c00d82bf012600cc1db950b00b202140ac82d501060f7411e40859a720d3472d4059801203549e9939b27ea19a403c801b00660afc1db82c52e3e01140cd806703d207c41218059129e53d44c68c171c5a0984210814705b901660f8833b06b1006e022819f00124fd4079808900ce07a49cd81f100b2035403c94c9036a0a944fe8d77010a0d8c3bf879f00263da492c8f63067a0b0c7c3801b1edd004e9cd823b27a61b2c9fa866901e60d340098227068a096c16a82bd03f5035600480450796019a042ceb3033e3a9203cc00927ea03cc044804500ce07a49cd81f100b253240da89fb033233046ae8c83058a0cec67f801b1a21019e194870b0e1205ba02cd4a517fd01160048ca3065207c474793f529923c340f48ed70d9606d49cd808901e6321c1e593d3008a3bac0ac834d06da0daca6080510376133c02d833f0b3a305a022c35f00363b9416182c50689006e0a380ed04da0d843de87c10eee1e44098814f0425004e07982748013002406f8ed700b2004c692833b1dd6054c1a08edf04d2368407381b506c21f043c882131e1a3b5c651859b00f1004e02c94530012016495a8e8f1b423b5c692834106763b7c77580670026021443082ab00363be418191771e0a09a40738147008a00c46519145085a01e2042c2f920c9004e00480591a4a0cec77583411dbe09a465192b5002601e2033c00900b2349419d8eeb06823b7c65192b500ce01e60418f0880cf3a3c77082691b423b5c0738147008a00c400980671e0a45dc16f825f0ebe1d3420e86b880cf088c134842d048a1fb416f90651dc9004e6d08ed701ce3a3c0a38045006212440098f0109463c147868d6b024618f2004c05902a2349419d81512a2a04ac49b815700b2021419a92b5020a043c6908d6b00ce13fc09687930efa1fa406a85450a82166c018898702ce108c07280790886469400440e581f2137426d94c9092210141ea86cb0a3e0b5427840d5a56a0392004cf5f01aa0022033c1051a4235ac03341679e9206746e84151810a016407a816103d2085a095c0df066a020c02c4123885a1df43bb90c30c7e03bc6d840df81be0162042c059010a037e0b088d6810b0164692833b2a2a0d040918269256a037c042810482473c4c0ce8db6820b36340ce8ea4810b043c0a4911280b3101c10d840704e203d4042805922b6211c0ef8e2d021e06d40958a8b0efe1f14082851d00b6166411092c117be1dec732902b2a2e48ec0689358820b101c13880f5010a01648ad884703be38b408781b502561dfc3e28a8b25822f7c0338e650ef640ac25193592a2d01662038271010a03d40d0915b108e363402c8151036a07a454584ff024613cc8a784332582019c18c877b09464d6202cc0850342374420380f522b6211c60f812929261de43b8815103d22a2c28e92e1229e016c2cc822125822f7c3bd831900b204149ac41518436101a042c40701ea368471f8151042e0794747808522b6211a0a8ce3f1b42101c0ad81691d1e211c10d808582a2047c04e840701ea06b448581a1036a31dc545877f09fe1f14091831d02ce3994b3c902b06ca021477282691dc23b7c16095e8863b047c04e8221080d0c666c68dbd1b4237344608dc285bb043c02281b701de0b72189c0632b410ba65a8859316ed0a3e27383ea8077) (ReplayFast.packedGroup 6 0x1b64e0801f166d00d6036803503ba072470240359c2e0714791400d808600d43ab87590f3e1dac006823280cb11bc00a405184a2019402880f5096101360268f22826b0f9c12c83ea8193236c376813d0352068c76a85991db101768c98139026a049a025c3d70e3e1c64382819903360534194805d00961cd41e98689008203241fe845f0715017638283d70e3e06640cd814d06520ed402e8040833318ec1eb871f033a012c0cc8398833b18ec1eb871f2621066e0cc804b07ae1c7c0c98815033a1ce40cd419d8082021c1018689030e1e3c7a9419b833218ec1eb871f1fce064c2a982e50e85066639a874307ae1c6438283e70332253404582590a2d066638283d70e3e1c6448292b5067e1bec1ac83050bba0564b7a8553296d053e07283910309053646d893f029e24c42cc814c830b10c44dd82ca83031bdc2f740578436015ca2781e313c5015e02b821b262e42d485383c12126503c9a48181030a060e40d856707e20c4a0bec17310f505ee0e18d8082f30cac29d4169a7061eac41141678aea3c320b2c2032cd9055e2fa86bd223a1ff4437822b100e55b41a541558a4a11b20a9c57302a227c41be840f03a2271413f855f11290546142869f0071053e2cd859f033e3c1a0a6c8db12f23b620a4c2b71391051e230802e828b15dc2b789e6807f1a2401f413d896e16e42ce85991c9d015e081822f00ad043604885510a3903ee0a78b4f0ae62d72079c165017502fe1b5836d00a102b633d8675135a08744e640558656016a029c64d089a19c42b88145097a1bbcb1e849d093616842d2826f01c610940aa40458db21e92020ca49008a294c0208a3f1486293cac188850fee014c2918a4500aa02b452588bd2c66291c2538a40815b01540568a431492014c2918a45008a294c527958310fa42c430292290e822904383921b2b8a103452390ef12d9015602280bf0e81014e521804514a629245279583110e1d4443e8fcd008228fc26085a101e629543c7964900aa014c52240f3948601145298a49149e560c4438751008228fc43e90b1110a1fdc05680bf01e6290437895c52c6659341f18a47149629144ab84e70c624902079ca43008a294c5248a4f008228fc05f85f701e6292c45e880d148e129c52240f38cfe02b436486052a0e0d3431440bf815a290c0228a531492293cac18885105a1fdc0208a3f0982196452689710cda17a46849535017e290434284470cc62f9c64f40bf9492010451f8a43008a294cac18885105a2934336953512e234242f487f7015a196437e86f108924004ab483e3054e198c51640ad808a1d12029d609148d01165248a43008a291429184e1008228fc527864f09822aec52a8019117e2904342873914a21b5c8c08a4b2b6a1fd442f8447231a17a43488be70ce628ba022c0450e861b2c2638052808b1ce452a832b148e0b1c02240539322010451f8a43148e159c91592a7146a293c3468a2c808b010451f8a43148e293c05f904b14950106020804500a60226332856315ad01c636188570db641c4098888f249e1d3c0d4922280a71d045248a4300e2294c020804500a629045278415051e2912038ca43008201140298a411492188c2b18739148a1b0429d85771f81014e22a868500a6199440a85350f35014e52986c305da28b434284550e161cdc8598a4f076a0e045178673193e1c3c16592870cc23422022c0411486014c044804500e2290c5248a472b8a423444380ad14a6560c52740ad9486010402980890e7201165238a4914aa011452095c5211a1ccc1da80ad0612294a056d5c5211a1ccc1da88870d8605f4901839d239e28b2022c4e30e82295416386c7015a1b6452681a7008902b633282db149e28bc4c88a55237e42f43d4885b111e42242a5854902da189c30c8499145a327c1df85e924523424ac9822b0306069415840899486291c2718a490082118c45788ab14a227a435f808914aa0b1c8ea86d30b9a05ec8df8a532cc6201443684f50e9244741f185e9231a30d2044ca4914a2293cae78071aa362902029ca43148e29240208a450a4615bc527805314a214ec40f8a410e860bb4859832d193e3dfa029ca4f1492291c522856f0a46138c0298a4108a201c452a866f01e6186c36d91bd0b9a05ec1ff816d14a612dc256955516f212641968c9f132206746df407180a629045248a47148a15bc29184e306ea0bb451686510e72294c361958321c2225cb09888310fa20c440490b10b4213dcac78fd1098a0534086844f02f1014e5248a45082a238c529873914a901065278a491486010452a866f00a6291436d85790dc259245298893112219943d68813201e0ffc0448a4708aa158c241839d158212dc9538071145a02745bc82b3145e238ca408a408113291452a854701be186a029c0411486014c1958a4680a729543378a351492151c27182c7015a294c4c880df144a04842a583b5011220b4846806b112a28b4867865100a502b6337864d015a400c92f882d076a022436c8053827a2932020ca49148601040298a530d86560c441887d101242c41358a4709c61ba45208745026e051c29080170de6300c27a84f707c6047c1a192090456342407d414794a6560c43e90b1110a20b427186e91482114434295a317ce0b942f48a2f000e0efc5164053948601043118a470cca)) (q (ReplayFast.packedGroup 6 0xf42bc86db217a224c416889100161c1432886ef0636238c562821d0796147c2868b4680ff077401ec03d00ab0154005403d807a275400580091382270c39c89d12cf25794172832b0cfe233c4e2853b0752273203cc161256a529c541407380c21c7c8ff85991ee1018635b8f7c809717fc005403d807a188c0258b5d0012114c2b18b4d0a464a9c55b8009167a002c3828b8b097a19442d08835106620b440986ef06f23f2c10e8b848097002c2b192a70c46002439c853b09ae01b49e4832d042e15dc5ab820f1ef900f601e87390012134c0c3800b2bca0cac33f806d0a76135c7dc8577167e2c645ab8b590b622d5201ecb2900122d345c5832b0c9e06b459e84b908a62d743ef852316fe00f455b92010bd2256a01ec5230fe5002e005804b00820024039821b0012012c269818700f20104382803d09ce147a005c00900160104025807916ee2cc433c8b1d0892061c5b88061155a199c1d896550186224c18a8aca80c3002400580410096018403c8b7713922cc458e86c71ffe1fc47e690091dd23fc45a8814b15e101e639c806180c2065402580090656135c29d821b00823d6410181d1139d01ce10181d1242101860ca8041001215ec2bf832b1659012e020800b001219942b184550112012c10d81950656018429d80c104a21cd424f40618096065429d84d70ac6012c0ca821b01121154332804100161e6c128849f1eb205b439a820300fd012e00484550ac61ce42ae816d0082012c53e961700fd012e2b1873901120104b0b8061254e012c101809680c3022439c806107a500f601e8f5280c31e6c40a856306560024382851f06de13bc299883d060a1f9412783588097086c00580091e7a0cac01ec3fd0b7500a601482cb01ca0a7414c8060801700f400583b50be21d0a01ec21b0e7205e401e800b076a1ce40ca8009102a134c0258736807b1b2c0058739032a002440a84d31322052404684c70a5a14ec4e2857b1f71002e1da80090e0a002c35783ad007a18e40398737010d00f610d83b5007a002c1d684e70f0601e438f855c80f3139c0ca853b09de002438280cb0aa60f5c38e86a10e864aec464400b80160ed403c83ad010d01e639b86390bf1002e5f3800b00f20102005c71f001501e601e80090e0a2c0c195821b08e2065420d83fd00f25b947a588cb16b901e610d83bb02be2bd45748aed1a5609e201ec3b500121c143638739007a021c03980410bf2021c1da800909be139ca6a8079167a0ed40608b5d170a100c33b85d880f30ed41dd8a2715d22bb457a86790bcd01ce322863908c2588c10884ef02b100f61da8459007a155c28b403d8d8e0ed422c845f071e1ce400487050a2e0bd43c1807904ae1a2c38e82ca801300f438f807300121d0a03bc0a900810026363803d011e4ad4004856308b6034493e8117252e044c03b806f12e61874096953d031e1064048868107b104b601e8009022e1b1c38290af0269045e04792b5001201cc22d8117235a12641e992f2822f0dbc910808f256a1214047803d08b6045c093856312e601dc95a80d124fa1b1c00480730e0a1eec11c812d0a2245b4126823c825b0344ad141178e0a13bc28f40d1811e031e3828082811f464c04740bb809612c2007d0d709150026047803d0e0a147c27784ed001e002438f80af86de1b2c382922100ba17bc24283590cbe1eec2174009807a1c14047851f0aa613b41b7856308b6199c1d894b302d601740048585015e268a047c74300e75294a8d803d08e21b2c10d81e10e7214ec0ca86850ac6116c382804109ae023c33391ad0762117416594b3038e01842778117204a01cc120408f8e721a140f0803d0ac6023c0ca84d70a762f9c172832d0aa61c7c49f89c504fa58c201ec1d30079025e5a88af116ee1b44556407f8436091495389c513aa26f44d4815f0db61cbc145888f0f9249e41ce80bb0e8500f67f5845b0aba00f40c4821b048900f604b841f298a3fac22d80c72ae2593c06886892c020a6421a803d259201fa063c743254e016c20f855d0e0a0cb4063943f06de5a841128989010615541098fcb01ce148c2bc8fc0818f16b43a140979fd601040fd8097010e0f4c7d140978d12116c8d6855909de15747f58705031e09442998097012242749ff90d7086a031c096824884a315742ac84ef01c902ee38280ba848b1d0c38283ad0177060405d41d3a94a546c7f484ef0d5e3fac39c853b032a116c2ae86850e0a086c0c780e50a660f5c048866712e65a7c1f2843503a6092211ec35706b20f4c181948084671b2c391866509a508ae0ba85750c4221f4484869b0d3a21c42a54227ac92433c5aa422396622cac55d8b2c842f14ec26b8fc084270c445a441fb85d215ec2c08b5c83e30c6c55f41eb8a52039a0f2cb2b167e0bac5a241e19fd61c6426341dfad562d920eec7250e8502364fc808d162d074604689be807b1c14332803c8387028c57b400b80161dd42ac41ad8ce219bc59e41a586562d920d1c3ad25be18420ced4db075a191a0cdd4db0e850666020820316bd00a6014802307ce01820a6c6dd0a7104f61c68963011606042aa805b06d200449364053ab8a014a00ec6872426007209cc4ad0c6e1b2c1b7916d15b2264a028c6cb02b609c40f38919095a18dc09e8139295245b412b85e100a104f625686cb0671) (q (ReplayFast.packedGroup 6 0x6444e88a10056270c00886bf0abe270443b94a50dc61b9c10d899100fe17ec2fe82068017272400484fb0e72273c118866513a2002c36589c7076a00041d69349072a270c0b680248057272427d800901ba05142bd80f08017002c00e402582d2206a005c00b004a00044d4828b051226f44d683ad1fb9009600089a9139e1944380800b139200943e788770e662754015839d075a26f4ad5932313821134338875c80571ce445a89c32b7a2742012d08d139215bc00589c32292157c4e086db26462752005c9c31392002c2bc86db020a0072005c00b003b00244e3400b801627541e18009079e037a005c00b13aa27242b7800100120f3c1e6819304fa0cb4773400b87862752000c0250002543c0204001801200040da800b003a1b1c0914025803a00040048705105e147a00ec00b0cce00945ef935d0762007401580550b5e40ea02ac667001600945ef935d07620074015921f27960d1a015c3732e1e08b490f401d8762002c8c9802525660ec45ef8667279608bc16c82d3047e007430792d900560fe2012c06300160ec48c980892a46002c1d892a700aa009436386df00020a9400487050a3e4884ad1836f23320b5409394e10ace4ad4037814326be01ac1ac82750bba556c16783d31332216402d860701ae0d9a031c001138a018c894811f254e00242b383b10002009406e89c90e0a147c035919909be28a44fc8a0d143e1b6c8df86c5100a493a044c58f00c70dbc005405580161c141d88180804b1ce4005c00b003b0024aff400b8762009400e80010012065400581ff0436015c26b805500c62d3c5a08b6716c21b5c270815716c9018e0b98063167e16542b7918480c70024af095d101f615bc00f8b5680ab00245798aeb15f22bb4577815515ed002e0ca800109ae002a01ec82f05c9002e005803d00c603a40ca801d04060104000853b004a0024a5282e500aa20bc4bb8f9680c7065400e803d04060104000853b001203ec7cb819f035206ac7858e7d1bb24c3c2df403d800214ec0ca801d00c601fc1ba803c80ff00240c980df1da9018e00580010a76065401280091eb203eca5280558002002407d812503ca01b4ae7813a80971a14355403da54e00040048f590b0e03a40c9827b127e1144058938f16f202ea005c009007a0dd407495212a46002c1da816d16ce09945c6403d807a1d0a024c1f7008100f6953803d000214ec0ca801d00122e1c0258193003e12f40248f591f2e3ee40d5847d1bb1012e5c392a7007a000429d8195003a1c1449f80b1271e02cc064811f256a012c02083290399012e00f849117fd01262bb857117a100f60ca800109ad002e0ca800100122f4458380e900162f9200ec00113a205dc00e8025138600044e284e50dae0ec44e489cb02ae273a012d2a707621b2c382823f268a46ac148923b07ca0d2a00ec001138a1b5c1d889c900121c145a08a0d09c2055c2f28a0a802315dc36b881f178e44c429c89f91046288c33f9614800f1c14003400b80120ebc8e78037096a1262003c6c702b1000633380090e0a1b2c95383b1000200443a1800b02b2159c25984eb09d2001c0dd806304321234a2289f305e648ec1b49192802300041d892a70d96199c004870501d209dc0c9800b09d613a400381bb0ace12cc10c944500c61232003c3b1254e002438284eb09d2002c01780b10acd0006333870500220004165829705261892000c011000e0ec495387050002147c09f8371037602c46698743003a1a144688735020258d2008d2a70012009438283b10021001e1d88705000e00449538009004b115c2b3400b804a0042003c73907624a9c36587050a3e0dbc000823b0402464c1e59109000e11bc37d83710bba096a004c04b0012002c01e862303a100f600580491389002e02a803d00960124392800b00121c141958453165a12f403f8089163219942b192a715ae2aa45768651011a089c300821d158d02364498895105a1d44a9685a10bd256b2044c07f00aa012c004804906562cb425e803d0e4a114c327808915520ec4365804b007a1c94382836f040217bc37d83b50a1d0226004804906562cb401e872500aa114c005804b0e0a0a9486387f10ff23f3443282272172021e10e80e6809701241958b56809300f4043807f20e22244409804b0092002c33c86db00aa15e43828af706de2d2429183792146403c1ae8b810252125410e835905e22b42043c04900122cda024c07f0d8e0124afb8087007a015400483ad15d2238c575404989f600f4004808d00aa12f4043803d0af21b6c85e88950ea2224c41687fb0fee19bc37f800903a202242248ffd218e2aec157846921724c14587820b04120124200823505c258445a2408980962b9a043c03d00aa15e436d90bd112620b43fb8891001600243828087011219440e8808f0dde431c4b7821d0796147c2868b20811f00f4004808709f60232044c08709f600f40048089011b088c58a4089810e00240c381d1007a01542bc86db217a22543a88893105a1fdc5608f270b4a2c5c47c88fd0a56149c105864f21724c1480a9001046a06ac19940878112021c2b18009254e2a92044c08700fe00f402a85790db642f4448881311261ecc005800906de2cac851812925e60d641da83cb0486213456140878ac6021c02a803d254e238c553408780aa) (ReplayFast.packedGroup 6 0x3c17f404f80025a4c1a4404d801602040638c5e8087568c015403d80020024304899501ce207c664402b8e86002400681930d961c1401583e7032e0244ae0402b8e860034004803c801b0034021802b0016000419380eb1219010e006802b00861c7c000832d00161c14203871d0e861a1c232404380560034005871f080e525c4c4402b801a000430686cb0e0a0f92006c00b001a00ac38f94f5018e1554006802b00161c7ca7a800100862182015c00d0002002c42c84970056010e9cd92b5159e07d4524402b801a002c24b88590002031c2aa809f0041006e005800115ee0e7c558400d809a003400580012736002457b82f716e2006c76b92110c6a2dc4005800916ca0004558839f010a00ac5c5401b96e2002c0048b6515ee0004558839f0516245c48d82f72736027c180801b15a2070c02b831709022d2438f8eef1bf23b2c776820905ce109c49984c88037002c0008ab1073e0b7c48b891b16e2002c38f8eef1d96240c9088209016a3bdc37993c90e850036006801b001600240b7807f0099006e0058001001218240b981f1153d00360058001009a4e6c02781b50112017402a8dff1dae038c104800d011a2a7455f88d9063e006c782859d1e19006e3288001273637fc0218ed70e0a12dc29780ff26ea19ac80b8eff00d601f43e680c5105a1daca118690801b002c76b820900024e6c6ff80e3036a1c1416f806d00c614bca4a80ff26ea1a2426d8eff15b64aec20e801b1e1e3b7c13785b70019018e3dc8f050de6062a02ec089009a013c000939b013a027c02a871f0126018c9e482df0e3e06d40058743010e02141da805d03e5021e180800b00022adc4928929011d018e38f806301260b7c02a8301036a1b2c00580010e0a23ac54f88ef063e021c15493c90e862bf404b868f12463b7416a8cde80c7024c02a85e900c6025c9e48afc812f000454f86510cde15cc544812115ce20b4afc959715d1018e16f8001012e018c55b874309421bd40528aa8812f0c040da800b063e0e7c7778df9097a240c02186f3010e1d0ca5288f48127015418081b5001600040468a9d157e236446e808f863e0e7c043408d80aa0004004831b153e018c55b8355025d0226026804f0002002403f8608810f3b2c7778df9041212f4261926480ff00049cd876e80db01b43a1404f80160004004807f009e20e40cc8614809f01040058001009e002c00082030aea3b5c38f8ecb073e2a9c2718983244e2acc39c8ab680ff010404e800b00122bc45778d2b0aea200c76b8ae709022bac76792192ba220a427981ae80db0f440fc406b801605cc000939b23c20ed40e281f90081015e00080090c12028c617404d809a002c000800900aa015c5588a9f155605cc0318743156e15cc09784a1153a05fc5544063800200245558ab10e7252945598aa52b9e2a9a02bc04d00aa015c0318af706364f2455f406380160e7c031802ba94a00ac2b8806c80c7000400493c90c11015e02a800b07ea1b2c00080090e0a1d0c02b860916d62d94337836f0796087405294a901061bec5b180fb169e090c2f490cf20f2175a02bc00b00c60e7c02b40638e86015400583f515fa2bdc2b9831b157e2bdc365870506de0f2c10e80a52952020c37d822715ea090c2f4886880af002402b8b8b2aae00aa02bc74300aa002c1fa870500c6015c1b980930a31018e005817307ea0004004870501f60e1c44780630942021c113406380162d742ca882921c620dc1da954880af01540008057014a3f2a02bc00b010a0ed482c40558002017c02d82fd02fe1d0a026c00b000200240268d2b03320104101804f955a0e7c3a38382809b013400480df2c150136000800901be364476582ad155a0ab4020804d0016002406f8164809b002c000800910722a8201cc0090e0a0cda015c00b02e605f477a4025801203ea00ec3ad00ad002e00580011351002e4e1802500161ce44e2801d13921c144ea8039005602040c04039875a1722015c025139e194439c89d50cde00744e4800b138a00ac4de828b02a227041b7813f06fa568c8848357135a17a412183b5111900ae012873913220074271802b13aa489c4de402b804a002c39c89c5139200741d685c913a9009600589c50e86009400e89d1007201344c889c90aea59e400487050056064c4e080df08a21a14785887b01064f9cb5c80bf068d01364e4801d00121c14027824722be04fc28f804d0ba213ac1ab86cd06da0dac5ef95d315060354b2285c4809f1c144e8851f09d604fc8af81b52cf2002c004804d06ae1b3419f95d31cfa1e14760404d879e1d0a01cc9d1003a2724ae789ce80571b2c33280090e0a0eb40cd848707d606fc0d390a109d60612012c01d004a1ce401c89d4804b00940154039805626fc00589c912ce0ed418489c4805726f400589c50516272401589bf0cba138c38289d512ce53e41da83b902be423482c89ad015a22541b787d502a500ae4e48739001627144df802b007219740e089ce807316ac32e8b8715f219b4145953100721b3c020402b937e112c27187970a9220940158b87170619fc15c8137167100ae3cb8295139d0086010804d0b36013a012c0090ace066a008c7bb2121002e4e4800b13aa273cb2488950db600244e3802b0abe270a005c009138e273c39c89d1139213ec36b85290016)))) (q (q (ReplayFast.packedGroup 6 0x193438384ef09da270c361841501164a1c4e089bf011a09f2049d4a51382272401f89cf011f10544e1408d838e012a045c50322f90046364801081130f24a90407f80fe466c83940878ba65482042c57517f102061688a4917d2162c5dd4001a7e2000203fc29b23a101f666d899703d901ee0e786971de9019638482ef0a3d0006000806480f3000408840478002011a039c00113b901b6000899a80d7000411b40698002156a031c00106b501760008d3880b7000469740158002005202bc00122dd015600090d080a300041d9404f80022ad2026c00115bd010e0008ad4807f00044e9403d800215a201cc00115c500de0008b3a805700045c440279aca009c0de817a804f363c0db8da2804b27f40668c5e8037006c5244023800215b2010c84501b6139c04a401f869e533c1a3401d87c213bc0a3401382c203ca007c001074100360008744801700045b440099212221441687fb0c9a15c425e932f05c21a943ed400780022bb41d18b5a800b1d04000c009000a003c000856713c50006007800d000a002c00080090e0a05b4009801d076a159c00f8743033a0b8c003832d027a137c7e5860912d60bf200fc00f000a0004004856703450076002800f0012172a009d5dd0009003e00283ad0d96002438286650026121c00e800f086201a47f3400f803a000400283ad0016004c859832d0cca2b5c0068009053e0a8440d801f001e1f8c0899297130a00bca5286b10305003e002829f075a000400e881b003e004c39c8195001e135c0008005075a002c00990b3065a0074a7794472962003c39c853b032a003478f89111ed9007e00e816d0d9600140098739032a42cc0078665001200dc00080e70c1205a44ca401d800a004c332923f15ad006e4eb8020802700143a18517000a004c14f800500260a8414d83ad07261c1425986cb0e8606043328ad70002006c00e9017090201bc90383e50dea0d1a00ec001065a003c0048005075a00dc006800b10b224fc073852305f9006e000800500260a6c1d68743001e00240579234802700141d6800f00123f9c1cc83c12469003e002866515ae0eb4365870507d60c240df811b001e053c00984870e85004e00286cb075a06fc00080090cca2b5c00792df10361c141f5811b0612053c27483930966060400d84770026481c4ab9019068e4ad428e401b800a1b2c1d681bf000200243328ad7001e4b7c40d83f30e0a060418483eb00f603b409a808b01220e4c0068489020e55dc10686fa801f00141e08308801b0074002c00d001e086c1e78004801f1d0c007800d04360f2c002400f8d96003c382800d043600140f3832113120dbc8c991090102104c4c9851c800b003400d80f504424b040b08347001a002c38f800480370024006821b003607f4b22801b001e00349ae821b25e6426c3a188c90e6d006e00784930019003e006935d17be086c007801f0036056c5d7822d00f2009200dc00f25e6006a00fc01f001f003400d800f17be086c0f381e90272003436587050642003410d81e3004a0004a078023004e00240874025801a006c39c80091402002c10d805b001e2f7c1408ad90c5e3c2c73e81a11bb1007e006801b04364d745ef805125e5006e012800d17be150c3a1802b003e006c5c38be7001a086c02d935d0002595c01c807310e6039a01cc00d0436016c007935d0002595c7dc81eb1ef5007e01287430056002c006821b00b6003c9ae80012cae007c25e8f7b17ce00f2015c00b001a086c02d8009024a007c2b8813a804b003410d94a50e85003e0068bdf04361ec4a528743001a040c960935d17be24641179469043600044c492f306b2089481a83cb0f76096a006c02b0e72002400686cb0e0a18b4005803f001a002401c9645019e00ac007802518be010c38e804f0ece1b2c004870507ae0204b2d8a0107ce02aa012c001001a53bc0128043807200fc0078009001600041968d011f9618242b98766804b00fc005803900020034a77800f0012064c0219155027e0092021c00d005600241518192807300fc007800b001200340c9816d0002044c2df81970122010c01c86490cca1c7402684b721ae258c6bc8001001230bc7e58609089615cc2a688250fee58dc02b96c2809b0034021804d0012044c0cb8091013212c2026c03f001a010c01c871d0cca00242df800b0466061c5934043801a031c021804d0d624a5a021c03f0056031c335800f00120034067816d00021a2419680430aaa3f2c304861b01cd013601f83d7001d010e365862b0e46031c02183d6807f013421b800d0012159c01f882e809f003436580090e0a0452026c71f232600aa007c02b00120034067964503261b2c382805b0c5a003c33284d900aa013438f9193007f1c7c004800d0d9600ac382866509b218b41f380cf2022499c95a86fb007e0d4c2e18344809b1994365870507ce002c000853d009a1c8c1418d0100871b2c19d92b501fa00fea31851c801f003400486cb0e0a00ac0c9805b0c5a59140008567009a010c37a800f26ae2792007c00d001e4a5c95a802b0012064c02d87050d9618b42b3804d00861bd4067871d0a3e0d0426c843f0bb64d7a007c02b00160024006819300b61c14365862d0ace013402186f507ce065c04c964518be1c7426c804f0f76003c052868a801f002c0008705007e) (ReplayFast.packedGroup 6 0x2e4736400b80820ca42038003064d002600490b32b020cb2004c08f07864c8c005821b2b0200249bc8023000e005c26990b307ae466c00d82fd0069002ea52958921660052004d0b30052562400489ad004e008401380090052002cac4800700822b140ec828f158d00ae1c6808e8053002400a94a50d0a10ec10d832d00520134020803900aa015c2ba8f2280530054342843b065a529410d8009135a009c0188203005218240154031802a5294020402b807a3c82014c027002a529410d8009135a15d40b88203153a0e9404b878b036606c404e811f02124c8a013c00915950056004800b1596002456480070c9a0024561857111522b12005c0430013002416f832d2652002416f832d01120f0c00482df25660cb491d800d000e002c00b82c526461cdc2fb92ad25e600cc918803b07ae008c01e8553091e06340f782628017002416f949f06590026004800b010e086a005c0090016562410d400b800e002c16f80570c9a0bf400481ff06362aac00a94a5154a12f42b880932155005610d800987864c8c014800b05be002406c801500825484003831b05be0bf45529627016d002639b9323000e002c18d82df2a420bf402b8aab154a1934004869b26120e742434019913a228402989c08017002c0da82df043606d41e1951b00fe00d2005c00b0082001c339805f001a009c00c95a3012a17a41ce81d6804f0f24ac4821f007a0e7400b80610409002e02083c92b125294003805f07d6548426f80370016013c2b891310ca21902010c203008100568cd8020800f2d2400a802716ca00c45b8802b0d86001c5c5933516ad001e2718b710062009c003802b0d862e2caab8045112e2e0444789610c022b42018c04700622d5a023cb71004e2d94a528b37079e148c0a685f7170100c61e7813f00534bcc006402786562d5c01380991715009e5b8852309c2001c013802b0d8615e442b86db011a47040998ff5102603bc807850907fe00a459b964f15a2222c1bd40298a4615e427086db011a1b0c09988130a12042c42b91c11fea03bc0389038800f009c003839d00822bdc014931716c900a6015802917162bdc013804116e21b0c99a915f16ad00a60158b7115ee009c02094a52b122cdc5b285711152196c0448ab0800f001c0b680292d5600c40138b7100564844b4d91d914f500c6b568029800a009c0158b710d8600a451e8b09294a1c4c58295b710f900a6003816d24720014383800702da00541e4969122be4294319800d0d960fac1b783572952212c16692b504e6096c1bf89a512ad001e00280152d4e001a00ac0270081001e0158b710d862d9427180070062138c0158b710d861c4c43e90b127064864a728619005252948af8014800f00ac5b28027147a133443e90b12432001ca8d808480631c4c43e90b124321ba42b98b05294a2c4a014d15f0c0d009e015802915ee009c0188b6502ea486484688872c36273a018c02700522bdc0da802b16e2273c10d921110f20854b0d8b8b10fa40247ae8f350ee6008c185842b15a1009e0148af7004e2d5c0158b710aea16042bf8b6517162cdc3848feb1faa4c8c0b683b510aa2ac44e78023116e0a1c025402996e20dd4014857503bd00a60138b570056273c0148ab11fbe0692014c029075615aa014c02b16e200a45b2857500622cdc45689b316f6485c558403196e200a45b285750056225c44792251716479459182ed15623f7c4e74029804e0a3c5ab402796e206d4908802b16e2148c2bd86c30b4620cc41888090e9e13e4a2d920307c62dec8f48ab0802b00ac5d68bd726122f3a003d6ab0101000e00a86b3036a0ca40118463007a13bc03c80030152533ca7681ed061e13540ea81c91c62001c03e857f0af611dc3098ecf0b4e2592003d4cf007a13bca76814102ba1abc5a1819507361bec76795770691000e0da8023002a1acc01e8455005a13bc35780070006009c165873507a5009e0e38050800f008c334805080030ca403d8001064d000e183802880034ad4a29806300ee000407b82fb234a034c03a928c80030ca41ce806328a600c4000893f00064ad4033800f00b633946698027004606ac1868ba507a613fc023800680cf0cbc01e40638122044c031922d01a5018e0488113031e42cc0024031a8a60e741948d25017a0244089802f031e04ac0b1806700624fc41eb80628063514c1ce83291a4a024408980bd005e04ac0c781911ab245842a883030ab20034114846f252e499cace823904aa4d7a001d453073a4ad4194899d01460244089818f0006360c9f88d8b0b3629240e48d8902c6019c031400386524ad44ce926703564ad4194899d1d4a4fc4751809102260644018818f0146000c03680f91ab214dc2a88073021a0a6c204849114423a7c27e8e9d08f6108c58c83fb259602843a9809f0e9901b64ce81ab1d4a028c75093f11d46166452480910226063c03694b1235242cc0fd40a39b1e06ac753409f865226741ce809f1e2e06ac6c2826d1b0d027e048818f02c63f74a3b4099856a0032042c0a717de021454d4097905222241254095878217c2049d0890e9e591c374408b81162712047d51900090236361813109ed022e00289cf1392022c8a6803f011e2702045c00d007e26f40498991135a1b2c11589c709f600643838d1b0bd2147c4d68673007e)) (q (ReplayFast.packedGroup 4 0x4c94b4005803200040018041293e54f4065819305ca01942a980910436038495a80168007000c006400180320002001c01904360084001800f0009006604c800480170104000800311a6044cb2c92b50a3e154c0704009807a27ea003c0070d960014004808b08be001400686df0012272401f864d138e270c978888510fa221c3fd882d21621d4400c94a50326002a00ac01f2b0e0d12007c2e5001200042ab84ef2cb225342a9836f008201440078349256a0382007c7070682144c39a80148007064c000c001007a002c5df800304364ad40208407065206e2005c001011e00f44e4804101be059c4e340038002010410d803d1ad50006000845907860012000c001001e158427784e70282057438492b5043600b404583470692002c028806b00ba0aec04d802e80030004197821b0056006a000c00f043601040e5856109ce1574384808b00060002007c0230436116c31c8631005a1c24020801b03960ca45fe85890606003c91c84610c8a18c402882d729820d0400e811c801f01ec197921f001d008e01392b508aa008c195814101164cc403785cf0049008e230845b08aa48e406d821b0082008c0dc4027823201a2012c023080d00860048004803702a402440178326234c3578553004900567369155002a076c02c8322802b) (q (ReplayFast.packedGroup 2 0x464c0064001800a000402883410676252c01583568003003400c821b0002020c38488d30011000695a80010032086c00288d3001e0cfc2f8851f090a0cac00a824d0015003e08988d3032652dca81833f10361edcad183590b820042002c0190002234c28f80210032086c00280010006064c00b832b0aa6) (ReplayFast.packedGroup 0 0x380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33002 : (runProg 6 (evenMask 217) (s33002,get4 s33002 0) p33002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h90 h91 h96 h106 h111 h112 h120 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s33002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z759,(R Z4870 u78 78),Z759,Z759⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨Z2691,(R Z6929 u111 111),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),(R Z5029 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R Z6218 u46 46),Z1968,Z1968⟩,⟨(R u117 Z2844 117),(R Z7168 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4434 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1169,Z5534,Z1169,Z1169⟩,⟨Z2198,(R Z6482 u111 111),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7379 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z637,Z4676,Z637,Z637⟩,⟨Z1469,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1469,Z1469⟩,⟨Z2411,Z6748,Z2411,Z2411⟩,⟨Z3430,(R (R Z7682 u46 46) u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4891 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1825 4),(R Z6018 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z7025,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z243,(R (R (R Z3999 u32 32) u78 78) u96 96),Z243,Z243⟩,⟨(R u117 Z1069 117),Z5107,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,(R Z6278 u46 46),Z2009,Z2009⟩,⟨(R u57 Z2921 57),Z7196,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4460 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1203 u32 32),(R (R Z5593 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z6556 u46 46),Z2242,Z2242⟩,⟨Z3204,(R Z7430 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z657,(R Z4746 u78 78),Z657,Z657⟩,⟨Z1509,Z5695,Z1509,Z1509⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6775 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,(R Z7788 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z913,(R (R Z4980 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z7065 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,⟨Z1113,(R (R Z5235 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2044,(R Z6336 u46 46),Z2044,Z2044⟩,⟨(R u57 Z2951 57),(R Z7284 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z541,(R Z4528 u112 112),Z541,Z541⟩,⟨(R u90 Z1331 90),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2292 u106 106),Z6630,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z7461,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨Z711,(R (R (R Z4827 u32 32) u78 78) u96 96),Z711,Z711⟩,⟨(R u91 Z1591 91),Z5744,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2599,Z6829,Z2599,Z2599⟩,⟨Z3583,(R (R Z7843 u46 46) u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),(R Z5005 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z6150,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),Z7113,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4206,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1132,(R (R Z5294 u112 112) u120 120),Z1132,Z1132⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3072,(R Z7328 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),(R Z4606 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z5626 u32 32) u96 96),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R Z2347 u111 111),(R Z6702 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3373,(R Z7518 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z733,(R Z4846 u78 78),Z733,Z733⟩,⟨(R u65 Z1703 65),Z5810,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6886,Z2658,Z2658⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z771,(R (R Z4876 u78 78) u112 112),Z771,Z771⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨Z2706,Z6937,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z202 65),Z3879,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),Z5035,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z6234,Z1973,Z1973⟩,⟨(R u117 Z2848 117),Z7179,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z387,(R (R (R Z4441 u32 32) u96 96) u112 112),Z387,Z387⟩,⟨Z1176,(R Z5562 u120 120),Z1176,Z1176⟩,⟨Z2212,Z6506,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7388 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z641,Z4708,Z641,Z641⟩,⟨Z1473,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1473,Z1473⟩,⟨Z2415,Z6755,Z2415,Z2415⟩,⟨Z3456,(R Z7719 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z859 u89 89),(R (R Z4900 u78 78) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u4 Z1833 4),Z6038,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z7042,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z4054,Z251,Z251⟩,⟨Z1087,(R (R Z5118 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2022,Z6286,Z2022,Z2022⟩,⟨(R u57 Z2928 57),Z7200,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z493,(R (R Z4467 u32 32) u96 96),Z493,Z493⟩,⟨Z1209,(R (R Z5597 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2248,Z6578,Z2248,Z2248⟩,⟨Z3231,Z7439,Z3231,Z3231⟩⟩,⟨⟨Z664,(R (R (R Z4755 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨(R (R Z1526 u26 26) u32 32),Z5719,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6783,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R Z7804 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z941 u27 27),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1874 53),Z6094,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z7072,Z2753,Z2753⟩⟩,⟨⟨Z304,Z4110,Z304,Z304⟩,⟨Z1118,(R (R Z5239 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2053,Z6350,Z2053,Z2053⟩,⟨(R u121 Z2974 121),Z7296,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4554 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u90 (R Z1338 u89 89) 90),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R Z2316 u46 46),Z6646,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,(R Z7470 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z715,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z715,Z715⟩,⟨Z1595,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1595,Z1595⟩,⟨Z2608,(R Z6844 u46 46),Z2608,Z2608⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3839,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z984 4),Z5011,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,Z6162,Z1947,Z1947⟩,⟨(R u117 Z2789 117),(R Z7133 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4234,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1138,(R (R Z5510 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3076,Z7343,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z590 68),Z4620,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5630 u32 32) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6728 u111 111),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3384,(R Z7593 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z739,(R (R Z4852 u78 78) u112 112),Z739,Z739⟩,⟨Z1729,(R (R Z5819 u112 112) u120 120),Z1729,Z1729⟩,⟨Z2666,Z6902,Z2666,Z2666⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z781 u32 32),(R (R Z4883 u78 78) u112 112),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1805,Z5990,Z1805,Z1805⟩,⟨Z2716,(R Z6943 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R Z5041 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z6246,Z1977,Z1977⟩,⟨(R Z2880 u64 64),(R Z7185 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4446 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1180,Z5572,Z1180,Z1180⟩,⟨Z2219,(R Z6520 u46 46),Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R Z7395 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1487,Z5657,Z1487,Z1487⟩,⟨Z2419,Z6764,Z2419,Z2419⟩,⟨Z3471,(R Z7755 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,Z4926,Z887,Z887⟩,⟨(R u4 Z1838 4),Z6050,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7053,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z4078,Z264,Z264⟩,⟨Z1099,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1099,Z1099⟩,⟨(R Z2027 u111 111),Z6306,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2939 121),Z7249,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4478,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2264,(R Z6590 u111 111),Z2264,Z2264⟩,⟨(R Z3235 u64 64),Z7448,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4773 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u90 Z1544 90),Z5724,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6789 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,(R Z7820 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z952 91),(R (R Z4988 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1900 117),Z6118,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z7078 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z327,Z4120,Z327,Z327⟩,⟨Z1122,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1122,Z1122⟩,⟨Z2060,Z6370,Z2060,Z2060⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7300,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4586 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1375 91),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2321,(R Z6662 u111 111),Z2321,Z2321⟩,⟨Z3337,(R Z7475 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z719,(R (R (R Z4835 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨Z1599,Z5793,Z1599,Z1599⟩,⟨Z2613,(R Z6865 u46 46),Z2613,Z2613⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),(R Z5018 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R Z7148 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4382 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1155,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1155,Z1155⟩,⟨(R Z2131 u106 106),Z6450,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z3091 128),Z7357,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z603,(R Z4651 u112 112),Z603,Z603⟩,⟨(R u90 Z1435 90),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2403,Z6736,Z2403,Z2403⟩,⟨Z3413,(R Z7649 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z748,(R Z4856 u78 78),Z748,Z748⟩,⟨Z1744,(R Z5838 u112 112),Z1744,Z1744⟩,⟨Z2671,(R Z6913 u46 46),Z2671,Z2671⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z4887 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1815,Z6006,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z7005 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3958 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),Z5050,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,Z6262,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z7192,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1185,(R (R Z5589 u32 32) u96 96),Z1185,Z1185⟩,⟨(R (R Z2238 u111 111) u123 123),Z6542,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u128 Z3196 128),Z7424,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z651,(R Z4742 u78 78),Z651,Z651⟩,⟨(R Z1498 u89 89),(R Z5676 u120 120),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2459,Z6770,Z2459,Z2459⟩,⟨Z3489,(R (R Z7763 u46 46) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z899 90),Z4971,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1854 68),Z6066,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7061,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,Z4088,Z277,Z277⟩,⟨Z1105,(R Z5158 u112 112),Z1105,Z1105⟩,⟨Z2032,Z6322,Z2032,Z2032⟩,⟨Z2946,(R Z7262 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z531 91),Z4518,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u90 Z1325 90),(R (R Z5605 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2278,Z6610,Z2278,Z2278⟩,⟨(R u128 Z3291 128),Z7456,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z707,(R Z4779 u78 78),Z707,Z707⟩,⟨Z1568,(R Z5732 u112 112),Z1568,Z1568⟩,⟨Z2580,Z6819,Z2580,Z2580⟩,⟨Z3548,(R Z7834 u111 111),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z961 91),(R Z4995 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1909 117),Z6134,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z7091 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z332,(R (R Z4201 u32 32) u96 96),Z332,Z332⟩,⟨Z1126,Z5263,Z1126,Z1126⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6386 u46 46),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7304 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4596 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z5622 u32 32) u96 96),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R Z2342 u111 111),Z6682,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3353,(R Z7480 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z723,(R (R Z4842 u78 78) u112 112),Z723,Z723⟩,⟨(R u65 Z1689 65),(R Z5801 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z6875 u111 111),Z2639,Z2639⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),Z5023,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R Z7160 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1161,(R (R Z5518 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2161 u46 46),Z6470,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3098,(R Z7366 u46 46),Z3098,Z3098⟩⟩,⟨⟨Z620,(R (R Z4659 u112 112) u120 120),Z620,Z620⟩,⟨Z1450,(R (R Z5638 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2407,Z6742,Z2407,Z2407⟩,⟨Z3424,(R Z7674 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4864 u78 78) u106 106) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1762 u106 106),(R (R Z5849 u112 112) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,Z6922,Z2679,Z2679⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,(R Z4871 u78 78),Z762,Z762⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨Z2692,Z6930,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z186 1),Z3876,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),Z5030,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R Z6220 u46 46),Z1970,Z1970⟩,⟨(R u117 Z2845 117),Z7173,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4435 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1172,Z5536,Z1172,Z1172⟩,⟨Z2200,Z6486,Z2200,Z2200⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7383,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z638,Z4690,Z638,Z638⟩,⟨Z1470,(R (R Z5644 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2412,Z6749,Z2412,Z2412⟩,⟨Z3441,(R Z7683 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4894 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z6022,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R Z7028 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z248,(R (R (R Z4000 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1070,(R (R Z5115 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2010,(R Z6280 u46 46),Z2010,Z2010⟩,⟨(R u57 Z2922 57),Z7197,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4462 u32 32) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1205,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1205,Z1205⟩,⟨Z2243,(R Z6558 u111 111),Z2243,Z2243⟩,⟨Z3209,(R Z7431 u111 111),Z3209,Z3209⟩⟩,⟨⟨Z658,(R Z4748 u78 78),Z658,Z658⟩,⟨Z1510,(R Z5708 u106 106),Z1510,Z1510⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6776 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,(R (R Z7791 u46 46) u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R (R (R Z4981 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨(R u68 Z1863 68),(R Z6086 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z7066,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z301,Z4104,Z301,Z301⟩,⟨Z1114,(R (R Z5236 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2047,(R Z6338 u111 111),Z2047,Z2047⟩,⟨(R u57 Z2952 57),(R (R Z7287 u46 46) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,Z4536,Z546,Z546⟩,⟨(R u90 (R Z1335 u89 89) 90),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨(R Z2293 u112 112),Z6634,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R Z7464 u46 46),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨Z712,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z712,Z712⟩,⟨(R u91 Z1592 91),Z5746,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2602,(R Z6835 u46 46),Z2602,Z2602⟩,⟨Z3585,(R (R Z7849 u46 46) u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z978 4),Z5007,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R Z6154 u46 46),Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z7114 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4210,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,(R Z5296 u112 112),Z1134,Z1134⟩,⟨(R u57 Z2089 57),Z6410,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3073 u64 64),Z7333,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4610,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R Z5627 u32 32) u96 96),(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨Z2382,Z6716,Z2382,Z2382⟩,⟨Z3375,(R Z7527 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z734,(R (R Z4849 u78 78) u106 106),Z734,Z734⟩,⟨Z1712,(R Z5813 u120 120),Z1712,Z1712⟩,⟨(R Z2660 u123 123),(R Z6897 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,(R Z4877 u78 78),Z773,Z773⟩,⟨Z1796,Z5978,Z1796,Z1796⟩,⟨(R Z2713 u120 120),Z6940,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3880,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),(R Z5036 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z6236,Z1974,Z1974⟩,⟨(R Z2857 u120 120),Z7180,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R Z5566 u112 112),Z1177,Z1177⟩,⟨Z2213,Z6510,Z2213,Z2213⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7389 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z644,(R Z4718 u120 120),Z644,Z644⟩,⟨Z1475,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1475,Z1475⟩,⟨Z2416,Z6759,Z2416,Z2416⟩,⟨Z3458,(R Z7728 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z4902 u78 78),Z864,Z864⟩,⟨(R u4 Z1834 4),Z6040,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7048,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z253,(R (R Z4069 u32 32) u96 96),Z253,Z253⟩,⟨Z1088,(R (R Z5119 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2024 u111 111),Z6294,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2929 57),(R Z7234 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4468 u32 32) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1229 u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2249,(R Z6586 u46 46),Z2249,Z2249⟩,⟨(R Z3232 u64 64),(R Z7440 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z666,(R (R Z4764 u78 78) u120 120),Z666,Z666⟩,⟨(R u90 Z1531 90),Z5720,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6784,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,Z7806,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z942 u27 27),(R (R Z4985 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1879 53),Z6106,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z7073,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z306,Z4114,Z306,Z306⟩,⟨Z1119,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1119,Z1119⟩,⟨Z2055,Z6354,Z2055,Z2055⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7297,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4558 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u90 (R Z1339 u89 89) 90),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R Z2318 u46 46),Z6654,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3323,(R Z7471 u111 111),Z3323,Z3323⟩⟩,⟨⟨Z716,(R (R (R Z4832 u32 32) u78 78) u96 96),Z716,Z716⟩,⟨(R u91 Z1596 91),(R Z5780 u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2609,(R Z6845 u111 111),Z2609,Z2609⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z986 4),(R Z5012 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),Z6170,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,(R Z7134 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4369 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z6434 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3078 u64 64),(R Z7349 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4622 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z5631 u32 32) u96 96),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6732,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3385,(R Z7620 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z742,(R Z4853 u78 78),Z742,Z742⟩,⟨Z1734,(R Z5822 u112 112),Z1734,Z1734⟩,⟨Z2667,Z6908,Z2667,Z2667⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u32 32),(R (R Z4884 u78 78) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1808,Z5994,Z1808,Z1808⟩,⟨(R Z2717 u120 120),Z6973,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),Z5042,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,Z6250,Z1982,Z1982⟩,⟨(R Z2881 u64 64),Z7186,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4450 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1181,(R Z5583 u120 120),Z1181,Z1181⟩,⟨Z2224,(R Z6522 u111 111),Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7407 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4739 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1495 u89 89),(R Z5673 u112 112),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2420,Z6767,Z2420,Z2420⟩,⟨Z3472,(R Z7756 u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3760,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z888 u26 26),Z4936,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7056,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z4080,Z270,Z270⟩,⟨Z1100,(R (R Z5124 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z2028 u111 111),Z6310,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7253 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4482,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5602 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2266,Z6594,Z2266,Z2266⟩,⟨Z3237,(R Z7449 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z676 u46 46),(R Z4775 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5725 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6790 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,Z7821,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z954 91),(R (R Z4989 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1903 117),Z6122,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z7079 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z328,(R (R Z4138 u32 32) u96 96),Z328,Z328⟩,⟨Z1123,(R (R Z5244 u32 32) u96 96),Z1123,Z1123⟩,⟨(R (R Z2077 u112 112) u120 120),Z6374,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3000 57),Z7301,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4590,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1384 91),(R (R Z5619 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2328,Z6666,Z2328,Z2328⟩,⟨Z3341,(R Z7476 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z720,(R (R (R Z4836 u32 32) u78 78) u96 96),Z720,Z720⟩,⟨(R Z1603 u96 96),Z5795,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2623,(R Z6870 u46 46),Z2623,Z2623⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R Z5019 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z6186,Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z7152,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4422 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1157,(R (R Z5515 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2151,Z6454,Z2151,Z2151⟩,⟨(R u128 Z3095 128),(R Z7358 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z609,(R Z4655 u112 112),Z609,Z609⟩,⟨(R u90 Z1436 90),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2404,Z6738,Z2404,Z2404⟩,⟨Z3417,(R Z7657 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z752,(R Z4858 u78 78),Z752,Z752⟩,⟨Z1750,(R (R Z5839 u112 112) u120 120),Z1750,Z1750⟩,⟨Z2672,(R Z6914 u111 111),Z2672,Z2672⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4888 u78 78) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1817,Z6010,Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z7006 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,(R Z3994 u78 78),Z225,Z225⟩,⟨(R u117 Z1064 117),(R Z5053 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,Z6266,Z1998,Z1998⟩,⟨(R u57 Z2917 57),Z7193,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,(R (R Z5590 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2239 u123 123),Z6546,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 Z3197 128),Z7425,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z653,(R Z4743 u78 78),Z653,Z653⟩,⟨(R Z1499 u89 89),Z5679,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2461,Z6772,Z2461,Z2461⟩,⟨Z3491,Z7782,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u90 Z901 90),Z4973,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z7062,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4092,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1107,(R Z5179 u120 120),Z1107,Z1107⟩,⟨Z2033,Z6326,Z2033,Z2033⟩,⟨(R u57 Z2947 57),(R Z7275 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z532,Z4520,Z532,Z532⟩,⟨(R u90 Z1326 90),(R (R Z5606 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6614 u46 46),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 (R (R Z3311 u112 112) u120 120) 128),(R Z7457 u46 46),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨Z708,(R (R Z4780 u78 78) u120 120),Z708,Z708⟩,⟨Z1569,(R (R Z5734 u112 112) u120 120),Z1569,Z1569⟩,⟨Z2581,Z6823,Z2581,Z2581⟩,⟨Z3550,(R (R Z7837 u46 46) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3826,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z966,(R Z4998 u120 120),Z966,Z966⟩,⟨(R u117 Z1911 117),Z6138,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),(R Z7103 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z333,(R (R Z4202 u32 32) u96 96),Z333,Z333⟩,⟨Z1127,Z5267,Z1127,Z1127⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6390 u111 111),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),Z7305,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4598,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5623 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2344 u111 111),(R (R Z6690 u46 46) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3355,Z7481,Z3355,Z3355⟩⟩,⟨⟨Z724,(R Z4843 u78 78),Z724,Z724⟩,⟨(R u65 Z1692 65),Z5802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R (R Z6878 u46 46) u111 111),Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R Z5025 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,Z6206,Z1964,Z1964⟩,⟨(R u53 Z2821 53),(R Z7163 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,(R (R Z5519 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2189,Z6474,Z2189,Z2189⟩,⟨(R Z3102 u123 123),(R Z7367 u111 111),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z621,(R Z4670 u112 112),Z621,Z621⟩,⟨Z1453,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1453,Z1453⟩,⟨Z2408,Z6743,Z2408,Z2408⟩,⟨Z3425,(R Z7675 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4865 u78 78) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1763 u106 106),Z5854,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z6923,Z2683,Z2683⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z765,(R Z4873 u78 78),Z765,Z765⟩,⟨Z1787,Z5966,Z1787,Z1787⟩,⟨Z2694,Z6934,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z192 1),Z3877,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1016 68),(R Z5032 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R Z6222 u111 111),Z1971,Z1971⟩,⟨(R u117 Z2846 117),Z7176,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4436 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1173,(R Z5538 u120 120),Z1173,Z1173⟩,⟨Z2207,Z6494,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7384 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z639,(R Z4693 u120 120),Z639,Z639⟩,⟨Z1471,(R (R Z5646 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2413,Z6752,Z2413,Z2413⟩,⟨Z3445,(R Z7685 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z4895 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),Z6030,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R (R Z7031 u46 46) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z249,(R Z4003 u78 78),Z249,Z249⟩,⟨Z1076,(R (R Z5116 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2013,(R Z6282 u111 111),Z2013,Z2013⟩,⟨(R u57 Z2926 57),(R Z7198 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4465 u32 32) u96 96),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1207 u32 32),(R (R Z5595 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2245,Z6562,Z2245,Z2245⟩,⟨Z3211,Z7432,Z3211,Z3211⟩⟩,⟨⟨Z660,(R Z4749 u78 78),Z660,Z660⟩,⟨Z1520,Z5717,Z1520,Z1520⟩,⟨(R (R Z2478 u46 46) u64 64),Z6781,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7797,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z938 u27 27),(R (R Z4982 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),(R Z6090 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z7070,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,(R Z4106 u120 120),Z302,Z302⟩,⟨Z1116,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1116,Z1116⟩,⟨Z2050,(R Z6340 u111 111),Z2050,Z2050⟩,⟨(R u57 Z2954 57),(R Z7290 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4550,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u90 (R Z1336 u89 89) 90),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6638 u46 46),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z7466,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨Z713,(R (R (R Z4829 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1593,(R (R Z5754 u106 106) u112 112),Z1593,Z1593⟩,⟨Z2605,Z6842,Z2605,Z2605⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3831,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),(R Z5008 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R Z6156 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z7124 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4214 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,Z5306,Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),(R Z7339 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4614,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R (R Z5628 u32 32) u96 96) u120 120),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6719,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3376,(R Z7553 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z736,(R Z4850 u78 78),Z736,Z736⟩,⟨Z1720,Z5815,Z1720,Z1720⟩,⟨(R Z2661 u123 123),(R Z6898 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z4879 u78 78) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1799,Z5982,Z1799,Z1799⟩,⟨(R Z2714 u120 120),Z6941,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3881,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R (R Z5038 u112 112) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,Z6238,Z1975,Z1975⟩,⟨Z2869,Z7182,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1178,(R Z5567 u112 112),Z1178,Z1178⟩,⟨Z2215,Z6514,Z2215,Z2215⟩,⟨Z3158,(R (R Z7392 u46 46) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z645,Z4726,Z645,Z645⟩,⟨Z1476,(R (R Z5651 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2417,(R Z6760 u46 46),Z2417,Z2417⟩,⟨Z3469,(R Z7750 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R (R Z4908 u32 32) u96 96),Z877,Z877⟩,⟨(R u4 Z1836 4),Z6042,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R Z7049 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z254,(R (R Z4070 u32 32) u96 96),Z254,Z254⟩,⟨Z1090,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1090,Z1090⟩,⟨(R Z2025 u111 111),Z6298,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),(R Z7235 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z515,Z4470,Z515,Z515⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5599 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2254,(R Z6588 u46 46),Z2254,Z2254⟩,⟨(R Z3233 u64 64),Z7442,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z669,(R (R (R Z4771 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨(R u90 Z1533 90),(R Z5721 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6787,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R (R Z7812 u46 46) u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z945 91),(R (R Z4986 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1885 53),Z6110,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z7076,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z322,Z4116,Z322,Z322⟩,⟨Z1120,(R (R Z5241 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2056,Z6358,Z2056,Z2056⟩,⟨(R u121 Z2977 121),Z7298,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4566 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1372 91),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2319 u46 46),(R Z6657 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3327,Z7472,Z3327,Z3327⟩⟩,⟨⟨Z717,(R (R (R Z4833 u32 32) u78 78) u96 96),Z717,Z717⟩,⟨(R u91 Z1597 91),(R Z5789 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2610,(R Z6852 u46 46),Z2610,Z2610⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R (R Z5014 u106 106) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z6174,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),(R Z7141 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4370 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,(R (R Z5512 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z6438 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z3089 128),Z7354,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z599,(R Z4624 u112 112),Z599,Z599⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6733,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3386,Z7647,Z3386,Z3386⟩⟩,⟨⟨Z743,(R Z4854 u78 78),Z743,Z743⟩,⟨Z1735,Z5823,Z1735,Z1735⟩,⟨Z2668,Z6910,Z2668,Z2668⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z784 u32 32),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1813,Z5998,Z1813,Z1813⟩,⟨(R Z2718 u120 120),Z6976,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3885,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z5044,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z6254,Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z7190,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4452 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R (R Z5587 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2230,Z6526,Z2230,Z2230⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7419 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4740 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1496 u89 89),Z5674,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2421,Z6768,Z2421,Z2421⟩,⟨Z3475,(R Z7759 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3761,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u90 Z892 90),(R (R Z4966 u32 32) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u68 Z1851 68),Z6058,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7058,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4082 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1101,(R (R Z5125 u32 32) u96 96),Z1101,Z1101⟩,⟨(R Z2029 u111 111),Z6314,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7254 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4510,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u57 Z1253 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2267,Z6602,Z2267,Z2267⟩,⟨(R u128 Z3246 128),(R Z7450 u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z705,(R Z4776 u78 78),Z705,Z705⟩,⟨Z1553,(R Z5728 u120 120),Z1553,Z1553⟩,⟨Z2560,Z6791,Z2560,Z2560⟩,⟨Z3546,(R Z7824 u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z956,(R (R Z4990 u32 32) u96 96),Z956,Z956⟩,⟨(R u117 Z1905 117),Z6126,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z7080,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z329,Z4166,Z329,Z329⟩,⟨Z1124,(R (R Z5245 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2078 u112 112),Z6378,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3001 57),Z7302,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4593 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z5620 u32 32) u96 96),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2330,(R Z6674 u46 46),Z2330,Z2330⟩,⟨Z3351,Z7477,Z3351,Z3351⟩⟩,⟨⟨Z721,(R (R (R Z4837 u32 32) u78 78) u96 96),Z721,Z721⟩,⟨Z1659,(R Z5796 u112 112),Z1659,Z1659⟩,⟨Z2634,(R Z6871 u111 111),Z2634,Z2634⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3862,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),Z5021,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,Z6190,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7154 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4425 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1158,(R (R Z5516 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2157 u46 46),Z6462,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 Z3096 128),(R Z7359 u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z615,(R Z4656 u112 112),Z615,Z615⟩,⟨Z1447,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨Z2405,Z6739,Z2405,Z2405⟩,⟨Z3418,(R Z7663 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4859 u78 78) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1760 u106 106),(R (R Z5843 u112 112) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,Z6917,Z2677,Z2677⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4889 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1818,(R Z6014 u46 46),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z7019 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,(R (R (R Z3997 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨(R u117 Z1065 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2001,Z6270,Z2001,Z2001⟩,⟨(R u57 Z2918 57),Z7194,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1192,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1192,Z1192⟩,⟨(R (R Z2240 u111 111) u123 123),Z6550,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u128 Z3199 128),Z7428,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z654,(R (R Z4744 u78 78) u112 112),Z654,Z654⟩,⟨Z1500,(R Z5687 u112 112),Z1500,Z1500⟩,⟨Z2463,Z6773,Z2463,Z2463⟩,⟨Z3493,(R Z7784 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 Z905 90),(R Z4975 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z7063,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4094 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1108,(R Z5183 u120 120),Z1108,Z1108⟩,⟨Z2038,Z6330,Z2038,Z2038⟩,⟨(R u57 Z2948 57),(R Z7279 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4524,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u90 Z1328 90),(R (R Z5607 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6618 u111 111),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),(R Z7458 u111 111),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨Z709,(R (R (R Z4813 u32 32) u78 78) u96 96),Z709,Z709⟩,⟨Z1573,(R Z5737 u112 112),Z1573,Z1573⟩,⟨Z2582,(R Z6825 u46 46),Z2582,Z2582⟩,⟨Z3581,(R Z7838 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z970,Z5003,Z970,Z970⟩,⟨(R u117 Z1913 117),Z6142,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z7108,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R (R Z4203 u32 32) u96 96),Z334,Z334⟩,⟨Z1128,Z5284,Z1128,Z1128⟩,⟨(R (R Z2082 u112 112) u120 120),Z6394,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7314,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4602,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5624 u32 32) u96 96),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2345 u111 111),(R (R Z6692 u46 46) u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3357,(R (R Z7483 u46 46) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z725,(R Z4844 u78 78),Z725,Z725⟩,⟨(R u65 Z1694 65),Z5804,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z6879 u46 46),Z2646,Z2646⟩,Z3620⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u68 Z1010 68),Z5026,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,Z6210,Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R Z7164 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,(R (R Z5520 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2194,(R Z6478 u46 46),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7370,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z622,(R Z4672 u112 112),Z622,Z622⟩,⟨Z1458,(R (R Z5640 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2409,(R Z6744 u46 46),Z2409,Z2409⟩,⟨Z3427,(R Z7678 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z757 u111 111),(R Z4868 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1764 u106 106),Z5947,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2684,Z6924,Z2684,Z2684⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z767,(R Z4875 u78 78),Z767,Z767⟩,⟨Z1788,Z5970,Z1788,Z1788⟩,⟨Z2701,Z6936,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z193 1),Z3878,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,⟨(R u117 Z2847 117),Z7178,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z384,(R (R Z4438 u32 32) u96 96),Z384,Z384⟩,⟨Z1175,Z5556,Z1175,Z1175⟩,⟨Z2210,Z6502,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7385 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z640,Z4706,Z640,Z640⟩,⟨Z1472,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1472,Z1472⟩,⟨Z2414,Z6753,Z2414,Z2414⟩,⟨Z3446,(R Z7693 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4898 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z6034,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z7038,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z250,(R Z4039 u78 78),Z250,Z250⟩,⟨Z1079,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1079,Z1079⟩,⟨Z2016,(R Z6284 u111 111),Z2016,Z2016⟩,⟨(R u57 Z2927 57),(R Z7199 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4466 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1208 u32 32),(R (R Z5596 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2247,Z6570,Z2247,Z2247⟩,⟨Z3230,Z7434,Z3230,Z3230⟩⟩,⟨⟨Z663,(R Z4750 u78 78),Z663,Z663⟩,⟨(R (R Z1522 u26 26) u32 32),(R Z5718 u112 112),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3505,Z7801,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R (R Z4983 u32 32) u96 96),Z940,Z940⟩,⟨Z1871,(R Z6092 u111 111),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z7071,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z303,(R Z4108 u120 120),Z303,Z303⟩,⟨Z1117,(R (R Z5238 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2052,Z6342,Z2052,Z2052⟩,⟨(R u121 Z2973 121),Z7295,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4552,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u90 (R Z1337 u89 89) 90),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨Z2295,(R Z6642 u111 111),Z2295,Z2295⟩,⟨Z3317,Z7468,Z3317,Z3317⟩⟩,⟨⟨Z714,(R (R (R Z4830 u32 32) u78 78) u96 96),Z714,Z714⟩,⟨Z1594,(R (R Z5757 u106 106) u120 120),Z1594,Z1594⟩,⟨Z2607,Z6843,Z2607,Z2607⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z982 4),Z5010,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),(R Z6158 u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),Z7131,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4218,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,(R (R Z5509 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u121 Z2121 121),Z6422,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3075 u64 64),(R Z7340 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4618,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5629 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6727 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3382,(R Z7562 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z737,(R Z4851 u78 78),Z737,Z737⟩,⟨Z1726,(R Z5817 u112 112),Z1726,Z1726⟩,⟨(R Z2665 u123 123),Z6901,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,(R Z4882 u78 78),Z780,Z780⟩,⟨Z1803,Z5986,Z1803,Z1803⟩,⟨(R Z2715 u120 120),(R Z6942 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3882,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),(R Z5040 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1976,Z6242,Z1976,Z1976⟩,⟨Z2878,(R Z7184 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1179,(R (R Z5568 u112 112) u120 120),Z1179,Z1179⟩,⟨Z2217,(R Z6518 u46 46),Z2217,Z2217⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7393 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4737 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1481,Z5654,Z1481,Z1481⟩,⟨Z2418,(R Z6761 u111 111),Z2418,Z2418⟩,⟨Z3470,Z7754,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u26 26),(R (R Z4924 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1837 4),Z6046,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R Z7050 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z257,(R (R Z4071 u32 32) u96 96),Z257,Z257⟩,⟨Z1098,(R (R Z5121 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2026,Z6302,Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z7243,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4474 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5600 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2256,(R Z6589 u111 111),Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z7447,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4772 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1535,Z5723,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6788,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3533,Z7818,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z948 91),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1891 53),Z6114,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z7077,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z323,Z4118,Z323,Z323⟩,⟨Z1121,(R (R Z5242 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2057,Z6362,Z2057,Z2057⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7299,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4578 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1373 91),(R (R Z5617 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2320 u46 46),(R Z6658 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3331,Z7474,Z3331,Z3331⟩⟩,⟨⟨Z718,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z718,Z718⟩,⟨(R u91 Z1598 91),(R Z5792 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2611,(R Z6859 u46 46),Z2611,Z2611⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),(R (R Z5017 u106 106) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R u53 Z2808 53),Z7146,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4371 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1153,(R (R Z5513 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3090 128),Z7356,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z602,Z4646,Z602,Z602⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2402,Z6734,Z2402,Z2402⟩,⟨Z3412,(R Z7648 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z745,(R (R Z4855 u78 78) u120 120),Z745,Z745⟩,⟨Z1736,(R Z5834 u120 120),Z1736,Z1736⟩,⟨Z2670,Z6912,Z2670,Z2670⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4886 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1814,Z6002,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6979 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3886,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z5045,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,Z6258,Z1986,Z1986⟩,⟨(R u57 Z2914 57),Z7191,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1183,Z1183⟩,⟨(R (R Z2236 u111 111) u123 123),Z6538,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R Z3183 u46 46),Z7423,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4741 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1497,Z5675,Z1497,Z1497⟩,⟨Z2423,Z6769,Z2423,Z2423⟩,⟨Z3488,(R Z7760 u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u90 Z895 90),Z4968,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1853 68),Z6062,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z7059,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4086,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1104,(R (R Z5126 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z7261 u46 46),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4514 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u57 Z1254 57),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2276,Z6606,Z2276,Z2276⟩,⟨(R (R Z3263 u111 111) u123 123),Z7455,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z706,(R (R Z4777 u78 78) u112 112),Z706,Z706⟩,⟨Z1567,Z5731,Z1567,Z1567⟩,⟨Z2576,(R Z6802 u46 46),Z2576,Z2576⟩,⟨Z3547,(R Z7833 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3809,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z958 91),Z4991,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1907 117),Z6130,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z7087,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,(R Z4175 u120 120),Z330,Z330⟩,⟨Z1125,(R (R Z5246 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2079 u120 120),Z6382,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3002 57),(R Z7303 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4594 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2339,(R Z6678 u111 111),Z2339,Z2339⟩,⟨Z3352,(R Z7479 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z722,(R Z4838 u78 78),Z722,Z722⟩,⟨(R u1 Z1663 1),(R (R Z5798 u112 112) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6874 u46 46),Z2635,Z2635⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3863,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),(R Z5022 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z6194,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z7159 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4428 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1160,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1160,Z1160⟩,⟨(R Z2159 u46 46),Z6466,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 Z3097 128),Z7360,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z619,(R (R Z4657 u112 112) u120 120),Z619,Z619⟩,⟨Z1449,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1449,Z1449⟩,⟨Z2406,Z6740,Z2406,Z2406⟩,⟨Z3422,Z7673,Z3422,Z3422⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1761,(R Z5844 u112 112),Z1761,Z1761⟩,⟨Z2678,Z6920,Z2678,Z2678⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4890 u78 78) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1822 4),(R Z6016 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z7024 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z242,(R (R (R Z3998 u32 32) u78 78) u96 96),Z242,Z242⟩,⟨(R u117 Z1067 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,Z6274,Z2007,Z2007⟩,⟨(R u57 Z2920 57),Z7195,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,(R (R Z4458 u32 32) u96 96),Z440,Z440⟩,⟨Z1195,(R (R Z5592 u32 32) u96 96),Z1195,Z1195⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6554 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u128 Z3200 128),Z7429,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z655,(R Z4745 u78 78),Z655,Z655⟩,⟨Z1508,(R (R Z5689 u112 112) u120 120),Z1508,Z1508⟩,⟨Z2472,Z6774,Z2472,Z2472⟩,⟨Z3495,(R Z7787 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z908 90),(R (R Z4979 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R Z7064 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,(R Z4096 u112 112),Z281,Z281⟩,⟨Z1110,(R (R Z5222 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2039,(R Z6334 u46 46),Z2039,Z2039⟩,⟨(R u57 Z2949 57),(R Z7280 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4526 u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u90 Z1330 90),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6622,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7459,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨Z710,(R (R (R Z4826 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨(R u91 Z1590 91),Z5740,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z6826 u111 111),Z2585,Z2585⟩,⟨Z3582,(R Z7840 u111 111),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),Z5004,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z6146,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),Z7112,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4204 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨Z3052,(R Z7316 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1394,Z1394⟩,⟨Z2346,(R Z6694 u46 46),Z2346,Z2346⟩,⟨Z3359,(R Z7484 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z732,(R (R Z4845 u78 78) u120 120),Z732,Z732⟩,⟨(R u65 Z1700 65),Z5808,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6885,Z2649,Z2649⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),Z5028,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1165,Z5533,Z1165,Z1165⟩,⟨Z2196,(R Z6480 u46 46),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7373 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z623,Z4674,Z623,Z623⟩,⟨Z1459,(R (R Z5642 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2410,(R Z6745 u111 111),Z2410,Z2410⟩,⟨Z3428,(R Z7679 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z758,(R (R Z4869 u78 78) u112 112),Z758,Z758⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨Z2690,(R Z6928 u46 46),Z2690,Z2690⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33002 ok33002)
