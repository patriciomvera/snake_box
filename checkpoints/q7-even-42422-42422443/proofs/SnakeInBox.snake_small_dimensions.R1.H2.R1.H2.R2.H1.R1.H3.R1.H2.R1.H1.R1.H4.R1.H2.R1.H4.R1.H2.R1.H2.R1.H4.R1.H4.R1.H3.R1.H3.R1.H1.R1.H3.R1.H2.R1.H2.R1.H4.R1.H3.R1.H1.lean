import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s40185 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457327) (lf 155653) (lf 155653)) (node (lf 12416524455) (lf 981902375437156438) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 8486484160886587736122) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 7674674273965792755724) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 8043591158634331406380) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 1026933971449806926) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 8191291198819703324692) (lf 2056395) (lf 2056395))) (node (node (lf 7748434236364146507923) (lf 963864887183458348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 7600869301964008489006) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823360118984) (lf 1135033558256894048) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175145137) (lf 999902482107449404) (lf 16175145137) (lf 16175145137))) (node (node (lf 6375563279) (lf 981886982408585274) (lf 6375563279) (lf 6375563279)) (node (lf 4094074925) (lf 9371783757939645825076) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350171) (lf 1044959919126413348) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980549821) (lf 8191246189211708604484) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1035947769988956250) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 927853679062138956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 936836692953399310) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3228009) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1144031961552699476) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 7010609507207108591638) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893331) (lf 918829990421299246) (lf 10268893331) (lf 10268893331)) (node (lf 12416508055) (lf 9297996778346138517550) (lf 12416508055) (lf 12416508055)) (node (lf 981902380672499858) (lf 1022413881966198798) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 1044943975939375174) (lf 2007251) (lf 2007251))) (node (node (lf 2617548835) (lf 927853682350473292) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198964) (lf 8412679166894570913844) (lf 138551150198964) (lf 138551150198964)) (node (lf 16913244378) (lf 1044959919931719728) (lf 16913244378) (lf 16913244378)) (lf 2089213))) (node (node (node (lf 319495) (lf 3440973) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1035953267547095140) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 8412679180088710447180) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 8191237152325639897102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 927837190347636870) (lf 3252619) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 9298086849239174463532) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609573945487) (lf 1135033558256894036) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449927759) (lf 7305766421785276301338) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 981880382318870574) (lf 12416622745) (lf 12416622745)) (node (lf 122610110882003) (lf 1022435872735952918) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 990893084097576996) (lf 2072821) (lf 2072821))) (node (node (lf 125906229469349) (lf 113258758045774) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1022439175163199568) (lf 6376087639) (lf 6376087639)) (lf 3326217))) (node (node (node (lf 1187973) (lf 3408215) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 1144052852273938439) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 963883575726997582) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 972865490375082004) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1026915279752134700) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 9372081014206750490710) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 972874287273410608) (lf 1974385) (lf 1974385))) (node (node (lf 119859250946194) (lf 1035926879268028468) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150620029098) (lf 1144009971320225838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348821) (lf 124807858618438) (lf 53332287348821) (lf 53332287348821)) (node (lf 134155989614776) (lf 7231970450385677025328) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 15503515811) (lf 1144027563976278094) (lf 15503515811) (lf 15503515811)) (node (lf 13624713411) (lf 8855364999165921312826) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 792721504743063564) (lf 53332690018385) (lf 53332690018385)) (lf 3490079)))) (node (node (node (node (lf 548899) (lf 3326257) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 1035945570965700694) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 1026922976333529146) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 6051198666989325418510) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 9297969755648862617644) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960662733) (lf 1144027563506270286) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 792721505414152214) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 1026915282100977708) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 8855247898978539700270) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360086160) (lf 1144052852273938528) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974965) (lf 936853186835775550) (lf 974965) (lf 974965))) (node (node (lf 6375858199) (lf 1026922978682372154) (lf 6375858199) (lf 6375858199)) (node (lf 8389107757) (lf 918833286473154612) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 1022435873809694758) (lf 122610245066955) (lf 122610245066955)) (node (lf 139104127525053) (lf 8560262135479863541828) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1144034161180262490) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 8412643151291691417676) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 1044923084010487822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3457387) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 8043699245025388494892) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 1080983764853276756) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906676941) (lf 792721505682587674) (lf 15906676941) (lf 15906676941))) (node (node (lf 963853893275631750) (lf 963865986695086126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104465954128038) (lf 7896125293534955274286) (lf 104465954128038) (lf 104465954128038)) (node (lf 12544308436063486623764) (lf 1022407285298987028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 120960775880792) (lf 2056371) (lf 2056371))) (node (node (lf 11476983971) (lf 963882479369502796) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 9371927873127721943092) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 138003474776124) (lf 53332690034775) (lf 53332690034775)) (lf 17047716080))) (node (node (node (lf 1368199) (lf 3457359) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1144039658738401380) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 9371909871923351961676) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 1044956069359321102) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957263) (lf 3375485) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026295952) (lf 1026915279752036396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609439694991) (lf 1144052852273938516) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449731119) (lf 846766900637040676) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 918833289090400308) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 1080959575597416494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881943) (lf 137999447965722) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 7674728330355460833316) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526037914533249156) (lf 981897977524863054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228358201) (lf 7896125300132025040954) (lf 4228358201) (lf 4228358201)) (node (lf 69825364418639) (lf 1044959922616074328) (lf 69825364418639) (lf 69825364418639)) (lf 3244303))) (node (node (node (lf 1253521) (lf 3178841) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1135020364117213262) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 6936714443421567451156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 783720902222528556) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1144008871808598060) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 1144034160576036954) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 846777895753318456) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111373) (lf 1135006071070359604) (lf 1812111373) (lf 1812111373)) (node (lf 9224227823600260169882) (lf 8855473078959908634670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210438467608) (lf 16846127264) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 999920075367235632) (lf 1007675) (lf 1007675))) (node (node (lf 2751782949) (lf 119855693643860) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 102261024522298) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 882793497290637324) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1135024762768031830) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821735768226848774) (lf 1144016568389992506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 720660612304289806) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5167521805) (lf 3457381) (lf 5167521805) (lf 5167521805)) (node (lf 131404458746023) (lf 837764094328520748) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 9298194954321929224270) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 882793497961725974) (lf 7584194605) (lf 7584194605))) (node (node (lf 83572884127876) (lf 1080958477629521964) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 7600896323561772761134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 9298240003512342544486) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1044939577892864062) (lf 974947) (lf 974947))) (node (node (lf 1288081174635429902) (lf 1080966174076698682) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 8389107765) (lf 8855364995867386429492) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 1022424879364341808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529086) (lf 999920076843630662) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 126452897726560) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 112156629172300) (lf 5436416069) (lf 5436416069)) (node (lf 1044962122311188646) (lf 7305658328797149446158) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 8855355984270085161004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364644900102929465358) (lf 126450683084884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 882793498230161434) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 1026916381478387758) (lf 3825410069) (lf 3825410069)) (node (lf 104465551376534) (lf 927837186387722286) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106587159) (lf 936830092997951508) (lf 48934106587159) (lf 48934106587159)) (node (lf 1126034062429536434) (lf 1044957170078908510) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 88253503491431971867082756) (lf 1026932874152804428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516143) (lf 1135006070466150452) (lf 516143) (lf 516143)) (node (lf 53332690001999) (lf 1044959921273897028) (lf 53332690001999) (lf 53332690001999)) (lf 3514795))) (node (node (node (lf 335889) (lf 3293521) (lf 335889) (lf 335889)) (node (lf 130304812916909) (lf 1135033558995271782) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 1026932871938179148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 738678309751390228) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 963864884700430380) (lf 1482931) (lf 1482931)) (node (lf 8781650092566125297862) (lf 1080981565830070358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 792724804620124198) (lf 16175194287) (lf 16175194287))) (node (node (lf 483355) (lf 98965106884660) (lf 483355) (lf 483355)) (node (lf 105016045559987) (lf 8855401021365870575662) (lf 105016045559987) (lf 105016045559987)) (node (lf 118211661586583) (lf 124805711134758) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 56628003282983) (lf 1026933973798649934) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441185969646010416) (lf 8855355991966666555450) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 122610245099727) (lf 7674485122781442850828) (lf 122610245099727) (lf 122610245099727)) (lf 3277079))) (node (node (node (lf 1646745) (lf 3359067) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 8043564137036567134252) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 8486466157483194499150) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 7674638249566820237332) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 837764097751072812) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 9371972904725949218860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461298454544) (lf 9298239996915272777818) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 120958628397112) (lf 16175194289) (lf 16175194289))) (node (node (lf 156132396138508) (lf 918836587625283642) (lf 156132396138508) (lf 156132396138508)) (node (lf 499771) (lf 9372026949020989390894) (lf 499771) (lf 499771)) (node (lf 1794139) (lf 1022408385884373028) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 7231979464182001549372) (lf 2056379) (lf 2056379))) (node (node (lf 3288670245) (lf 126452763508820) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 1144016568389894202) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 999887087602483212) (lf 1876195) (lf 1876195)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 119855693693018) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 9371981919621785370682) (lf 127008023044291) (lf 127008023044291)) (node (lf 65427989127207) (lf 828750301896310798) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 112709673787531) (lf 3457383) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781442908838841073806) (lf 8412553061706957799468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 981902372551442516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 120957017702422) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 1144008872412823596) (lf 1237015) (lf 1237015)) (node (lf 12416606375) (lf 837765194645454894) (lf 12416606375) (lf 12416606375)) (node (lf 14430134467) (lf 124805308317708) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1044942876427747396) (lf 811059) (lf 811059))) (node (node (lf 1319064) (lf 1144016568389681157) (lf 1319064) (lf 1319064)) (node (lf 139100906021037) (lf 1026919677798547508) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956382669815962) (lf 936845487771353136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114718431))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 138547525812320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 1135019264605585484) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 7010609502809062080526) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 783705509597364358) (lf 3359091) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849705) (lf 8043708252224643252268) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609573945543) (lf 1035953265466703956) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523751535) (lf 120957017735194) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780631) (lf 1080959577006932014) (lf 10805780631) (lf 10805780631)) (node (lf 1515701) (lf 8855364992568851546158) (lf 1515701) (lf 1515701)) (node (lf 52232641372183) (lf 1022408384944848918) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 7231916400593078714404) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692565667) (lf 1135019265209892940) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705583) (lf 9371972909123995729972) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338127) (lf 1022439174492110918) (lf 6510338127) (lf 6510338127)) (lf 3211529))) (node (node (node (lf 1187975) (lf 3424597) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1144046255673950320) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 9371972922318135263308) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 846764700808478740) (lf 893027) (lf 893027))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 981879283209945132) (lf 1532083) (lf 1532083)) (node (lf 8781650092566125265038) (lf 9371972927815693402198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 828759099197292592) (lf 17114718415) (lf 17114718415))) (node (node (lf 120409073868947) (lf 98962489376775) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 9298140893534214635566) (lf 103916399648923) (lf 103916399648923)) (node (lf 972895731106496662) (lf 138001327063100) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443580633) (lf 8191291208715307974694) (lf 16443580633) (lf 16443580633))) (node (node (lf 10847144904496058220550) (lf 1080977167783411719) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926021652528) (lf 7896134307331279798330) (lf 175926021652528) (lf 175926021652528)) (node (lf 122610177982670) (lf 720658413146783756) (lf 122610177982670) (lf 122610177982670)) (lf 3490077))) (node (node (node (lf 1812045835) (lf 3490139) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 9371729710346070769708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124496039062568972) (lf 981897974907617358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 990896381558767636) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 918828891043889196) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 9372026947921477763116) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595529) (lf 1080989262411497568) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177937) (lf 882808891795603516) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812127759) (lf 102263641767994) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860085) (lf 8412553066105004310580) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 1022425978070679588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 1044956072446328892) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7046832169) (lf 138547391594580) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 8855401027962940342330) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069)) (lf 3457325))))) (node (node (node (node (node (lf 548869) (lf 3506479) (lf 548869) (lf 548869)) (node (lf 15637749927) (lf 117656670437462) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 7010609501709550452748) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 810742497369554988) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849485) (lf 1035941170838765646) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 720660612841160726) (lf 2056363) (lf 2056363))) (node (node (lf 1220629) (lf 94566926254124) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 810743596075876398) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 1144040757645852768) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132506789224625) (lf 1044938478381236284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375858203) (lf 102263507648570) (lf 6375858203) (lf 6375858203)) (node (lf 499765) (lf 7600977391653600460852) (lf 499765) (lf 499765)) (node (lf 121510733439179) (lf 1022413883576811558) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 7969930296323065118788) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 1080983766262743130) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489772093574) (lf 7896134317226884448332) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777095) (lf 972865489972428814) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 7600977387255553949740) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784583) (lf 119853210615892) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177933) (lf 990906277297782806) (lf 16175177933) (lf 16175177933))) (node (node (lf 118207768879251) (lf 927837189676056622) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819259559) (lf 9371783754641110941742) (lf 12819259559) (lf 12819259559)) (node (lf 46734814781461) (lf 936826794463068174) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 120960239009872) (lf 2007219) (lf 2007219))) (node (node (lf 11208532131) (lf 927853682484691020) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198956) (lf 9371909858729212428340) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553297944780) (lf 1022420481854636088) (lf 138553297944780) (lf 138553297944780)) (lf 17114833137))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1080989263820882020) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012103) (lf 8486466156383682871372) (lf 15638012103) (lf 15638012103)) (node (lf 15638257893) (lf 990900779202691086) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328744) (lf 963864884029325356) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 131405666967695) (lf 1144040757645852756) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 747687708834709540) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 1144009971924451374) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 95663954755630) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 138003474464790) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 8560118002699601379364) (lf 2007269) (lf 2007269))) (node (node (lf 125906229502117) (lf 963883578881130574) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866543) (lf 9372080995515052818484) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451407) (lf 1044959922079203408) (lf 69825364451407) (lf 69825364451407)) (lf 3195149))) (node (node (node (lf 1253509) (lf 3424599) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486540) (lf 1144052852877934716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 981897974504915022) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 120957017686036) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1035922479141093420) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 1035947767908532314) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 120958091526192) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119859250946186) (lf 1035926879402246196) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227824150620029082) (lf 8855464071760653877294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332425) (lf 124808529707088) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 8191201142220318539824) (lf 1024123) (lf 1024123))) (node (node (lf 15503581351) (lf 1144027564110495822) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 9298086856935755857978) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 828750301762093068) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1035945571099918422) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 1035930175722487866) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 7231790287708884205582) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624369291) (lf 3375461) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904807) (lf 9371756731943835041836) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301325) (lf 8855464089352839921742) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 828750302433181718) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840614172431630340) (lf 1035922481221517356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 9297969756748374245422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080978823225868432) (lf 9371981942711529554020) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958563) (lf 972881983854805054) (lf 958563) (lf 958563))) (node (node (lf 6375858191) (lf 1035930175722176517) (lf 6375858191) (lf 6375858191)) (node (lf 1024061) (lf 8855355988668131672116) (lf 1024061) (lf 1024061)) (node (lf 122610245066907) (lf 1044959919260631078) (lf 122610245066907) (lf 122610245066907)) (node (lf 9335178535360133824700) (lf 990906280519008326) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 106501) (lf 3506497) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 125353251864672) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 9371873843126332932172) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999238) (lf 6493992582353198022670) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3154255887) (lf 3285391) (lf 3154255887) (lf 3154255887)) (node (lf 7583703085) (lf 918828888426643500) (lf 7583703085) (lf 7583703085)) (node (lf 52232104501263) (lf 1135026961187029076) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 828750302701617178) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 981880385204600878) (lf 1677910037) (lf 1677910037)) (node (lf 104465954128022) (lf 918829987938271278) (lf 104465954128022) (lf 104465954128022)) (node (lf 102762974708232082422267924) (lf 1022413882368851988) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 999917875270238296) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 963882479503720524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341807) (lf 1026919677798645812) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034767) (lf 1044959920737026108) (lf 53332690034767) (lf 53332690034767)) (lf 3162371))) (node (node (node (lf 1630343) (lf 3490127) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1080990363332509798) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 981896875395989580) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 720658413683654676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 1080958476085788716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609439662223) (lf 981902372954128470) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194343) (lf 855774099891798052) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 927840488210939956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 1144009971320127534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441649815) (lf 1022413882771505178) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 7674737337554715590692) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 113258623926350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228358193) (lf 8043699252721969889338) (lf 4228358193) (lf 4228358193)) (node (lf 6376054863) (lf 124809469722718) (lf 6376054863) (lf 6376054863)) (lf 3195157))) (node (node (node (lf 1384593) (lf 3211609) (lf 1384593) (lf 1384593)) (node (lf 26941189349415) (lf 7600842279266732589100) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698504387) (lf 1144027563506171982) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 7231862348601457147924) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 810742499852582956) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 8486529189186280128556) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192721) (lf 9371972930014716657754) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 855785095008075832) (lf 16175194345) (lf 16175194345))) (node (node (lf 4093861909) (lf 1144013270325116980) (lf 4093861909) (lf 4093861909)) (node (lf 1548349) (lf 9298194936729743179822) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 124809469231198) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 7674728341350577111096) (lf 2072827) (lf 2072827))) (node (node (lf 3288670247) (lf 8926265428) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 1035930175722389562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769360) (lf 936836692819181580) (lf 193520556769360) (lf 193520556769360)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1135024762902249558) (lf 1400875) (lf 1400875)) (node (lf 118210990497987) (lf 9371972912422530613306) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003056068993060733092) (lf 738678309348737038) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5167751181) (lf 3359079) (lf 5167751181) (lf 5167751181)) (node (lf 131404458745999) (lf 7896044227642150830124) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 9298239990318203011150) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 891800697216483350) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 1135001673023848492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 837765193840148526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 9372026979807314968678) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 891820489096872004) (lf 974931) (lf 974931))) (node (node (lf 1288081174635397134) (lf 1080966174210916410) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8389107757) (lf 9371873829932193398836) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 1022425978875985968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902398014) (lf 8560262142076933308496) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 131950321729632) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 1026932871938080844) (lf 5973286981) (lf 5973286981)) (node (lf 1071983720075411622) (lf 7674593210272011567118) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526761) (lf 9298077842039919706156) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644899552838074382) (lf 131948912312404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 891800697484918810) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 7896134300734210031662) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 1044959918052671508) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 7674593222366639472676) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 1035940073541779532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 1144013269855109172) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701911) (lf 1022431477910601798) (lf 69825498701911) (lf 69825498701911)) (lf 3547567))) (node (node (node (lf 598033) (lf 3342673) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 1144040758250029158) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1035940071327137868) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 747685509006147604) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805715087) (lf 3506557) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 8412679162496524402732) (lf 12550840499) (lf 12550840499)) (node (lf 8191291231262545068174) (lf 1135024762163822678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 846768000148668454) (lf 17114718439) (lf 17114718439))) (node (node (lf 745499) (lf 963869285229969460) (lf 745499) (lf 745499)) (node (lf 105016045559979) (lf 9298122879135705120814) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 124806382223408) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007273) (lf 8560118003799113007142) (lf 2007273) (lf 2007273))) (node (node (lf 56628003266595) (lf 1035941173053407310) (lf 56628003266595) (lf 56628003266595)) (node (lf 1441185969646010416) (lf 9298077849736501100602) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140202699612375) (lf 720657313635139596) (lf 140202699612375) (lf 140202699612375)) (lf 3326231))) (node (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 783720899605282860) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 8855401038958056620110) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 7010609506107596963860) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 918828887084204037) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 8855473077860397006892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901350691461164236816) (lf 9372026973210245202010) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507191877809) (lf 999900283084193848) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 156134677889044) (lf 927843786745823290) (lf 156134677889044) (lf 156134677889044)) (node (lf 8389107771) (lf 9372080992216517935150) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844703002698) (lf 1022413883442593828) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072701) (lf 7674701321951836094524) (lf 2072701) (lf 2072701))) (node (node (lf 3825541157) (lf 126452897726548) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 8043744288718243676218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1044923083876270092) (lf 1892579) (lf 1892579)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 119855827910746) (lf 11745468587) (lf 11745468587)) (node (lf 127008023109831) (lf 9298239979323086733370) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 846764700405825550) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835723) (lf 3506535) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 8486340038001930223660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 117654187327572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 999887088273571862) (lf 8389500973) (lf 8389500973))) (node (node (lf 5838675991) (lf 810743599364210734) (lf 5838675991) (lf 5838675991)) (node (lf 12416606359) (lf 8412553062806469427246) (lf 12416606359) (lf 12416606359)) (node (lf 14430134419) (lf 124805308334094) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 936857584882286662) (lf 679987) (lf 679987))) (node (node (lf 1319056) (lf 1144016568860000314) (lf 1319056) (lf 1319056)) (node (lf 139100905971885) (lf 1080962874132299828) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766861) (lf 1022435874480783408) (lf 139103053766861) (lf 139103053766861)) (lf 17114718399))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 139646903238752) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 1144026463994544204) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 7674701296663068655630) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 927820697673220230) (lf 3424627) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030849681) (lf 927836087681400876) (lf 132503030849681) (lf 132503030849681)) (node (lf 131405666967751) (lf 1080989262411497556) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 999887088542007322) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 1080959575597105159) (lf 12416393367) (lf 12416393367)) (node (lf 1515689) (lf 9298086850338686091310) (lf 1515689) (lf 1515689)) (node (lf 103367511432038939215151174) (lf 1022413882503069718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 7674638258362913259556) (lf 7852564565) (lf 7852564565))) (node (node (lf 125906229436579) (lf 1144026464464650316) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 8855473082258443518004) (lf 8523341883) (lf 8523341883)) (node (lf 8523620447) (lf 1022435876628267088) (lf 8523620447) (lf 8523620447)) (lf 3227913))) (node (node (node (lf 1253511) (lf 3473749) (lf 1253511) (lf 1253511)) (node (lf 130304812884109) (lf 1144046255808168048) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107521035) (lf 9298239989218691383372) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 855771900063236116) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 8412697176895033917484) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 8855473100950141190230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718383) (lf 846773497706807344) (lf 17114718383) (lf 17114718383))) (node (node (lf 120409073868939) (lf 98965106982964) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 9371927869829187059758) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962077846) (lf 124807321747518) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1908953) (lf 7674674293757002055728) (lf 1908953) (lf 1908953))) (node (node (lf 15503532199) (lf 1080977169327194190) (lf 15503532199) (lf 15503532199)) (node (lf 175925887434800) (lf 8043708259921224646714) (lf 175925887434800) (lf 175925887434800)) (node (lf 139652943790294) (lf 720660612170072076) (lf 139652943790294) (lf 139652943790294)) (lf 3522845))) (node (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 6862999537914772619308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301387) (lf 8855419053356566134862) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 8191210134026410508308) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 927836090164428844) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 9372080991117006307372) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595473) (lf 1135032458745249888) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177905) (lf 936852087324147772) (lf 16175177905) (lf 16175177905))) (node (node (lf 4228079639) (lf 963872583764852794) (lf 4228079639) (lf 4228079639)) (node (lf 4094124077) (lf 8486340042399976734772) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825607806998102042) (lf 936838889090973732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065690684) (lf 8560226103384309628990) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7046897705) (lf 138547525812308) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 9298122885732774887482) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 7674593209172499939340) (lf 57731139018789) (lf 57731139018789)) (lf 3522861))))) (node (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 117656804655190) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 9298140900131284402234) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644037) (lf 7674701295563557027852) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 8412526040109193527340) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 1080977167783559246) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 738678309885607958) (lf 1663147) (lf 1663147))) (node (node (lf 5704425491) (lf 94567060471852) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025317) (lf 7896017207143898185774) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 1135039055815114848) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16174948529) (lf 882809991307231294) (lf 16174948529) (lf 16174948529))) (node (node (lf 4228046863) (lf 102263641866298) (lf 4228046863) (lf 4228046863)) (node (lf 8389107765) (lf 918833285667848244) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 936839988602601510) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484285) (lf 8191291225207982391364) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1080983766396960858) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489704943750) (lf 8043708269816829296716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 120957017636878) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3359083) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 918828887621337132) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 1026940568519524436) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 8191291199919214952470) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429659287) (lf 927837189810274350) (lf 14429659287) (lf 14429659287)) (node (lf 12819259543) (lf 7600977388355065577518) (lf 12819259543) (lf 12819259543)) (node (lf 48933972254741) (lf 1022435872199081998) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 999913477223727184) (lf 2056419) (lf 2056419))) (node (node (lf 11476967587) (lf 112159112200268) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 981883681256456244) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16913244364) (lf 936849884207251512) (lf 16913244364) (lf 16913244364)) (lf 2089201))) (node (node (node (lf 1171591) (lf 3359055) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 1135032459349426276) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 8855401037858544992332) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 990906276760911886) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 981879282807242796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439695047) (lf 1135039055815114836) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735119) (lf 792723705108496420) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 837768495663366196) (lf 12416458905) (lf 12416458905)) (node (lf 32439015923739) (lf 1026916379263664174) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748119) (lf 1022439171270885398) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007221) (lf 7010609514903689986084) (lf 2007221) (lf 2007221))) (node (node (lf 6641602578041397330052) (lf 963883579015348302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 7600977394952135344186) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 138003475005528) (lf 6376087631) (lf 6376087631)) (lf 3244301))) (node (node (node (lf 1384581) (lf 3473751) (lf 1384581) (lf 1384581)) (node (lf 8707709974640019669132) (lf 6641611587432091074604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 113256140800078) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 999887088139354132) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 139647037456389) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 1080958476085887020) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412305) (lf 1080983764853325914) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 999895885037682736) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 981886983751221386) (lf 1080962875541815348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 9298185929530488422446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287332377) (lf 124809066578008) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 7674728336952530599984) (lf 1040507) (lf 1040507))) (node (node (lf 8486285992611741450374) (lf 117656670355540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729795) (lf 9371873833230728282170) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818520) (lf 846764700271607820) (lf 193520556818520) (lf 193520556818520)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 1080981567239487574) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 1080966172667281466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 7674512145478718750734) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 7527109346167288709164) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323533) (lf 9371972923417646891086) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 846764700942696470) (lf 8389533805) (lf 8389533805))) (node (node (lf 99516071190675) (lf 1080958477495304236) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 9371756733043346669614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 120959031050302) (lf 958547) (lf 958547))) (node (node (lf 1288063580033433614) (lf 1035930177802911802) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4094074925) (lf 9371864822732938641460) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 1022418282294476848) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 8191291226307494019142) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3522881) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 125353386082400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286983) (lf 963882476215369804) (lf 5973286983) (lf 5973286983)) (node (lf 1071984270166999206) (lf 7674584203072756809742) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3154239499) (lf 3375473) (lf 3154239499) (lf 3154239499)) (node (lf 7583703081) (lf 8412634126500250615852) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465414) (lf 1144034160575987796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 846764701211131930) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410071) (lf 95666437881902) (lf 3825410071) (lf 3825410071)) (node (lf 101167016493206) (lf 8855355985369596788782) (lf 101167016493206) (lf 101167016493206)) (node (lf 12544308434414017740820) (lf 1022418280415428628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 122060555944030) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 112159112298572) (lf 1351717) (lf 1351717)) (node (lf 516155) (lf 1035926877187604532) (lf 516155) (lf 516155)) (node (lf 69825498701915) (lf 936853182742134846) (lf 69825498701915) (lf 69825498701915)) (lf 3416479))) (node (node (node (lf 139269) (lf 3211601) (lf 139269) (lf 139269)) (node (lf 130304007577765) (lf 1080990363466727526) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 8855419052257054507084) (lf 15638077641) (lf 15638077641)) (node (lf 15638241481) (lf 720660612706942996) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1144008871808499756) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 8855419057754612645974) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 120957286219812) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 927840488345157684) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 963865984212058158) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631495) (lf 138003474497562) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 8191291207615796346916) (lf 8523800679) (lf 8523800679))) (node (node (lf 8412526040113757855876) (lf 113258758144078) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228325425) (lf 918836585008037946) (lf 4228325425) (lf 4228325425)) (node (lf 8523604055) (lf 127558584336488) (lf 8523604055) (lf 8523604055)) (lf 3162391))) (node (node (node (lf 1646737) (lf 3277145) (lf 1646737) (lf 1646737)) (node (lf 34637904994347) (lf 783720898799976492) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698504331) (lf 963883576398102606) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 990882087907393556) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 810742499986800684) (lf 1812127763) (lf 1812127763)) (node (lf 64324987297813) (lf 8855464070661142249516) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553310987325458780586000) (lf 8855473103149164445786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 936849888300892216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4093861901) (lf 1144013270459334708) (lf 4093861901) (lf 4093861901)) (node (lf 4094124085) (lf 9371981913024715604014) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 138003608764510) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 8560226100085774745656) (lf 2089211) (lf 2089211))) (node (node (lf 3825541159) (lf 9060483156) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 1080966172667183162) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 972865489838211084) (lf 827491) (lf 827491)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1144031962022789206) (lf 3154485291) (lf 3154485291)) (node (lf 118211393167559) (lf 8855473085556978401338) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 747685508603494414) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 8043618180232095678508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 9372026966613175435342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 936836693490270230) (lf 7315693645) (lf 7315693645))) (node (node (lf 98966046916740) (lf 1135001673158066220) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 7896044228741662457902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586579) (lf 9372081023002843512934) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 936856485370658884) (lf 974899) (lf 974899))) (node (node (lf 10805772432) (lf 1135009369605242938) (lf 10805772432) (lf 10805772432)) (node (lf 103916399665325) (lf 981883680853753908) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029609626) (lf 936845486160740400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544365527102) (lf 999920077514719312) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 131950455947360) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 1035940071327039564) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 990883187016384526) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526737) (lf 9371864818334892130348) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609573945547) (lf 138546787385428) (lf 122609573945547) (lf 122609573945547)) (node (lf 1957999) (lf 936836693758705690) (lf 1957999) (lf 1957999))) (node (node (lf 5973155865) (lf 1035923580867362862) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 8043708253324154880046) (lf 3825639465) (lf 3825639465)) (node (lf 52232775720983) (lf 124805308399638) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 6789194542823244169252) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414894044227608580) (lf 1080976069681348684) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1040447) (lf 8486529193584326639668) (lf 1040447) (lf 1040447)) (node (lf 6510338135) (lf 1022435875957178438) (lf 6510338135) (lf 6510338135)) (lf 3383707))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 1135039056419192944) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1135019264605683788) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 792721505279934484) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456911) (lf 3539325) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 8855401020266358947884) (lf 12148170915) (lf 12148170915)) (node (lf 8781587041621250719886) (lf 1144031961552781398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911055) (lf 936839992696242214) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107389979) (lf 981883683739484212) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559963) (lf 981880382721572910) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917878962176198) (lf 124806919094328) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2007257) (lf 7674728331454972461094) (lf 2007257) (lf 2007257))) (node (node (lf 10846892702916925472774) (lf 1080977167783411717) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 175926021685304) (lf 9371864826031473524794) (lf 175926021685304) (lf 175926021685304)) (node (lf 140202699612367) (lf 6051198665889813790732) (lf 140202699612367) (lf 140202699612367)) (lf 3375389))) (node (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 8412499018511429255212) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 9298122896727891165262) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958115) (lf 8191201126827155750932) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 918828890909671468) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 9371981911925203976236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178595533) (lf 9372081016405773746266) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 1044936279357980728) (lf 16175177961) (lf 16175177961))) (node (node (lf 156134677889036) (lf 927843786880041018) (lf 156134677889036) (lf 156134677889036)) (node (lf 33539064504365) (lf 7527109350565335220276) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696389844703002650) (lf 1022418281489170468) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 8560145037491505184828) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7046766629) (lf 131950321729620) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 963872581281824826) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 6493992581253686394892) (lf 1859779) (lf 1859779)) (lf 3375405)))) (node (node (node (node (lf 1204363) (lf 3473723) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1026940570734198874) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 9372026955618059157562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 855771899660582926) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 3178857) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 8855274919476792344620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 1026938369496236116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 1044923084547358742) (lf 7315497005) (lf 7315497005))) (node (node (lf 5838659603) (lf 810743599498428462) (lf 5838659603) (lf 5838659603)) (node (lf 12819308711) (lf 8486340039101441851438) (lf 12819308711) (lf 12819308711)) (node (lf 14698569923) (lf 137999447867406) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 120959567921222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805772432) (lf 1144016568389681159) (lf 10805772432) (lf 10805772432)) (node (lf 103916332548268) (lf 1144013269855010868) (lf 103916332548268) (lf 103916332548268)) (node (lf 138553297944780) (lf 124809335144496) (lf 138553297944780) (lf 138553297944780)) (lf 17114587327))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 139646433230855) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 8043744298613848326220) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960348811304) (lf 7305793436785970806798) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600842263877932630150) (lf 3506547) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030833321) (lf 8412643133699505373228) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858267791) (lf 1144039658134208596) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 1044923084815794202) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 1080959577141149742) (lf 14563877015) (lf 14563877015)) (node (lf 1515673) (lf 9371873826633658515502) (lf 1515673) (lf 1515673)) (node (lf 103367511432038939215151126) (lf 1022425977131155478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 990888686051000356) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413531813) (lf 1144026464598868044) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 9371981916323250487348) (lf 8523341871) (lf 8523341871)) (node (lf 52232909938767) (lf 124809335406672) (lf 52232909938767) (lf 52232909938767)) (lf 3260681))) (node (node (node (lf 1384583) (lf 3490133) (lf 1384583) (lf 1384583)) (node (lf 6936768500368374268044) (lf 1144052852273938437) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 9372026965513663807564) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 882793497827508244) (lf 892971) (lf 892971))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 8855419034664868462636) (lf 1466515) (lf 1466515)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 855780696961564720) (lf 16040714415) (lf 16040714415))) (node (node (lf 102264984453258) (lf 1026919680013271092) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276699) (lf 1080959575597514798) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917328870719638) (lf 138001461280830) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1908921) (lf 8560118009296671146032) (lf 1908921) (lf 1908921))) (node (node (lf 11745419427) (lf 1135020364721520718) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 927843784262795322) (lf 4765294659) (lf 4765294659)) (node (lf 139652943790286) (lf 738678309214519308) (lf 139652943790286) (lf 139652943790286)) (lf 3359007))) (node (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 7527082324569524437036) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082829) (lf 9298140911126400680014) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 7674728321559367811092) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 927836090298646572) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 6862999539014284247086) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 1144039658134208608) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 972880884343177276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375563287) (lf 963872583899070522) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860077) (lf 8855274923874838855732) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350227) (lf 1022435873675477028) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347516) (lf 999920076306759742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342766245) (lf 139646903238740) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 9371909862027747311674) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 6936768482219049484300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359023))))) (node (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 1026938371710943318) (lf 12416524453) (lf 12416524453)) (node (lf 56630687883331) (lf 9371927876426256826426) (lf 56630687883331) (lf 56630687883331)) (node (lf 134705812644005) (lf 720657313769357326) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 8855247897879028072492) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 1135020364117311566) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 747685509140365334) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5704458261) (lf 1026915281966759980) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025301) (lf 810743596881182766) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080978823360118928) (lf 1144046255204073568) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8892402629997261095088) (lf 891817190561988670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6375530511) (lf 1026922978548154426) (lf 6375530511) (lf 6375530511)) (node (lf 499757) (lf 7896125296833490157620) (lf 499757) (lf 499757)) (node (lf 121510733373595) (lf 1022431475763118118) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980353213) (lf 8560226106682844512324) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 1144034161046044762) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 927853679867445324) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 999887087736700942) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891648401540) (lf 3391851) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703087) (lf 7896125292435443646508) (lf 7583703087) (lf 7583703087)) (node (lf 52232238784527) (lf 1035947767908483156) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 747685509408800794) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642899) (lf 95666437783598) (lf 14429642899) (lf 14429642899)) (node (lf 12819161239) (lf 918829987132964910) (lf 12819161239) (lf 12819161239)) (node (lf 12544308436063486623812) (lf 124805308383252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 1044949473497514064) (lf 2056403) (lf 2056403))) (node (node (lf 12013838499) (lf 112159246417996) (lf 12013838499) (lf 12013838499)) (node (lf 138551150149804) (lf 8855419039062914973748) (lf 138551150149804) (lf 138551150149804)) (node (lf 1826911) (lf 1022421581634715708) (lf 1826911) (lf 1826911)) (lf 2072817))) (node (node (node (lf 1237127) (lf 3440975) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 1144039658604183652) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270277) (lf 9298122895628379537484) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 999920073085534222) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328720) (lf 94564443127852) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 113813078204559) (lf 1144046255204073556) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735087) (lf 828752502127525924) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 918833288956182580) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 1035923578652622894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 124805308432410) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 990895283120865316) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412490009117514285188) (lf 981897977390645326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796044462) (lf 918836584202731578) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523604059) (lf 1022439175700070488) (lf 8523604059) (lf 8523604059)) (lf 3162383))) (node (node (node (lf 1646725) (lf 3490135) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488437388) (lf 6862972516317008347180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 1080977167783460942) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 1044923084413141012) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 783720902088310828) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1135001672419639340) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192781) (lf 1135026961187078234) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 1044931881311469616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 981886983751221386) (lf 1080962875676033076) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 9371972905825460846638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691760790363645214744) (lf 15235514528) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 8560226095687728234544) (lf 1007707) (lf 1007707))) (node (node (lf 1384489) (lf 117656804573268) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 981886979388637242) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 855771899526365196) (lf 193520556818512) (lf 193520556818512)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 1080981567373705302) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 1135009369001033786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 720658413281001486) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 7600896322462261133356) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 8855473096552094679118) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 855771900197453846) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 1080958476085460999) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 7527109347266800336942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 9372081021903331885156) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 999903581619077182) (lf 958515) (lf 958515))) (node (node (lf 1288081174635429910) (lf 1035930175722176519) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 68723570810925) (lf 927840485727911988) (lf 68723570810925) (lf 68723570810925)) (node (lf 120410684874907) (lf 846773493613166640) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529118) (lf 8560262136579375169606) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 126452763508832) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 981896874993287244) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 6936723447322287325198) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5301985295) (lf 3408241) (lf 5301985295) (lf 5301985295)) (node (lf 7583703057) (lf 8486421102795223040044) (lf 7583703057) (lf 7583703057)) (node (lf 100949364581849158054887438) (lf 125351037239380) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 855771900465889306) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 95666572099630) (lf 5972893719) (lf 5972893719)) (node (lf 104465954029718) (lf 9371864819434403758126) (lf 104465954029718) (lf 104465954029718)) (node (lf 1761367) (lf 1022420479438716948) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 127558114082920) (lf 1728691) (lf 1728691))) (node (node (lf 55528894341157) (lf 112159246516300) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 1080962874132398132) (lf 8523341883) (lf 8523341883)) (node (lf 6510338139) (lf 1022431477776384068) (lf 6510338139) (lf 6510338139)) (lf 3449251))) (node (node (node (lf 204817) (lf 3244369) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 9371927886321861476428) (lf 15638143177) (lf 15638143177)) (node (lf 15638241449) (lf 990876590349172756) (lf 15638241449) (lf 15638241449))) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8043744281021662281772) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 9371927891819419615318) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194319) (lf 999889287967916068) (lf 16175194319) (lf 16175194319))) (node (node (lf 221203) (lf 98964972666932) (lf 221203) (lf 221203)) (node (lf 94905178124557991190806554) (lf 8486466139891008454702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976631447) (lf 124805576917028) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 6789194543922755797030) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368103) (lf 1026933973664432206) (lf 1368103) (lf 1368103)) (node (lf 4094107697) (lf 8486421110491804434490) (lf 4094107697) (lf 4094107697)) (node (lf 8523604047) (lf 720654015100207116) (lf 8523604047) (lf 8523604047)) (lf 3227927))) (node (node (node (lf 1384601) (lf 3293529) (lf 1384601) (lf 1384601)) (node (lf 26941189349391) (lf 7895990184446622285868) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 8412679181188222074958) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 6936768486617095995412) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 837764097616855084) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 9298185928430976794668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901283135817486237712) (lf 9298194960918998990938) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194321) (lf 972878685319921720) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093812749) (lf 918836587491065914) (lf 4093812749) (lf 4093812749)) (node (lf 4094124077) (lf 9298239972726016966702) (lf 4094124077) (lf 4094124077)) (node (lf 119311374549144) (lf 127558583844968) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056411) (lf 999920075904106552) (lf 2056411) (lf 2056411))) (node (node (lf 7046766631) (lf 125353251864660) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 1135009369000935482) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 120957017620492) (lf 843875) (lf 843875)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 1144031962157006934) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 9298194943326812946490) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 792721504877281294) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3424615) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 837764095133827116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 9372081009808703979598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 972865490509299734) (lf 7315693613) (lf 7315693613))) (node (node (lf 98966248267908) (lf 1144008872278605868) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819308723) (lf 8043618181331607306286) (lf 12819308723) (lf 12819308723)) (node (lf 14698602707) (lf 9372081028500401651824) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 120959433703492) (lf 811091) (lf 811091))) (node (node (lf 10805772432) (lf 1135009369739460666) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021045) (lf 98962489638964) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224362949183415074970) (lf 1022431476434206768) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 115457101795695841518534718))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 138547391594592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 1080976068271833164) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 7674638246268285353998) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198697611) (lf 3539313) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849709) (lf 7896134299634698403884) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858300559) (lf 139646433230932) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 972865490777735194) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268893333) (lf 1080959575597105157) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423310975000) (lf 927837187193028654) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48934106488855) (lf 137999447932950) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 6936768495413189017636) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413499043) (lf 1080976069815566412) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 8855464075059188760628) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 138003474858054) (lf 69825498701903) (lf 69825498701903)) (lf 3178761))) (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1135039056553410672) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 1144026463994642508) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 828750302298963988) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 3359103) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 9371909854331165917228) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297806) (lf 8486529212276024311894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 120957420437542) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 98964972765236) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 8855419035764380090414) (lf 103916399648939) (lf 103916399648939)) (node (lf 999917878962176150) (lf 124807187529788) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2007225) (lf 990906278371524646) (lf 2007225) (lf 2007225))) (node (node (lf 88859811084653856798556166) (lf 1080977169192976462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926021685296) (lf 927843783457488954) (lf 175926021685296) (lf 175926021685296)) (node (lf 140202699579599) (lf 7674512144379207122956) (lf 140202699579599) (lf 140202699579599)) (lf 3391773))) (node (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 9297942734051098345516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124497688531386380) (lf 9371909873022863589454) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 8560136008302017871892) (lf 2056431) (lf 2056431))) (node (node (lf 10403111059) (lf 918828887084204039) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 9298239971626505338924) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858316945) (lf 1035953265466703968) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 855787294031331388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 156134677839884) (lf 102263507550266) (lf 156134677839884) (lf 156134677839884)) (node (lf 4094124085) (lf 837768493180338228) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844702937114) (lf 1022420480512458788) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020088513050675347516) (lf 990899682778054716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825606697) (lf 131950455947348) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 8486466146488078221370) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 6936714439023520940044) (lf 1859747) (lf 1859747)) (lf 3440941)))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1026940570868416602) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 9372080998813587701818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 891800696679612430) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3211625) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 9297996777246626889772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1080981565829988436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 7674584207470803320854) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777027746147745798) (lf 837765197128482862) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 8855274920576303972398) (lf 12819308695) (lf 12819308695)) (node (lf 14698569875) (lf 1022408384407977998) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 999907979665588294) (lf 2007267) (lf 2007267))) (node (node (lf 10805772432) (lf 1144016568994218042) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 963869282746941492) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832845004) (lf 138003474677808) (lf 14832845004) (lf 14832845004)) (lf 1148555359906676926))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 139647037456480) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 963882476886474828) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960214593576) (lf 7674728318260832927758) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 927837190414786694) (lf 3539315) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030833297) (lf 8855364991469339918380) (lf 132503030833297) (lf 132503030833297)) (node (lf 131406606508239) (lf 1080990361923141716) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735143) (lf 7010609509406131847194) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 1135002772535476270) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 963865983540953134) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038389123694614) (lf 1022431474689376278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 8560081973902582349860) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905692598437) (lf 113258623828046) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 9298239976024551850036) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451415) (lf 138003474939984) (lf 69825364451415) (lf 69825364451415)) (lf 3293449))) (node (node (node (lf 1646727) (lf 3359063) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486564) (lf 1144052852743716988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 9372081008709192351820) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 936836693356052500) (lf 909411) (lf 909411))) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 9371927868729675431980) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412365) (lf 9372026971011221946454) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762097385646) (lf 936845490254381104) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 119857170497674) (lf 1026919677798285319) (lf 119857170497674) (lf 119857170497674)) (node (lf 105015911211163) (lf 1135002771931267118) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 124807724400708) (lf 1777753) (lf 1777753)) (node (lf 1777849) (lf 7010609521500759752752) (lf 1777849) (lf 1777849))) (node (node (lf 127005338427555) (lf 1135020364855738446) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 8486430117691059191866) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 747685508469276684) (lf 139652943757518) (lf 139652943757518)) (lf 3408159))) (node (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 7600869300864496861228) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849541) (lf 9371927887421373104206) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 7674737328758622568468) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 94566926155820) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 7527082325669036064814) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 1080990361923141728) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145169) (lf 120958896832572) (lf 16175145169) (lf 16175145169))) (node (node (lf 4228079631) (lf 981886982274367546) (lf 4228079631) (lf 4228079631)) (node (lf 8389107771) (lf 9297996781644673400884) (lf 8389107771) (lf 8389107771)) (node (lf 122610379350219) (lf 138003474579492) (lf 122610379350219) (lf 122610379350219)) (node (lf 16980549853) (lf 7674737355146901635140) (lf 16980549853) (lf 16980549853))) (node (node (lf 11879653543) (lf 139647037456468) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 981886979791339578) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 7674638245168773726220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p40185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236445650798d6240a283bc8db0f5a21cc46b87b511921dd43868572a0eb1ae4839c7650f2141c615586e8a0df17c43a386a70c1d41b6112829aa0d717c43559028a0d3413c46b506786561cbc2ae50598eca4162832c3991e41418e4618896a0c308541528276914f229c334505f8812188282ec899116a219282dc0db0591416610a83b305461e5c8268276a0af1d9c2b9870d0ef14156287853a8f1f1d943c7505384320a9c13b505190e2413e46c88c8900322d4400504d900222d446f504b818202fc00e806902511ef645587bca0930b7439880fb0655411e1ef841e862b00dc0fe81a303910c2e18587230629411606f819e813f00cc127809ea087145c2c9504181ea03cc398503f85a60d8281ec2d1065540ee01a8745022d40e62a08730a06f03fc2c58520a06b00d40a08074a067068c0e350318e8a0c3a817c049043608740f2502d9e0e10bc7884f2183fe07f412f4f199ac210ac6b14f139e263c842148f189e2710bc21a8f1283530a2c1af81a9045940ae21e843f092940a63b8821f0d0d409e36a845d0d0d3b0e0f581f11d8540960f781f51d85043e078810ea04703c40a0810ea043086c358901f88c21a1a80ec54d0e61406e21f84b90a11406637f850aa02f012c2218074a02b1e7477250138be640463b68730a01f0954803500da00e0284358825ea0170d540ae500981b20652803c033013d1f9e46387e6906b05140ce4819918a20d23efc819119a1f7a3bec763102e207c3da87b1119221e42ba85770e1a196c3be5005876e02bc0c850038e3615e2800c21f04ca097c1b3807d01b602823d7c1af071a1eba45cc44d00e9196632c877d11921ed440b88b9068e199438e46598cb2197438e83471fff22ec461881a9fa303bc08a48418eca0eec66d8fd50f2d1ebe1f7873b012617b4300888f0f5e1fdc4208fd10cce11e27fec0690add3fee28785610a753fe636e84da9fef236440b4ff191b221fa283c7ad11b51406280806d0a0d11de26f845508ed3fbe39785989f3b3e742cc4fed89be179a7d2c2a31f493f4634e8fd09f8717b439e86971f853f8e16983129f8b21c428883ef0f6a21542934fc18ac2178a7dfc5f10c193ede3b784610b2d3e9e3b286c508b21e3c38985729f471dbc7db4d138ed61ab4230878b0e42165a66dc765077605441bd82170695323e1c681af021239a2416c8e307ae1ece3d9882c96d3055c1a745319a26323c7f18d110e821dac298878b1fe23fca298cd13191e3f8c688876b0b761d94298887310f21eb43d888db103e336c1b88c151f7e0b643ca86c71f463f145b44cdb8eca06641da8ef70f263e8c38a8fed182914c66898c8f1fc634443a0876b0b761d947e0850d0e261c6c2988199076a355c3c988db0f5a20647f68c1517770b6439845318e2614347f18d110ed616ec3b28371182a3efc3c988d711c21ed43d8887f0fc20e0c1c385e517762bcc2af82d3043e0d9c0a6818f023214c466d85570b023e9c6764fc19a26323c7f18d110b761d947e08371182a0e1c7f78af29feb3eac43f4fc19a26323c2dd876503323c047e08c1502a23ab42ba858119d93f066478d131fc634441da8ef70e821dac2dd8fa311ae1ed44128ff49f471d947d18fc09feb3c0477b8d571a261d941eb83bf16d20a8c16c8af30e62087c2be8367029a15d46764ff383323bfa7f8c6af070e2bca7f7c7410ed6087c0cc838317760b4c1b3814d0aea33b42c085851ad61cc27f6c15106913f8e7f18c151fb30eec1bf8fd89fd71dec32e83469fd306f403a4fe78ede145c2e884670b213f963b785170ba2119c2cc4fe38b761d947df8fe31fca23243da88d70f2a1b1c7e04fe58eca0e2c3bc8737197d3f8639c869b1fc13f8e3b28fc9044a087c5b48af30d8e1e5446b87b511923ea27f0c38f0eed3f263b882d906c13efe3b88fc8991f344c1da836b1a2616ec647876b0ede1dc46888ced182a055c7e74c8f9a261d947df8c15191e1ed441288c91fc234441b587790ef61ce434d8bbb072a2bca7f0c39903322bcc7d282a316d20efc7efc7871e19323e46b88711a263efc60a85bb0eca1e4c3ca82d90e261d3c33086c50d8e336c6478b69044a0efc1b4814d0af633b428b84670ba216447eec7870f513efe1b58fbf1fb234427edc7651fb53f3e3b28fce9fb71e4c3ca87090cae1dda7ddc3490e1e3eea7ecc5bb1faf1d940a88fcf9f9e1ed446487790e121c3c3c983491fab236c7e9c8cd10313f3e3b2881711ae0d2438a87929f7f1d947df88171032207c3da87ad0f6221fc3ef88db10f23f3a7e8c09304753f3e2dd87650f261e54389874f0cc21b1466d8c8f02a215ec0c78ced0232145c2e885571f9b157c2f24fcb859e0d1a7e4c3a9077a2da47e3c2d91f8b08941b04fc3835e18027e0c3bf16d13efe0a8836b06960d2410b82cf15e60e6c5dd4fbd89be178a7ddc34b0cba1dda7dcc76510e221cc3da87ad1192236c3ba86570f1d3ede23385170b31229e46688a69f6b1d9c28885729f670f7c21e874307f93ec63b3815706953ebe15186c707660f4c3c88fad904a3eae46c88d69f531a6c1c9877a9f4f144465f4fa5870e0f5a7d1c6c707661e527d0c5970e5e0d9a7cfc5971f3b147428f8028833717cc36b81e30c6506660cc806903353e6e1f284249f3316c422a840909593e5e034806f0595) (q (ReplayFast.packedGroup 6 0x146c01451d58cfe19f40469080a3a712d428151d18d7e187a8e7c0d7096e472a8e6c3e5083d472e04380baa39308941df829aa38f01140248298a32317cc0f19190a38b1a5c0d78236a38716ec2e38ce691af1b3c2f9864511ad4706361874d0f2d46fe2fb867f039209828dec45509be12c28d7c33d235d46ce09291b2a3773c5c2fd8ecca2970084234914aa373051c0cf51b78d9e46d622e84d6a36715b42ad51b1a2920cc4194911f024a46be19d80749d9f3b3c73282e91de546b602e8019039146ae7088dcf02d2381a8d4ceb91d3205e471251a7802a005c0af51a58d26468e39a91a1843243f61dc91a0919743f446551a18d8e3dd63b18f74a33f1cd434987778ec61dda8cec5f32321204640887f9916a1fe28cdc4591f6946666938d19232f05a46a351958d2646228c9c035006e1d147f14fcb9d5239540b48de08ef31d8c3bc4e5384323f2a6efcea71bbe05a472951918c8a458a8c7c23f0d0d46360e782a104ed413e28985bf0ae93dd63bb8817a09e205a7b8cf711ee9212645a8848a3170ecc1d7891e9ee317ec7b85189876a42b28c3c5bf0f1d46166f281691d5937a601a8033007239746f481691d61460e46a91818f660f4a856c763215a1dda8bfc5430e6145f60e78296a2f306bc8bc4891912222d4408517b806600dc15b821b04c145e639e85ed0d2e0a8c10a83810bfe08dc44788c30fed45de4b4916f8e8a45ba44bc2a3112d45d6400881ca2e738641748e06a2e30e841324fff9ffe1c728b7c035006e0b448b747fd91b21ff28b7c339062145b60d78d76a2d707a46c5514da29a01528b4c6d1044a0efc14f516780c201941605165806a00dc08483a71cd1458e365862ca2c33fdc4124897842a09da306c5f10c19211e44b88c3108d457e16c83288c1b1d0c324860ca2bb0ce41d3515b916a22428acc76d0ee20a141e347bb91821eec02a44f189e244ce8998054a26f015489b81b0a2af0c5419651558e6a1a4c2f68311061e06b41b585ff0eee34de44788c3119d0a0614081e49a3b35b46a48d1d0aa605e469b515390d21f3646287cca28705148a15151894a453e29b89c48f97231c3e5514d8f861ee28a5c42109b5452602380490661451e1c18387151122ee46188bb0e392036466880c8f8f23143e3453b8ea214ec82e861c8f87231c3e15145878e0ca28a1c0df00e945060238049065944fe1be837911d544f60708074a2771dbc2d04a1f943e287403a5139945628b403a51378fce1ee289ac05509e644ce3dd88c1109d44c615f80748fd323043f4512f948e292403a512d81ae01d2895cfad07a544a60a4807482c71dbc3b8816182c600740b05127856e4496368829aa2473ed439b865b0ee944861a58ff10af5447e198832901ee04ec094511d8ede165433c879ea2370874014511987163bfa88bc2e105be42527f8c821105e21ea438cff110e11e563b385ad0f29218e461886290972224425511581c601d2889c82f1041226645a88988f2b0ebc3ca48d7883618aa40bc8d7102e1e463b287910e2a0d1a888c3bb221f0dfc7e7510d91021792885cff71191442637382a1052d400e3b483ad02ae43ec1a486672005441e28985a90ae544163b481570b5e15da881c0e30a1601cc16550fb875a3ec23dac8710f6a43ea880c72d0d0d43fe8408686a0e31a4483850fd919a2202862d0c5119543ee43f85e6a11b1dc41e186db0d0e1634236846b211a0da282fc5ef20bd43e63a686bf0f1d43de0f18298a1eb035405d508d85be4232879c67d0e56165a878c4090c39420e29e9082a1df18dc37350ed89ea1352875c38905460f5a874c7711f3e0d9c7d082df05c2426a3dec7bd00a93e7e3b88685045208ac7cf50e78d72433a872d0570f1d22a635c878e8cd322a433450e38d4a438623390b2a1bf1d8c3a78792a12f1dc439782df05c2425c2cc50dd8a3a00a286dc7710b261cbc1b447ad8f5a232a86cc4e10dd1415e3b388d711b61ed43d688c910e6415c32d877aa0ef1d9c22b869920ed435e1128686a1ab425434350cf8ece14f48679082a1a71dc41e186db0f3d434641283d6a19f21c43c787b50e1223243ba50cd91b221c2841c7670aee15d433090829fdf1dc40ad846d1fde4322865c7650f2943263b8822b02b60d9a863c06d00e2065a862c7ad1102179a861c41b033543063628794a17f1d8c34d838905461dec85ec3d72177232c4668826908b3fc442248878d9e40a229ec76311ae236c3da87ad119221cc29e47b18f62221a7e3c7711f8d42e60cc8f0e8a7b15dc2ba865b0e1a1dd2163c5610a790b0e163806b058542de3b883c10f3d42d634c90aea1671b3c34350b188d2119401450af8eca1dd4856d06921571d943a686bf0f2118862f78620a15317cc36a841b0c65429e22e9078a14b080c0fe860ea14717cc2fb81e4914b1ed4452866890f31ec443c50a18b861d9484f877511921ed443888d71f4d427e2e184590d8a1d94384870d0f1e141c2b9509d919a21ca84dc46d212d42660458159212f11ac014509588c6117c01445078a0e21ca849c02502bd424604583e901fe00a2847c3990d5e097a846c2e10051422e14082c8a1130aac37350878c6e187a842d06311b9420e389878ea10317d42fb8028a0ff2344421c8b5108541f646588cd115d41ee7d588aca0c31a4483086e70ffa) (ReplayFast.packedGroup 6 0x70c932c6ab0c29498e35483fca4c31cdc8f7905121e1497e1cb878aa4bb0dbc10b834aa4b71b7434352598e9e158492bc79324ab3fd42f25253843e0d82928c2d30e61493e39b8561249b1de4925c8cb0bc944ce89984eea4931a4c39a8774a48f0ed42ba887b10f243343f188e110fe064487c90cb0bce02a429886b509ba106c26a5245810a0302921c21f207d490603f9006a47f06dc12f522f8a2248ba91ec8d324771f640ba5239883613423acc6d50e42106c31587590aa948ce39b874f0ac248cc2f2523787c60fe291ac69b07121dda7dccfb90ae6196c330877520d21e3a917c73720163ee42b988db245d20be417884ea467220443f87ad1f561dd432b878ea4633eac2b9922f8cc21e3a916c635080618aa915c8790ae948a60848172a44f41a43bb5225834e0712911c109072214b43bb885d11a548861ef841ca3a347bc26f91d111a5487e3bb910b069147a60a891e8a43b0e443bb482387e2208c02a43f78d520fdc7df51fd8d4e47f28a5c3ef2295486e04180b8a433009420f5217843e0d9a886c5611137402c886486788b2144c44a889b213a212c433857b096605e429f52158282044a909c22506c148469028576a41f0eec4108872a41b020c060520ba082044a890c6952241452e8a590f0a413070c186520791b642748785205a0a21dda901c69b0eed47ce0a991f2a01742743d6900aa403047c8ffc7cd0f6d47f63a38fbea3f7020c87a51f9810602ea8fbc0f702b947d622b88b4a3e715d48f8c8710bc947be34c8774a3db41443bc48cd89be23328f4c21923d147ae34c91c120a21dd28f4c37f0eee479e885834aa3cb035c05f51d381c2065a8e8c7b10bc5470628991bf88ae15ca8b2c20d0ca9455622c8572a297149c42c8874a287034c03a51238a2e1642890c3ef0bf9447e06a80be801702ac00544d38cf2134a883c3df0841002e00587b6a1e3115c7da508d8ec64552832c2e322c94186112908ca0b31da489050018ee2400232cc7630cb13fae3b18feaa09f01148f2504b8be246fa81bc015229514ee2f7853aa01b452488f500b8ec6448a7ddc2a520c13e763b78f9c9f5f00cc8064fa98ec63eea7d3c7651f5d3e863a890f09f331b1c82c4e538ee23e825b4c5c31f4d23663b48b68919b1b047cc47ab8eca1eaa463c47b23a523162f791d091871d948e048c18ed2394a140c049050122fe1059142917b1d9482748b58ece441a459c7631f5122ae023904a91471abc83248a18a8240da449c07d20150d2e3b4834a8bfb17b42fe461d8bde18720d9c02f036506c601781b087e700c41f943f180620fc204ac02b0129047e01f811e821700b408540b1807a02c20ebc04103ad076602081d883ab01040ea41b5805e06d2206c0430819103e021840e8817010c2054411808610423c9c7650f25187e2f7861e8faf23343eb4857919a215a446c8cd1119222646c889290bf236442f47dd91b21f7241dc8ab107520e646088a08fdf23043f747cf91821f3a417c8c11071204e41788128ff720bc3fd47e3905e1f8a3edc82f0fb5219e444886690bb222442e47e191121f823ecc8890fb119a645a8668911f22d4459480f9186203a42cc8c310b120ce461888e9047208c41948539046214a41fc823107d21f643e88a2900f21f440347f190fa1fc23f5c87d0fd520c646388308017231400547ed918a1fb238ec8bf0e391f0645e871c80ab1f0402a47bf8f7e01523dcc7b900a91ede3db80549043208441788e30f2d421e35b85ef210d21ce2e383bb02ae0d2438d87650696199c38a86630f2e236c46688730af543063b290c0868f1da41a3434f8ed20d3a1a4c76906910d363b4834c8eeb1d8c3ba477b8ec61dea3cbc7650f2d15de3b385768af71d9c2bd45738ece15ca2bac7670ae915e63b385788bff17b42ff46018bda18023d7c69d0f5d473602591cca39701148e550f5808a43d28b1c5f322c546de27a91b6a24f086c893409f81b6027a852c5f12149411e0259046a11f087c84750438ede410a81fc771207d40ce0fe9032835302240d45023806a408a087c035021d403e03e900e83cb01240f2442180961082212c04b0849107e025841e883b012c20e44238096108a7cdc04b1f351e7e3b6879e838f00dc0e345958ede16522c9c76f0b250da63b883688b331dbc2cc45918ede16422cbc76f0b2d344e2cd8d12814b00cc05240a1806602820d5c5f703550fae2fa83ea822b00d408a4111806a044205ec0450179030602280c08c6717cc3194fd1806a3f42094c047025102fe02280be8173011405c40bb808a02ea051c0330145029e01980a6822700d40894117806a045a307c5f10c1d184e2f886128c6317cc318462f8be618ba316c5f30c5918ae2f9862a838b00dc0e241cd806e07320e4c0370391072e01b81ca87f700e41fd43f980720fe21ffc03907fd0ff601c83fc880300e420043618ee20d821b1c77106c50d963b8836486cf1dc41b34fe18ec63f82308c5f10c2118562f886148f171dac3c551cf808a473a8d6c0372359183634f860ca2f71a948bd50f38ede43ca851c04921453ece01c8fb28f570ef42e691c080171eac00551e5817202148f1c0870d0d47862c08160a3bf477c15382ab14ed477e5b782a315ed477621085f507ce1cc28edc731020247528ecc67f045608a439891d78a32))) (q (ReplayFast.packedGroup 6 0x13d4351845d0d9e1b845d0852f220e12549a187a70eba1834383902522761a1a3f5c0c90fd61efa9a4c76f22b2176c26b502588ba185c29791070932036c18e820b0bea17dc210933f00e2109c9a484cb033a0c7c6b28d631aa2357c6b790251a9e34d468d8041006217ec09780c90f7e21f431f53498c2e14bc22e91070932036c26b807b269134fe69f85351b814d2614280b8a6871a8c27a845d0c2e2e84297910709321b3c9a493430eba09f4383534981b64d1e3ae8706a6871a8c27a845d0c2e2e84297910709321b3c3ae870704164d0a9a2d1d70aad488e39c922284f3086413c5339850a4ce48838499267701ec05c5107887a441a99cc20b009611748028417082a01d409d85570e421cbc395933926760ff424c534384820b029a0c2b7078d06c60d081b0a67f092c0e3533d9a660bac6c0533ba03a1a1c26b824126654ce602585f10c1e40743438731034a135c04291d697470ff424a4ba18096185c27a86a308ba401436783a906661e9c3d2875d0eae1c1c1508ba1174646bc20a8ce1266f42ac47193358f660f625d1c45d0d4613d4367806d01aa036c15d84d70932441c1ef8ba297430cf427a86cf0d461c1c105804b08ba40145d08417082a01d406a80db0576135c24c8ba38a9a0f1c99685f107f92e8619c861709ea1b3c351870705420ea4199933517461a4c5d0838523064a325d1d3370e6a42bc3ba8ba30722460a99bccd917421ce485753359f7e0fdc8835333850a0354160532f87120dcc1c28a7aa00b00e401984988fbf0edc10c90050fbe0d2a985cff50bcd0416082857d0b024c2c3c3877f0ee20b6499751018ee2089436e910106cd4cc6834928ca65f0d9c33f8730a65b1dc45dd5185a30a3962995c143022d4ca610f8364a4f3051c93c856ea64f1c8c1b352ff85b24bfa992c3b521814c8e1708366a64341a43bc531f8ac20424980c50f0a51450e8a1829a99db034c05f4a258daa228e0f08632820b04145128a2326021dc498587830f0e1dfc2ed85dd05b24bf494e91d907520efc0a68ced16ae236c47088e30fae1f843d9818f1f4a046456e88a3174e0e0c1eb81750542023c13148a385b21dc419c832d061a228c85181a30e6242440f2931d8daa1a1a98dc07d02bd4c46041815ea6171ea4980d31126164c0298cc1791c394c069809310a62f0424178530b8b024c2a98ac3b1262702bc70e53118b4215f42c0879d0ee20b6497083690cfe087c398930f8e8a0e9a986c4df1889217e16c832a858f158442f82c6a6171e1c9704ced99e6176c2ee83b521f2432c67686c70836066c5ab53098726480e39b9202a5c30b641e08362a56315842f252a78d2a4ac2941c2cf06da0d22923c4c50ab1483e1b88387153904162b88105248e167a082c10502a64a0c97085770aea1984389851117da0dc49075247a54e15c492387a10bb5491e43c88e110f6444c08281530ae24c243c685dd08ba491c606837110e54c2695381990ae204140b081530f0e3ab43d0837118394c0e03482c8a5ff0efc8a9c22506d12136084852c820b4c0c2b885dd0bb64a9c3c3877f02091f3e3de92fe820b14bc2b8859f08de117408292e1076a054c2bb85750cc2144428a90cb196623843f087b1031e179c2f2812f023e10dc8a98566820b1dac43d8879219a1f6c3f187b311c221fc3e7815302091f3e16c8a33146a341c97e83b521960efc3638b5c820b0b64250852f248e179c2f28a5914b6331c21b856525fa0ea41df8191031e2dc40648fa5015a13bc427884d0f9e1f0c08f8095020a05c2923c3b50f261c4c9235307998e48a45e0530581fe1484010815ea6074a9c2b8930187820b643b587870efe0d841b1867f04561cc407f815ea5ff21b42b352fda3b20d8297dc74f0f254be60f18330a5ef0ed497452f58d321dea979c0f70251217e2f2885f10fd4bc638986610ae54bbe1d890bea5db058475752eb86724b32974c8e111a64b9e86587930cae4b9638487749f53055c1d68fa8a1f7086487d52e397c2137c5e84fa986e63ea296cc87b10f2444c47092d8a5c34ad466352df8daa106c31552dd835e1cf42ff52db82ae4b661dd90cb25af1e4c3318715069d4b561de92cea5a71c543cb52d186f22302967c6c721954b361689030a597106c0cd8b6ea5931cdc3bc52c785b60792962c65d0eed4b0e168833906194b0610d8262a57f086c14d52bd8e961cc295dc21b0d0d0d360ab834ca573137424c52a78ae21682941d2a7250615d295bc6930d362bb295ac153256714442ba52b187de1802957c1c306252e2e5c584df17214ab616991d9207d4aae10282c8a553116436484b2a54f15d42bb851108b2319a952c3590e614a8e8588686a4131d2c90452a18eea41a43c9529f90ae236a94ed1d906cd48e636a9238a5371d2c7df529980f600a290ec73924394a5e34d8393046d4a560e1860ea52714f43c9529184560d92947c6350c594a361c8928b8e721de2944c0af0d9209e2943c1cf04f50b1e28782c6a507175c94152858d0a098a941c5130a22327a940c77d069149fe3f1887a96fb2df45df837718352df61c8837f16f949f60378196a1ff056c0ac835f21fd49ee03683faa4f301b40ce527780d2142a93ac151069149ce169830ea4e33c047878ebb24df0d540b0526d84ae1a1a935c5bb1fd949a63e587b8a4cf) (q (ReplayFast.packedGroup 6 0x1cb48a05443806a510aa27d44f00c2018c0cf8d66a89f1abc1cd944ea8c3050408b545f888a0374243850aa8bb17c42f98cbd198e18dc661545191b63f4c1a454458be217cc02f805d0ca950f6a22943ca89f513c6b3943d8e3e50f4a28819f28b751043b054598332359aa2bc5f10bea514aa2ac5f10bea353c2fd8d5f28a7111c1fe5451a87a46e2a27cd67288b51140a28061033d4e4e06e9392a89b037428141498e5a17cc2fb806f0292512e0f2832ca89317342e78c6ca88f081c0e44dc79aaa353c1748d269a8b36e46e385371a895116a1e8834a88703c403e9080a88317c42f9943f80e201bc32a543d80d6037c06c904aa87721ec8898348a87311642bb543782a24a0aa1ac1991add50ce0718508a8631d1c3c55161a2c20f5a94ac74b252920be21b85e10946102c41784eca85f1aac7df542d87be0ff2a15c46709ad50a62a88730a84f068c0e2542581b6401aa11c1c9062a0824316542185be08a41b0541f8c2a08247df4b2589ce138c592541d8d620992a0dc0db01c61262a0cc7570e61505e7138e9b030a3c3a37ec6fd0de61a1aa0ac685045243742c850978e5e425aa09c685045208ac7ce541181be46e2a07c3b521554c962e79324a81b11842c8540b870a4b22a04d2270f1d3e862f78fa0a80f401c24d5405830a386aa01c13902515006397857d0b163e7c1b453ff8eea41448aa53fd8f5a4dfa9fdd23520fa42229fcc3c106d14fde271868d218a1dd29fac5d30f3d4fce76f8f09079a3bb29f8c6d90f3d4fbe44488c8a7db234444786e4a7d7066479250978b3211b484b4fa38ba61b647d1835d0f3d4fa628b8554a7cf06dc9df51878e9e461a9f2c58b21d14f8e840932ca7c30ed486550278be6409a9efcfab21f14f7688988e320e54f6e31b86b721114f663d893d78b5e17929ead0730cc60d1a9e9c3a91f9142263489088a7a3456c43b53cf8c861d829e6c87911a61dea9e5d0510ae914ee204853aa79345841e953c78eda4dd29e2c217068d4f0e31a82a10dcd4ebe9d788dea7830ed44169072a77f0b4c7f1830d028204429dec68d27770e2c3bd488d911a22ba9dcc14723a54ede7d59072a76b099c13181b7044200a29d9c37f0ef54ec631b85fca75f223c37353ad82320caa9d5c33920794ea639c83790eed4e9e0a1856ea52b1aac94a52ad8ee24ab29d2c7370ee914c62988cfea747140428580d709b5048e011801d02464d1207cc0fb01f21cc29d0c07b01a2401c050935701724e7e22e86dd270d4e7636b8296832b034c0ca47f38fda1eda24fc66b0cf2126224bc49f0ce2125a241c49309061a1a208c2df04520d9a0ebc61b03ae104441f87f28fdb1fb40ea826901714e6e01580cd0f6d1bde339868509351bb637b86ed0d0d1f4e3a5861489b320fc3e944d389a613629ccc6d30f3d4e5e3df880705614e2e2dc938aa72b038c28553938916142a9c8c0dd0a114e3e039806f0add4e36788850aa60701bc981538b8b6a2cca8dac6d923694e26335867909354e1e35892baa70b01cc035850887e718dc1f9538381de044293ec0df24fa0b229c0c0e30a1201cc164537f8d1a48729bec2d106514dee36b81e30c594de61ed86e7111e20a29afc6710d0a097a816c6af0e921e2a788c47d091a1a1a783c4271e0e3c448168439086a3c2478283df26bd4dde07e8730a6eb0b443985373834e0722303c60703914dc63a1860ea6df14bc2b7536d81e204429b5c31b0e614da63c38ef69e0f3c1c3ad8f0aa6cf18241fe4f0788663c142168f0707be10dc784842726bf4d7c1fc536580fa02829b1c08902bd441e1ef91070c860ff29b0c6ab0d0e0914307535f890a3c329aec2dd00514d6e37f8508a6b301dc05846058c0a0ff29abc07b01a202ea3c8cfab1fee1e429aac827104a3f4c7d58790a6a71cb419653518ed24d3c334881d11be1e429a7c7110e324d3683993499faa0d1a99cc07f01ba0282802c20503913ffe858931c9b13081c0e34d8781be20d2003c7bd00aa1f4441f811f000e102a004c6cf09ea1a8c00493469af302d41e34d258a2e155a68fca970712303a5d0cfff1181227669b85fc90a31c541a340098d9e13d422e885109ae1a8c004902490a3002435184f50d9e1d74383902509ea1b3c351875d0e0e1e74004845d200a13540258757113a21443b89349078e105415d91ae90a3012c105845d0d0e09f44288317203a477244ec31d22c52146036843d0582090424c4839818e3b7a206c0c91c2d00263ae8ba109ea1a8c36786e100121c1a026c6c704323dd2004c5f10bea1174004889d0942117418e8009081a349410585f10bee11bc06d933f10a220d46b78041087607bc31e8839109e358c277804f009a35e2428cd711b0e362c68f81f5086e032431e84ef10fa21426bcd1330192346a692c20b0be217dc2378dbb1b1237240f784391a4a0324277884f0fde35e499f8d7d227706840ec4d798be217d444ec499087a0ff2206c7250be6117426580d52671002618e820b0cfe1cb422e900509421354268804501aa0a14999879d078e486c1b38249106a46bc2138d6f1aa207bc31e889d10321fb40ec8009034210346bc4ba189ea1a8c22e86cf1742135489d875d0e0e0c7406a8835269735bc9a1cd510c36358289dc4f508ba1b3c5d084d50d464d1c812c0d5050a45648274ba18c2e) (ReplayFast.packedGroup 6 0x22e610688b8aad7022c0448686aad3038428555678c4612ec20f556585aa00a2ab1c6cf08ba55863518686aabf0b3ca5d947b05e155767ce955b82b200a2aacc69908ae11d289ec139227949463b89250aaaf0b5416b90b0aaab1a8c22e91b72aa752b4aa8c0d5209d553e22a8474aa9b0aac91a954ba0fa1ba2aa4c2a70dcd551e2fa85f30e56155414ec43f083d0a5614e867b052955162f786b71149550e321937aa8631a9ca18554191c6432aa9fc5950b2e145c2ef5527aa4e1252a9ec1b90355498e931849aaa7742047d983df0e620b7c0145535aa6a06429d8c68b276154e64548ff50bd154de28b85d30b2154d63f088e0aa670084012851d02ba165aa98c723065554be06c952d80fa401aa95c68d275154a604d82210119549e3589007092d54963658706aa4706bc79b486d8aa604a22b4c7bd10da15a2a90c3f929ee0f8426841d7817602e4250826903ad547e16e8100aa3b1074a678420a6ef03fc9bb551b8d52183aa8cc2450d0d53c61ee94f08fa31f4408f41d583420752a8bc01d0175545678880a0aa27005c0078143089601d2a88c44100e9543e21f84bd083954360cc8edaa94f0374a53550b8eaa03e2a84c1472011541e27f83faaa0b12f405d425d84ba19cc13344d9823e1364207550385ba1cc2a80c01d200d53fe2c085a0a9fb11241fe54fb88861082a17c1c5285e0722a7cc48f01414af616892bca9ef0f7c21e83f8a9eb111c2b754f38bae4fc2a78c42b081553be07c8128a9db0c9439854eb80f6034405054e981de04a2a73c3170e61539603e8faea9c703c47fe54e18e8a0b4c81c54df801e005c03a54dd801a005403a54d5a9aa0442182d04102210bde18282f70e61536e07c944ea9b30f841fd54d78226535681d9040a9a7123c1fc482380860f744115019889a4062a68cf9704364c0aa67c6d50c5953361809214a99701fc0408686a9931524a6054c7889604f42a4856ea6cf11249b3542783fa509aa62c2510585530e24486f9106d530609e92f2a97f034480354bd8066036403a44b7896e130c34348378896142a1f8c42907ba102c1f88831106d52ee1b683ab118152e62eb90d2a05b0e6c81644cd87c60ffa263c4c7099a1a1aa56c27f05121a1aa50c2310129513e09e8549025107663f881d8a87b01b403583fd275f009c0e453378a9e03ec09450178992472a800c02101793ff60a181109e43132c20e4dc380da3ff241dc1e5003e02e2001c83b0f7a000c20548b981c622e2183c30728c1368e3a48747039135d612f826501b60282696c67f0be217dc3f580a100d6036c0e4825e9a533c84140832a976f0ce4a304bb5822a044418181430ec12eae04190808fd719fc3f54b79850a0a0c194495f808a016414f82c8905f34a46ba8da305d634b20dac6af0e3e513c3d3867f0e5a06d441794a1295a0c3a417c67f296e50f23f5c265296a098a0dac6af0e3e513c33f878b0be217d44178265036a52746af41b5905e353c117944f0d5e1c7c33f94b70f4e097c13280db0fd635bc15087a10f1617ec0da83390666355c4af82eb28c2349a4afc67f0e5a17c42f98bb517720dc45bc836107524cda0dacd6f086a353c2fd81f5005e19fc1328d57296e1cb42f8871f045e3554186876105ca4cac5db895f175606d469383710fce04c45bc87b9200213ac6e147eb9a9e00bc6ab85f10be617dc3ae91650eb6510410690171aaa109c2268d650592358417281f31ac604d402183c91ab60a041428d511a361fac0d8482f905e092c6a9944f1aae362c1e78d54a2d71b8c6b14dc38916358a6c5c33928f920bea2786af0cfe098ca5a83390d5e19fca278263054234646ab871f0f421e9c33e872b0e5a17c42f9830f1b1635943b0863522ca110c224844d1ac2357c6b1849907ba11cc066882f1b5e046429b8559188631246208c450d6e4ebc87c4d8b8286362a6d7d3831a6936066d78db10862370a6b8cd7122d6360299dc0d1267552de01b803304c952c633f872d0be217dc38f826304be510ca5854b58be217dc80254b382220c3a6c5c11101e2362aa57d4af061d52c618781c8a95f0cac9c1c137270552b6a55813f208a098a697c13f033d34a6a568d2f05ca34a2a56c2e705d235daa55c13f201152a66aa8d57079e354aa53c48b014152962f885f5293935c60fa81ef1ae136be21c84351b5d44de0d09136a94705049b654a1828a067c06f80d904c5527e00e8110a93b123c1ff549b81aa526614282c8a92f355ca4acd27292705bc68c5491863a4afaa47c01500b20282630c72b0aaa19d433e84d11a4e358c6b08d6528de31846b5548d860651f2a45c07b017952269ab8298a90f16042cf4da19aae34646c5c16d1a8d360e6c18da103d6362a6c1c1f903de360aa33c44128cd36f66b28d6b0bc2358a6cecdbd0dc63672630c4a30a663182a42c13f022d520e1a481730fb2207a417c533105d52060788114a75f1a2c9d7547f888a51aaa3ec5f10bee511aa3dcff7101551e62fd8d5ea8ef010c01f8d3c89731cac2f985f50ab2155c25c841ea8eb1cb42f985f703ca0f1419554738be217dca38c209039151be6af85251ac951b62d485130ae951ae2f885f507f951a6030806b01ba038c825487d90fa1efaa33c5f30bea151c210546584e24e5aa27c787289d518e242844507f5513e3d3944ea283)))) (q (q (ReplayFast.packedGroup 6 0x57e61f48520a1b7436c3428594abef04245e055f5854e29e2af9c72f06b2165a86ec77106d21cc49bb815b21b943d614b90f5053d57c601080baabdf0b7cad48368abdb077414c55eba83e01cc22495eaa14b42940f255eb838a183aaf4cfc90cf61e7a433c497093600e484a46218d8210244338620abcf008429055e5853e578e06a82caabc321ec3ed8172abbf504c84b8368a83f1854a0f81c4abbb226431055db85b24bfc28b815b0a3a40340ee8028abb317142ba50df876a173486f55d78d461b3c22e91b709a252fca168498abab0ed42e390caaba756a46c455d180fa0292ae7d089296722944564d8985a652cc0788fe31b120c3aa59c2d3277e071c0378207296546363658707231a458a91fc21d247d57360f195af06620ca401295cb827604a29e1c6d7052e4f0c31655c98c6a1b9aae3c225207d571611181dd0355570e34987350bfd426e230859485af1cbc16b909b0b31540e35e9502ab8311b401455bf8a3a11ac2c855bd8d621272addc46120f156e60db81aaa107171c0a99082ab6f56a420855b587020a8c10a91c4a2131b5c9bd81e30c6a4422acac8c90cc65652ad9c21f1f9156c610d86a50d0d41662e3815721961e4c33186610e264162ad7c19b26f6110c20e50ef854e43baad6cfe120d24b52443c6a508ce221aa9ac6c70b9e02bca9a8796ab570b641b350058d6250748028262ab53007c011815eab4f1b1c153882d2195484622b9210ab4b1a543458c369bef024c1c68df6ab470e3c10a82a51fc24714ac3c7fb11a9489e9139072aacb171c654510ba752442c96853c5859e0dd49e2538d81ba4e327ffc5f31ffd000601f8000a53b1dc494e52fd8ee24bf287fc77121fd208e3409564885310a4411495f80ba257aa0ac22b282952c633694b0a6c317c49b048678b8a219a92cc5b324b147663b891d8a3bb012c8ee554d80d24db2aa4c68d2a99540e3469548a9c31dc4a7053f7a146540a696c66d1a59048e0318122a7cb16e49fb534f8afa4f9232fc65f269d44362d4910ca2971cec8a5504b8cda412a7ddc6bd1f7503b609780ec890f1114243513d808e44f2a50c0cb29414af62f892bcaa6711aca9951078892441a082c5a7020955ee06d9586aacf0824abd55298886559a303c2090c0d53a62319528826f04dca7454d3888e534a0d8c1e9036151a633694688fd719b43f54149827a0522ac6c33926f93e863608fa08c0b11243025359818a4d6299fc205267d20e60648838881b033c20652b78d1a4ada462c74d11890a060ff828091430f8c45054bf80f652faa16c43d2859522e068948aa4cf1d2c9335221887a4882823c43d208d40ce01b9032aacb4ddc0458166a7930db415393c8a7bb0f047e453d385ae559203fc07f19661a3465a87a100fe32cc3458caf0d1a32d43a38691158e4f745f4839927a60e0c5cb82d3252a070c3ae830ca7a732dc9e9807f19661a3465a868f186256342cd85c719454f4e32b8cb700fe32cc3488ac727ba2fa410f868d196a0e649e9868b195e1d1cad1907311b642743478c312b1a166c65185f10cb615cc286932cab4701fc659868b195e1a3465a8691158e4f745f48cb707321a3c618958d0b36328c3a6874f1962326c32192df033217742e38f00a7bb01fc659868d196a1a3c618958d0b36328c32d86570cba0dc40aa95a3196e0ebc9ee834b0e26207c43c8578ab4701fc659868d2b431e8465a558d80fe32cc3468cb52b1a1e8465b559fa70e1204130558d80fe32cc3468cb50d222b1c8168b970d1632bca18839917d20b3c1b586570cba0ebcac6958ea7930eac9e494baab3b0adc960559ba226566646a8778ab2b3fdc1a3407f80fe562e3d28cb6a0d705542bb5057ab1232ba03fc07f0716564a03fd5950cae197482b8be900fe41ac38a82cf27ba2e5c651958b196a166c816558b875e197432b906b0e1e1e444648778a0d70ebcac7874d196246445a1958b2b2501fe82b8be9075e30c434a8caf00fe2e5c167958f0e9a32c4325c6490c1a1b2c133d4f70c5501fe6188699196a1a54657874720ae2fa41d795950d1240b41cd92950386499c320864b0e02099c1fc8cb104be01fca7c80250e9a01a4ac78111059a0c4a82bd05718621a64ac95057ab2a087c3b886570f4e32d43498caf0be2558c6328649252a2e5c39c90571946118483586d10d962d0c65883b30e9a4c8483955978f5a1de282bc5c3251a415c46490cd16d15656563869b2b271e9c65a53dd875e05549ee834aab23141c3cb558f8cae19749a6558b8d8e0ecc10c83730f2223248cf8caf2b161c54ac6c74d0e9e0d1c6588c9b2226190c96f88e318ca173c865558b86e60ecc36382190f2223248cf8caf20e6236c7e994bb068e2e5c3878777246a1a345638cb32b13192494a5129841644a2ac3c20504960b2aaafc2050389047e0a0811eaa370fe4a8d83fc8fa30374053430786da557a08fc307060903b629b800781da047a001c6dd24350006003800300021f42ac2c07300da0b22ac1c03f025e1eea94dc1c52536071a0d9c1a10365560636782c8aaff1b3c383867109ad55f636e84d4aaf718240e455798d4a1c1aabbc111022e0074a6f81bd200d55d606d952caae7035490d557181ba122c9b255138286544c088556f8cd619ec12f556d87c20fe2243c03901ba121c03a801b07f5) (q (ReplayFast.packedGroup 6 0xdc41c18b76aec31b1c8395691a1e65a442cb570b89ea5c2cb9c57558d8e5d52bafd3b711915d7608480af1c0d4f563b786d120411c763c38e6c8ccb141c8aa465f8cbe1c7445d911311ba4f5232fc6650cbd5d6e28392b2aeb31e1c7565757aeae173c2e38c78aeaf33a42e28c88aeab1b1459b559bab362302ba9c36d17615d4636890d6812b171c917407780ee031404a55b18da256c2ba7c37306de2b9aba6c76d0db6435aba5c7b32cb15d260ad815921015d1eab5968cae8b1db436d9020ae770544b9d47df82a21f7a8dbc4f5236d5bf6b7e8368ae870d6c343574187161de2b9fc3ad068d5cf616c90b707824524a00573b875a0d2ab48c51d0a3e5a4434357398d4613d4b32573789ea5cd622e8498ae670fbc604566b86e259aab98c51123e55cbe15582a714e55cb61cc95b2ae5706640b0972982a23ab2a86c3872a1947c62d591f12e2d5c661cb9718ae4f0c3408f8312acc355acb304ddb82de376a8f9c5af23e55c9616c83c12e470e6492955d3872e50c48168749072e0b4c3c586732ba5484e1e19212ae431b4c315571f8b5e4f5c0ab8881213a4aca95dc6af036a4aeab10c2a72c4110062238400ae3b223c44256cd87565b3445b571b854e1af4374561b807200dc30a4449ac361122b8cc3c32b8d21c69eb887121e15c5e2d5919aae2b18d496f57138b4e59ba8a5c51122955c4602c8028ae1f0dcc9645605ac0a3c2ab86d0f503ba4262b84c2250da20adc8e3917b0ede0efc97f829702b605640ee9081213256c2b75c461093508e634d92350546085411c88d096b72d6cb7590be9027204c46a51b788ba1b3c35184d1236e50b4b848498ae1752fc26a57098136027405c5707a9960292b82c15102e95c0e33e8730ae0310ec2b456ff82125ad2b7ec21f074d0b5e16a82d6adf74f4c39856f986e6054490f56f78c6a5bbab7ac4670b295bce9c193aaacb70e14b2d937ea787077c9e156f1a0660c42b77c74506721d821b2c36906ca0b4c1d356ed844a0da41b282df05c257cc33c846d08d643d40248028add70ec45ad56e98e86507ab73c7210ec15b96b708f0cadc705a46f753e382b2162c9f156e186aa3bfab6fc3ef2a9d5b76084896aadb71d1499656d98dba135ab6bcaf10c6e2bd2b6ac7230ec15b4e22a8668ada30544b4456cb8e6e5b2c3bc56cf8d1a1ddc46a87b32ce55b363d996c0ad975b1c46456c98c6a4deab63cff7219a0dcc80156c58092012c31956c38d0a0982b55d6ab12615b0615383d6ad7f0ec45ab56bd8b8a466ab5dc38b25912a1e58482a3150d5ae656e82a316ad49463a59250ad6f053497f528987624a22b5ac15302e5596e084965b11a55ace0d1832cad63068c0f256af854e5962b56c3c124855a2eb4588d4a453053491456ab8d561842b54c38b07a95a9e1e68f0cad4b00b4018852cad471aa430853f9843e0b649fc563785b258dab50c3a907ad5a7e1e095e8ad3b087c9ee569582a25a52b4dc371054e59aa9b3c3e326cd57660ab95d8ad331aec373569786da59aab4ac3ad25055a4e8208114ab8b0b6cae25691844e088c014568f89c2553ab46d37702b94b0e3a292c2aa8b5514456568b8f660f52b44c3ab04320d2a42ec5251e511f06293885d0f815a1e28b8730acd708641d5966aad0b15e4333834aad071b742338686ad0343347fb9002acff0ff424b567d83c60ca2b3dc1e3065959e61e78f0284731fe411c56778f660f6a6bac1c32cce00846ba528f87563d7a13bc801111e09dc37381cf251d56e616a95b8aceb1b4c316480d875a0b3c40655b9843a56e2b15c6710d0a0992acfc21b2c561ac410d85f124ce070cacf562b8be21aac933962b2ccd59ce15583d6abcf579c0b35671806e00cc12e566f8db60f143cf566b82a259aa224c7d30892183ab36c021004a0572b35c34b1fee2094b2c52bda4ce4a5495e966987c61122b33d267252a112622483f8accb117424d5663804a059ab30d37702cd4abe3a592aeacbf0f2c786501f8d46407ab2ec3951f8d596e3ec8172acb30ec41eb565781261a7411c565580de01a41605653815e17140c8565181b6028ab27ceaf1cb605a46f3564d9dca3aa40be8e88ac971a74334564984160b02b23c1b704c9591670d8e8d030e3c02b21c16f1dfd203639f810907062032b20ce251d32061c796563f843e0b4c1ca8366a4870e5492155d98a22576286cc6bb21b158f61e1822506c958eea09909706cd58e636c90b6ac6f0f041b4867b216d124624084910d0d454e1e19152ac3b0e0cb0e56358a22115c2bc5633a996028299ad33510f558c610f95aaac5f35d403e8264ac5b0fbc78b562b87c21a1ab14c0db014d589e3358679092958967e382c2aba7574c1b35623a5fe0b0ab10c6bd0dcd587e0848e72ac3b042472c561b837600a27e3c3bf1f8d58661c38edaabd7507caf583f8a127008484956179d5205b46f0560782a63ae2276c05510a613b2406c2f107aa203441355f5ac0e57d457c56158286044ab09c04b083200a2a91c3812a45080610081e4ac2319e42cc560f81ba54b2af1c2052bc558369c18310911b1a2c31b93db111a4b72444c8891159582e0e78297052a1b748fc5609827a04a29cec1e32739581e15582a316e1581677783cd1dc1580e045807d09355806afc8730abff14442bc55fda70640f2afdc0e30595) (ReplayFast.packedGroup 6 0xed486586b915352c760c68c170c0a23843d885e709ce2a6e3d38c14931f43c49e892a6931706343d08c168c0b063460b86050f423062302c5bb181506365f58c0b304a2f3c39b898f131660fc5fb838b2e82234446488d311aa223c8668fab0fba1ec43ec87b3256a300428b9843029a05cc0ba808f16f6041c2d385b90b762f7c60c94f307520f5c1ea81f7019618142f5855f0ac6155c3dd81190f4a1f240c68c1526b21a34b8d4605854253cc1d486d92cda053428b84610ede066426e942b09a202a40418415031a057408c85571536305435197370e0e51ac302937695370a9c15586e3163a2a6c3ad8d6f2e892dee5f58c0b0e6e5d0446987d9071660945e7983f17ee23247d590cd256a3004c21814d02e604245bd81750a2e23543d987b103321dcc4c7898b0bce17942b18565019a1d148998c190ba635ac9e351338f1a0ed499287a907ae0f5437081f72265610ec098fe530854ad62d792b4b0872f7c9928c18b0831b64268583f98162facc1ec5b50716493ac1dc6b92ba960965f597ff11924334c128c0121e216bc6055839810647dac1bc6b90b9a1d3c3c7583589a260ce2208420b06316d49584fed8b723fb2c12cbeb2ffe234c3d888c91f5611bc3b9838b30622f7c9928c19304a174c60585a5033216e4796582597d62fdcc128c0ab06311bc605877317d616947f38bf70b6a493ac17c4670baa1642c16c08302b955a68639568b0571eb48f7507da0fa5c6ac14c6b905560e1c9e058278b9e4302c12c4df0b623f02c11c5b330431d3c454581f8766569ac0ec4e30d1a178c4658774b03718d496e581984465a0ac0bc5ad245d60562d690cb2016236ac09c4612bd1604646f8849096544de0f49136b01f093caba558181aa5544ac080bea4d3111c01c804501aa44a2075c13301d649a2c06c0db05955a2eb45919ea62f0e0c98b580b88ba13d424a580985a61dc411283672ad6057ac03c0a52ba208ac1b35805803a01a4089525b844a496a2dec5130b7a4552c01c155287316aca1c424d8da2086c15b824d04c5600622b8668a0b30eec82c57518ee25d42bbcc76b2ef140863b79020abdf08a4af756838ede5a0a80fc76f203d048e02d8122af9f1d3cbe752518be24942953c73b254d5ffe39b91eeae6f1a8cb9b52bb8ed64aea890c73b22414b7634b92dc8fe701043f9553b809654ea0ebc1ef03ad553e34a954eab3f1b4415b959eaffb13d426857fb96de324c05785b91c4d5fe6353961aaa9f0fbcaa757f780d2140aaa7c4df2a9d47466468c590b724742bfac88f10955fce44085e290971aec27186e49007212c40157f184320d1a86cc68f21b15fbe1ef83faafdb0adc38357eb8d9e1352bf4c717237d5f9e27186e8afcb139c34786e8afc71ae437257e18d1e2acabefc76f0be61b5c81052a38d9e4a8abe8c25f04c606dc014978b00fa165ab69c6992da530a627184e718512e0e2738b82af931dacbe45207a40e1e5a332d7d10b861992beec46909ad5f6e36e92bea0b321cc7ea9058afb3086c36882b7052d5f5e3688298a4d349a40854fbd8b6e3ef2beac34307395f4e20d855cafa31b142e18796af9f1b142e48796acaf1b1cb2b579984360a6291dd23b103d0936a758298847b08f41268686acaf1b1459d462f8d9618ba3e0c5ed07de1f021c6c38d042a0a94b2b51e786fe5e640a891e6af9b16942c842c1843e0b023a5c69f08931d2c22457cbab1e489ab85c45d2e1543fe2c690feaf931b7495d57c78be65a1a67bccf707de314a320c6cb0c8218aa178c10906ee0bc2be2c6790531584eb098632aeb7171c0a9975b0f1d5f0e98481532f2d5efe33597beaf831a343ba57bfa7121274222850886270b4c18980f1277d5ef620b83eaabbb11842cd97670e4216429e1c02302b948b622a86e5245a12b2432d5dd10c9410e28b85992f7a410a410c22327850d3e410834eaf7b11842d257bb843257fabdcc5d327d1592ea40811505c20d8a956c769042e461e22a964a8a0f22f428391868e931d241cb92acaf6f55ac0b255d789ea575abdac59b1fcd5ece819832c912306bc96e889105e55c2e36784f52e1650b424a57678d5a5d9abd8c3bb27894d361dc86c704324d32bd7c51726595eb6ab5815caf5705441dd945120e54a1e08c8801250e0cb2bd4d3f50cf254daaffc6c908aa22927d8c1571f62207c889887911aa1ddc32d95feaf4f19ec13157a58d3e3efabd1c6a504c15e860ee8328ab8356fcae08590af3f077487a579d8d4a098a87ec37d042e1a6c87e579ba3ce1de2bccc37f0ef1566e1bc959aaf2f41449595795876e442abc9c0d301755e4695b8774af0f5e1c5c4578f8ba659ba9aec2db26b95e3606b921aaf171a14235846d296e00a2bc4c5170ede1e1c3c092a520855e1e5d784e1171d5e1605295d10102165abc1c76f0ba654dc821867d08da5a32224d61b08915e0617c8730abd3145c2e98598a7c70b6486492e107824f8caf4577f8b4a3f9abbec76f0a2e5de2bbdc037006a0c4abbcc74926e95dde36d93f4aeeb17549f8577387665d82bb8c3872ee1099e3658266aee30e2c57342678c82099c7df576f82ae171c96c857499971734665576d90f243c2bb5d72f15ca0a8c5ae574f87160dc46074d1fae9e347abb4c38b07062ec2bb3c59b0f155d9636784f50e0d197e3b2865eaec7))) (q (ReplayFast.packedGroup 6 0x1d04996513d8b76173c6424b91882a02ac5c8913ca16b011c025855c99f327d439b89b5216a292a5c8cb910b4e16ec2e78a33146a32147f2815902b6420492887590a6216ec2e78c851fca2ebc1c88739146a056c519815921025ebc3a1919519f11d663ac97aea4a31d14bd7513d815610545c8911b8b9a16ec6684b91998e1cdc5c8814d0716446c5e0810902e61f6cacc511b94b62e440ac8a5902b642043a297af1e0f337c2da8d069917145cb814b918ee6169c68390430b6a337a4ecc3ef2445105605584151839275616d8730882b16ec60640ab8b4e02ac60685b50b722fe45f089d5082e145c7f286d913262644b3784152856486c041806b26ba47dc2ab876f02ba1d7c3aa93f706591056b378b1f181a275420b84151fca05347f384670db2145c4c989910ede13744ec850b0b3612242428c1b03322fb4977873707162a74ba088d30f621f642f581730abe51bc2ab86872ad603dc88d49d99fce13dc3d085a493ab119c36c8fe509a2136cb37978c81570f040554107a1021dbc3a287310a3a4f9c01440abb13a627cbbb97a929e6628c2dc8b3913b6275c0558c930e921e1c0cc8b9107620e0c77b40abb13e53ccc5185b90a2e02ac924928d191649445c840abb146627cc4a94f30b725ddc59c920d3142234c3d898a3313e53cc2dc89d72f52145c2d3818b015613742809385090a17ac2af8c672f72155c21f9383227a396c2928f048157627cbbb94f3314616e459c80ab031623543d988d30fb262544ea89d92f520534c53846f18ce06647838f0907165aa427783d702e607dc42781070f75629e3b985a4b14b178478458a3b13e6254a799777241a32145ae80af314306641d88e1cb13f627c2dc85cb19a1627ec50989f0b6a31cac50c5a727e23212c4fc5a727e16276c4e8bf90b6a3032c4ed4f317c216e460653efa7de417ac4dd4ad209d54d61de9534b133028405386a5299554460259510b12f46a499b8596a4771abc3c5437b86f6024c91d925cb12b57a433c93f4a7d7140426f93eab127236c7e997b0adff0e0cb7f58918d8e3dd2993c6af0732087c993878ab11f0e0c72c510f87760544887434b91b61c3c1a5588d86aa0caa948c0b924364a42c45c6d909b562267fb9694b10f10fc21047978e9e17343cb586d8e1e1dda82fc75120bd5bee3a2876f0cfa11b4b7d57038ede5c0c2cc450f8a1e1d3c32f47198e9a1e5a38bc51d0a3e19c4c3647118b8a15da385c5d72cdd196638b870b0e221c6432c588591aa467a80cc0dd2031620e1b79672a693085c1be83af1eeb3dd4c41870f2691620e83987091ee949d61b89274ae7f085c1b7973eb1031a343bb568190f2238443d91132d0161fe10481c6b0fb0b7c1148368a76f532c04f50bb8d8e43ac85d88250e124edac3dd0cd1f5615dc2ba86610e261e5ac3cc2311a31417e360905eb0ef1cfc08482f2a6470454a409322b0eb1684786524d854e493290ec699243961ce0cc8e58a55f0e54b1f82d3255e528c90457cb80fa00a2b43c76f2d0d4a9e0d692a6ab2b211c259558fab1e5f2caca8776b0e30dc41c58c1eb0df1d1401b803506215c9e3a29726b0db11b42308448b0d73b8c3c38edab0d31a3cb8d586788c21482c32c88330615ff622e97fcb0c721fc2f25861878a5dd21a6c157069a1c6c2ba585f86be504ab45c38b2d1542ee91a90bb21d561762d7985b9e1a61663ce8f2cb0af5b9475c58558b5e3cb2c27c459309d2fae05796bd0b8a2faac29c443083d5676352959caf771da4bdd57398cd61342b85c6a32e72091cb8558518d264ffac23d8472241613e2e2984d82a615dac25c685092961262dc8c7eb08f34dcbff58458792467ac21c1f32b8548c68669230b07f105c26858258d721b1c5a45797a6f62d4aba5c5bb2d030ebc42855d98b764b52aebd0692195556634993a4a60315849804a2588365f4c91c8a25024e42c2969cfb510f24ba2428d0cb0f26198c42851b7878253ca8cdd6811191452e92488cf10b22344421851107de4984aac85e10a4d43c6902919a9ee33fc4aec498fa36e575a43bc7b1103d14b6287852c8cd3237c96a463d9ee23d12296c5610a4d11e63b286c508aa19a440e88df25a60d1a23ac4570a221a541f787650bda263c878914b10ee21d48ad88430cd22164890847908ea1afc29681f508720334099863c90cb04640e788650a7d487e1bf8151244e1c5490f570f82b6557283fc68b07de41fcbff40958e9a0252b47c6b921954ffe28893feacfb18dc7d051e9876e47a27e0c4e3274a232c7e0565391a61ec4c18507da0fa47ba8e0c5c1238141fe83f968eab2318dc89053e1af2e4e929e8d121275b34dc3bb52a98a224aa2962c4e32e354aa62d593fe86973f4c3d692c50695495e2ea8c16a49b5d2c46a51338da2407a60cc37320b1305e2338598982b1a349d24c0b88c21662600c37324992fde391967c97d721dc42492a8902f1b1c10c83b906fe205cb874bdf8b5e226a5e7c6a32ea12c762dd8b1c96f70dcc92592c8917b16fcac888bc95374eb40c7498b8762594a43ec8d1111e540a31ec87d0c791816605898b0c0a30524c5c18d0f4e305a302c98b1832181435c93e1153618140c68c1717d6236c470909d0f624ad4c1885e718022fdc271859b1fce2f7a58ec3b524ad2a6e5e7898b183218140c68c17163a) (q (ReplayFast.packedGroup 6 0x17c42f98d150e3e1d84171872b0e5a351c0a98cf52e06519c9958d611b8e186c18a8d508c3f343c0d78afa85df1d4430f4235877e0e72106d45d041a1d746c587a9036a0bbc0cc8d6f1a9e4fdc1558d5301b6346411a908d1aad5176106875d06761ea40da82ef059620d46a982ab27ee35ba6c8cd2b0a4a36421bac2032145083638f83750be217dc3d481b530fe1cb4a2e8787061a50d4106944105de5424acc819f1aa55666afa82ab1f8e2a841b68a8aaa130dd4a1a9441033a355aa2ec3751ace50d4a20819ea86b17c42f993ad80da01ac32a516d8be217d4a7e516b8be617d4c29420d8be617c41ba820d22ca01b48b582ca86eb0bbc8b5871f0ec20dd43d4943527ee515ca2e867d0e5a17c433693ad05863e5c8228d4f1abe17ec67e9509065207fc16580e3283645b46b155098be617c4685855f0cfa1cac2fb8281077e3544609861b06de5c7c6b08d5719d6519ca06c7870b214eb6177916b286a4fdc15593aca7ef17c42f996d6a75b06646a9516d89ce31621bac5f70be20dd48b581ca86eb17c42fb8375040a071c8b5c1b50f51451639690098be617dc0f29144978319fc396866d0be617dc8b64b798e5a2de21bac72d0e3e2f0418783750cfe17c4336916b027e3734819900904c545ae5e094a8a28717c42fb8249040a071a6e6c72d06520cb409c86750cfe0f1c0ca8298978317c42fb871f0ec21ea40da87871782071a6cecd9d1b9934366b7916b1aa52f0603591b91acd2046193829a86eb450c38f92730e5a19fc1b380f117690bbe38f82ef183a34345e0881106ea1d8433f872d0e3e1ea41cb836729c649ca1bad3ad102234345e082ef183a296c2f885f30bee61fc10483752c7e19547e3958529614eb64088d0d17820bbc60e872d0e3e0c348a1c3970f5120464088d0d8f520b8c2f88d0d0bee06d457c81cb035e06646a742ef85de450c3d4516d9a524d4a8a1c2e322860d0c2f88d0d0bee06d457c81cb035e0e746bb42ef97820bbc0cc87a9211b1e1c6b343758be218d4686872d0bee1c7c184987f036a423468b42ef85de450c2f88d0d0e5a1c7c18681ad22da18d41ba81b51a2e1a4c39a93ad2b8545b638f82ef0e5a0c3417791430e3e1d848b693f72822355a9fbc67f0be219b42fb82631aae071c03591b8a2db54246ab42ef85de204619c8bc085df20448b682a10666450c2f88d0d05c60bbc57c87eb01b620d46ab4811a2da0a841999143068617c4686833917825034177c2cf0e7a085c0d791c510220bba8b6d16d06860ce41ce834327ed503657c93f7836a0e828b6c33922d9450e1b78373228545b62f88d0d0cfe19b4a3e8bc104be0db48b68af8a2872be40da8d16975703dc5d548918cea19fc8a190a286eb18d42f88d0d0bee2be4c3f869725862f0439e882f059e0dd40818890a7cf112c28453dfabee331a928cbc3021233228dfc6d12391037e06f9648a25b112c896513da0a24b22446cb9d19862b34663888d1979446eb7e8362a1770e9c7e34c8f80c6018401a803700ce25ac8978c8f13f93ef615182ab12713e469b48f0c93034d7439849798ca2194c03a462f8c5e261245acf951c8e12947c8462f92f2265c85d805b00be15bc4bc89970c5e22d47de89810b3625c27dec55f0c5e42d428691f292e3145ca0648b592e218bc023855f223626042d68fbd110221fc45a909d1f5625d48df90f90a1a5f4c3024fbd809601142f18fbd09ba134c4ba511b8c5e267a4bcc62f0096011c4bc89811e4e3dee28b855c933f145c85a498988ce622a4bcc62f0096011488d897112f216b42d5899f12ea25f636c845d09b525e688d89710c5e012c022855f12f225d4269845d09ba136c2f186d90daa21fc7bd899e92f318bc025855f116a178c27189930f4a267c850869313121904302874d302e25e245ac4590096011c440909d22aa22d4286855d12f9446e317804b008a157c89e84d312ea16ac26f911aa27b11bc02c805f0abe1374285911b0b5a1e944cf511bafe643b684e87ad237e1c348f74f7ba7be1812793c05f00b615ba783c6cf0096011422e90ec8c5f18bc4ba898500b6017c2af856f12f21744b9889808c5f3c1c4cb862f0e6e25e2783c9850b4e016c02f855f0ade25e478385e3110221fc84e8fab2e2e26042e99325133d3c1e27187a7132518be78389850b4e016c025804900be157cc0e89930c9218bc2b789790c0a618c2d390cd1f565c5c87c89810ba6267a783c4a100b2017c78385091e4e1e9c4cb4f279e4e128402c805f1e0e14244c48049233a3dec3024f278942016402f8f070f4a1422783c9891e4e265c7838049233a18143d28f7b8b4e267c87c8f6d91b61eb49244f0793123c9c4cb89850b4e012c02489931e0e267c7b686050eb618c27b6c69321f218dcbfa88de9e0f26144c984e31e4e265c4c4869300ba017c78386050caa18dc42588af0f3a1d7c3d68f7b308a3db285dc7a1133d3c9e4c4898500b6016402580490eb61e9c3188993033a181427186371e4d3c1e36996c49c0b3c742528f229c03110422584d09bf70e0cad34c8b8c8a18aa409c391251a204c1794b919bf6381418e8e00882b0ecc85d40ab815610545c88c8b22363c1c645d13d1a2e296452d85170b4e1d0416c932d191617d42fb867d2e1d44f628b913d1fca05640ad85bb146628d46829081232b) (ReplayFast.packedGroup 6 0xbd605981b3041a542430f871f0e5a0c347e8882f17860e2c17a461faa120664059820d0e5a187c127945d065218e41ca83551fa2466231fd1971a4d18e6106861f016618fa30fd50901661cb438f960d074d0bd63808daa855317c457d8bc3183e0dbc30f8d768297116438840b3806e08342f885f70e3e18e43b094730ca661fc38080b305520c241ca8255033245040a5812121020bd404187bc85eb19d433f914510220a62154c72d0e3e0c3c09f94a88167083438f86390ec21c042f885f730fe194c32882a9006e450433f872d0cda17cc4bc80b306564d4c0f2828f05ea098ca5e94a885eb09540cc80e481671c7c31c8761006e08348a089790e0217c42fb987f0ca61944a3982a90e5a0bd4184839504aa1f9c840881501ca02cc8044815a282373419388908fcf03dc3dec19923310bd601b872d0e3e0c3c07782f48c730aa401b9141041a19d4336875b0e0e52d48a18bc08553083430093b90551180638f83378dfe1d82154c20d03661bfc6b741b3841a17cc38f8635055206cc3b0855f0fce227c26e8705117e0cdc68193b91aaa354c1e7919f11a61ec42f54337841a1c7c31a87610e0a06b401b844b09ba1cd4349855f228218ec31c8a4914ba0b8c5e0836b061209548cf88d111a6456c3d8860100624ee46aa8d531a4e346409880cb066e20543de85eb1479292639685f10bee071c819806b14912976225872d0be217dc0e4831528d22926037832d149206749a148bf917e18d40d9871f0ec24ee444f48bf8e3e18d40d987e728aa1d8244fc7e7041a1c7c31a81b30ec2450433a866d0e0e542409e88bf14ba515c44f4a5d8be217dc01b82052262071a44fc6750cda18d4106889f0e0d29262f985f50a96108245fc63503661c7c3b086750cda08343839509027a1f9c036856b088e0674a3c95090e5a1c7ca5a9143026e0c3a44fd04528f11f9e106871f0c6a06cc3b082a90cea19f439685f10cda17cc2fb8d0b0fce01cc2b5844b088232f466c8707113e0ca40e781e5056e2de4578957d11664fbc646489f8cea19b431a820d0e0e0a841d4838b217a4b223f3c2a9036617c4106871f0c6a1d8433a872d0cda1f9c38382a12a1204f444f8af1071222cc46a87b3117e5a8419448bf8be217cc2fb81ff225e0aec0f2489f857a0afc89747e78be208340d982a90fce1cdc65e47e78c6a1c7c3b085f119fa1c1444f84dd0abe1f9c0ce94a906d622fc2dc85b50b5e323466c8ceb09ea5dfa45fc55f0bd2565c440489f8be215b40a38cd9197a52a42da836b249d1f9e27f84fb23a118fe39682b7057a093c851934106510bd6840866d0bea4ed404b8fe8836718d4336820d0cea06cc3af83391b160aa43f387350d261c1c199867f14922344467915b101e22fc31f889f006625ac1308385122e27f40d78d7d0c02149417a463f807218fa524c7350cfe19b491a919f06d60e1412f8a8a913f1f9c19982a9113e22fe396914907525a2a44fc89f0c6a19b410686750366362c3f38707235e0384a3c489f841a19d4336863503661c1c222806d1b161f9c41a94788fcf18d4336820d0cea06cc38382a90be2291c5248339177233f41c28cbd2592234c3d8889f235e13e427e87e6913f17c410684fb09fe1f9e6468fed18b118fe2f885f5088a541c8d741b385420ccc15485f1067218fc0d9896b148e0e1457a919e8c7f1cb42f8896d149245241c283a9084f460c8cf41b38672362c106863504160aa437088bf00da109c52e822f056e428c6b88b6d0c7e227c3f388351a9e06cc6a84b6d841608341548d8b06721d7c38288bf00da297415b90a3066617cc34987351a2a20d47fe8bbd16da0ec4b454ffd8be6340c5b083b127ee356a68ac2a11ffa2e041c28d149ffb0a841b98d1595ea1dda5dec75f067a362c33f872d106a36f49fb8d5106620da430d80f70252154c6b04a5d85420ccc52e8735177a48d48cf838515152ef646a87b3177a2a2c1c483da977b23543d9838507b529762f88bbc917f083419c820b05420ccc15485f1235e22fc15d82bf214629745decbb915e20e1439c923515eb59dc46a4a5d86720aa42f9873514ba2ef457a8b6d14c348d4ac395b494bb1d7c10683391b160aa433f915d14ba4fdc7e44a5da65e355a154c20d0c6a17c468785f31a2a18ec31c8a5f14c619d4336908d17860ce4b778bc11ffa1c1cacc93b917861cb438f831114c229746a98d551a4e04c419b88150f7a0aa40658afb04aa3462accc6750cda18d438385f11a1e0c249dc94549ffb083431a8a6314be1c7c8468bc317825bbc19c872d22860c44a8480ef1ff9542639685f30bee0cac1409352a8f351e46a74bc1adde0ce438f872d0be217dc187830d0286542410281c717820afc03a856b026d42362f886350cfe19b4171908d2b3251f419e95a704be187c57d83811aed569e82283831aad5666171871f0ec25664a5a932b105d566610695098cea19b438393b929514d0633f866d26820982a2ec67f0cda098415b82bd21454fde2f885f30bea353c6a885fb0c36357c6b0843d208e00241fd508d85c617c468785f31a2a0e840cc908d28fa353c2fd8d5f27ee0c7c18e83551a6a35446a3817d02f2186c6b58d1b1ac2132c82353f7874219fc396836920464944693508d8be20b8c1d0872d211a0d5419583291fa20c546e3508d8c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x351c3e28d670be217d4a4e83ff1a3211bc03c94a083af1fcc6b18045007217dc2fa87bf019a346403d802901de54243f980450bea17dc01c8d630f7e033468c807b005203bc69a94571aca0bfc6a78af51aa2068406a8d6f0872082c81a843d1ac214dc0eb47bf85fe2bd43f98d51008235bc6b184391a9e07d4017890f0f7e1fc46a88d6f03ea17c4a16934b2275243ea2b8d65025e36ba3f9cd6f1ac610e46938d151a32033448787f3026204cc6aa92691ac91fce17f8d4f15ea35440d08d6f03ea00bc8cb8af51aa2035404187f2921f358c68a8d19019a349c6b7843905fe353c0fa802f008a00e433a867f0cda17cc2fb871f1aa63434383861f04c2243c8cc8bab1a6a04ac9cb826902de359c6ab94570f0e1d841d382e3067e44dc0f28d509a7b2bd439683309a2b53ac2478d669a1f1c7c2af876085ff0bfc38f94570ec10bfea3e948d05fe349c6b38d0f091e53aa687d4931aad342e02c819e98eb12842db97568c7f17c42f9870322c918ee3ce85dc80032ef4000863b0c7e52946b34c718d261cd4856463f9a8e17c42fa871f1a3218fc0b694571aae0aa4a7e876098df431ca3540018c760002388cd0b1b8212946dc463b8be22ef42fa90c707f913c66a284f10a6614d469e44f19b6a14e46a040018002343c01e80a9177a19d433e872b0be217cc6b58d27005a1c4426b8d63208e03242538d611e32359ca2b8d651b7a1554099853318de31c468a8d1902de355c3c38c750d261cd492488d122b617f431b863b09e134562f885f500fa123c93d94f8961b011c07b8b0c8e231c446b34001977a51fc0cc8bbd28ae02a45de86750cfa17c4000942d09a900066b18d65086e343c69381331a2a03245de872b0be217cc8238d61094a35f458680f70ab234d429b8c6f18e245b46b7863b000135f66878d271a3205bc6ab8d671aef16046afc7870b4134ce3c385a29a1f343c5de4d159ac6359405486750cfa011c0258d031a6a13548a88d609a1f03c4a3580710221342e25384ab1b65340e39580470096156266cc0452531323624585a49783401c24c4bbd8332357a5dcc2e31fa12ede24587d096db527c8034815808a20525b3c5f30bea621a586c5f70bea00ccbe54af583fe0a0c8514af3850a486a53cc78707450c3e396871f22860c3ca5a4a5d849e0b0a524c07b013d28f641690aa917f1ae435f8af2913f0114024829e9123034c697482f9a6a05e468d4815806a17dc2fa808301e200a2408c1570b5e4a023dec1991ab51c462f885f528c5121e2f985f50842174420f42f58cfe1cb42f885f70e3e0bd223bc20b2bf50bd66c4836685530c04a30420da8f235ba0d9c73b0551037e6c88d9a816702cc3d3820c816702cc3ae847701660ce45e1833d0676362c06f81b3041a19d42f8866d0e2234cc99e8dab0f7a1c1c243875f1b620bd46e4471188ee02cc19c8bc3067a0cec53180df0366083433a866d28861c44a6687bd003a1c1c40880dd29bd204603684fd01411c4633f872d1b560d9c1b68c1e88ef02cc5db847701be02cc10685f10bea0cec19c833d090e1f9c3de94fd0e211f9e33a866d268d11de06f808f006602cc0d9820d0cea17c433687e71a6636c4388836b06721ef4383875f01ba37242928cbd13fe32dc349919f235e234427e84f9108630ec23b8c6a8f7b036c127980f0f7a0e7a3f3c75d01651ef697f96488e2306cc1c58daa85eb149466442a98d264f4206fc0df016606cc6c583390552037c05983390cda19fc6c5917101660ce40d9839f15f64cbc17a42a9845e0e7c154838905eb1d746d54233a2f6245a06fc0b30366083406f82f5106a02cc0d9823285eb0aec8df80d304671d746b740df816606cc10682f5045e08cc3ae86750cda35bc06f80e10e0d08ce117964904660e9c17f88350c3f34646a982311a9d08ce41a8d191aae08cc6a943038bee17d4030971085eb02cc33f866d05ea0dac1c5838315f62f0c13282630606361ca4a42f583320bd21bac1c705fe098a17ac0b3036619fc2f8866d0bee35bc6ab820f05ea0e541ba81c904c10dd60d98d6f0e02083217ad15d016706cc395867f0e5a17c4336871f0166066417a94a906d635bc3de8261074635546a983cd0e22356c5788afb06aa0efc8cf861f1a8e0dd453c88c90232054c6a882710fba2b7c0c985a72e051ef60cc82f5016652a41b581b30e5a17c438f808f102a20bc408822f0f7a0e8c18892ff020617c46a982a316e61f9c5b3482f8166066417a94a9102a06cc6b7872d05c60e8497f8375065a3f446e348158066450439685f70bea1c7ca21807d062200a41d080f7311920460cc82f5295206cc33f872d10220e8ca5f836925fe29e430f8d531a360c9c1388d50902306646a3881103320bd405994a906d61cb438f872b2e06169c6a3808f0be220541d08311020605440bb8c1f18261f6cc42481583320bd4a54836b036619fc39685f1072a0da497f8bb917860ea4586861f233e354c08c8327119235443ee827103252046059872d0e3e20441888153175120460a985f10206023c0cc82f529520dac6758cf50fcf467c46987d902ed1ef61b5822f073e4bfc3de87e71a1e45e45b947e79fc21ce4468823922b64b745b347bd97722f0c586873504711c46c3c8d4e8c73080c0f2461f8e5a17cc2fb832b26a60efc0f282031add) (q (ReplayFast.packedGroup 6 0x4e7c1b589bf2d02600a7bdcdcd142a25dc4f589e922de253c11998930f2922ee78c89eb1b9a27a48b7894f0e7a17b43a0876b04661d9400780130a5e1d3c28985210f4e27d4c1188df11ba223c45d82cd0e6217cc0da89f127b623fa78ccaf313dd3c5601c8a450c1a2952727c011007219cc11296e9130d2bd639a91ee94031e3457a85cd140137de25e937b21f2292a6c9cd93120d37a61d491089b9b1ab4019803908c2166c24e4dc9921e251a6e3c99118de24326e0c787107936e61d38df69b6b3f843bb837d128936ce01f92009b634bfc16c90c303c640326d7c9d722f623ea6cdc4bd1b3536ae87c8a409b3743e49bd8a409b2f4dec5274d419a8212726c9d17b148536467308ded02d23ada6c6c68d0ef50d3688286670699362e34c92109afb06040bc8e9a9ae7389c0be8e0e9ae30eb41b88ef69acb3b1c1758ee89aa33abc3ce8eba948f3abc98c8e8e8467291c1194d3da87615d25dcc7b52e2d291e69e8a4713d61e943d089f513f22ee4346838b13ca1dec2da88d30f62179cb3784e30baa26fa695c68d1a55353e01a803910b9291e5238d3d80c601840cf80350066003c006815f0f421684647ce632dc63ae2523c06300ce1e845dc856f148d2ee6007800d0ba6410c869815c948f1e943d0806300c21b6c0cb8065191e089486983c317720a6c16580350072291c2c0885d9e2e21747314a478db600d401991531bd21cb469795bb148e16947314c8f80c601840cb80350066003c006815d1bd234bc5238d271cc61694ba28dd3074605b4c394a4782d214946f6423380c6018401a89fd22de323cb6e8d4f122e08cc41e83991aa2289c523819f1cc5291e5798a4700c601842cd819f1a7935464cd8035001e00342b8815502ca1e1c7274d4f93fa5b745798a4712d6018c0308035006e06bc0cf8e509a971d0c9324d458d620982647d16f007201943d4917b046618341d38c8e9a8311742844d3d94b228ec030803900ce26ec28583ef09ce3c5269dc397232534be75b85251c9934ae2d88fc09a43102482a4d158746243a687c98715e6265266cd37b13e1335e31a861313dd31be1cc883c98171a4c34d89069773018400685d50175285697f800f001a057a452c5ed114a1fd48e24a03883e15724aac96b12ae16b44aa49c38e6e5e4226cc6a909b11ebe50a803300725cdc4e185b7140513663a1961a897b136425e807529ba537c3d78bb8977b2ef42e785cb14292ef64f085cd13852eae3a282d12d0d1ebe01980390b4e59bc5d58c0b0b9a16ec501916f1fca3f9c4ab814d0f5e28dc5de89ad2e6e596c51947af88ce166c57997c9135a28ac3d789029817169cb378bab08ce1b740598a3b0b6a28547f28fe71816166cbbe8af32f9226ec4b58a470f5e245a605c14d2cde02cc52f8bbd1376408448b815d26120e4cbd788d30e8a1f64b6e8172977b11bc2d24bb9897a01d42d3966f13fa12f403a85bb13d52eae5d585cf0b76272a5d5c9e10b7228ea57ac5c70b822852579c7472ff1136625e80750b4e59bc26c8a270b762862487c74505a25dea26cc4bd00ea171c26c483d84361abca5b44d98b4e59bc2d78a3a897b169cb3780450096136425e89e31ff2119c51485af147d12f62d3966f09b212f23f9c049008e1cbc19847ed809201143428679053d136626c86298c521f962e685cf138918a602580470b4e157428b85398b8e173c4e444d9809601142d38ff908ce171c2dd8a1a897b012c02385a70b8a172c5148f7b142d102e1ee8055107e4dbc205443d887a5fba253c4bd03b202f43148463010a1a1a0ecc0d7087e12f4800841e83630ed41d68b2283434cac3a2830481bf1dac3b883a0819b090492040c98b866142048c5a518161682028c0511f0a12947c040518956129c7bf40058332030c02880051ac603240678d1b1aa62bcc69e4005800a0144029d5711acd01460028d4700a2013c417405180a2001400e94a71acd0146002872b0e5a17c42fb8d630192033c68d8d5300f6013ca5f933f020208bc0298d4f15ea35440d0805101860b8c3f281b080a75184a84404f806617dc2fa8cd8800b1fb40658539019a12e45b380051b2634ec0658d9b0a6e354c0618d2f0196031469080c300020fb469580df02d202446a583f1094247e2002d5090fda0314061800515ea20d468d4005aa1203341ba853909722d9c027805300a2030c00087f3106a35946a8934b1ac20f7429b840f09b220f400281d88fe7542406188351a6912e639584b90ab103363f680cb019a030c6b18d97106a542229cc7ed0a7203346b180cb2822365a29cc0c32372112c3f680cb018a030c68d8d530a72130438285088a731fcc1ba8af5269635bc6b080451a6a112c061800107da1cac2f885f31ad6157429c8cd7141251e48948205061e050c89644b9887e12e23f6c1991a311f963f687e48fe712f431fc5f30bea0a721bac44d0c7d079e0f381f903f607d41ba8d8c8fe317c42fb8d83267e35c21bac67f0be219b42fb8d7306ea51f23f4c0d515e51efe2f885f30f7d1f1627f94348f7f180432a42ff876a31c20ebc1e7214635c203cc72d065500065de8c6f00022ef42f885f51a3653f4a3f8d6f05fe353c0fa802f008a00e46b184390fe6515c6b281d71aa6343c06780790fd2560c69a80ef210201ec30f83211aa22ee40d84079902a) (ReplayFast.packedGroup 6 0x1a94814888708a624ac7da85ad12591c7601c860d281655644ae465fa2de197cbb986550e9e254a32fc6c7007218343c6865507665dcc86587130e9e1ebc50389a90d26276232ac6550e9a5dca32ad2d50b76173c51788d71395185e06489390d8e5aec4648fab1fee0ecc865916f12ca185c05595d51445185e1dc92d08c2b1a8c35288f48c270fbc50a45fd948613644da45239fee3eacba544bd92262bcc48340c9a2de0322119c03700721aa430a40c98e3a22ec475883d0c261cec119806300c200340328067097a1e3c165890d019223bc1d7836d059e5a3c28788db12023f4c1a382130a46242c36b81e3218602ec14c452380ca018c0308067097a1c7445d878f121a08cc06488ef075e5a3c46f915b11d60b3c1b686130d1620f439d85f9006a185c3a686370caa5f5432f85fd0a4639da064c8bb00ca01843c782cb0e3a03244898955117e242a3c7c71d01921e3c45dc0c9118a184c8bd88bb1b8229524f5d12b219522ee119806500c6018403384bd117622b47d58d4a91771a2c11986b9043637044fc89eb146d032638e8613249223247d58cf91a6e23247d58693107a08cc031806100ca019c25e88bb21f2353c525937b218618d406498472fbe26d26a7c23300ca018c0308067097a352e1da968e9a6f184c38e924911923eac67c823300c6018403280670596243425e90f92d1e242c1d7895511dd33e68bd823300c601840328067097a464487c890a819320f439d8233144603246d74c6f8f1a1ea2520c10912c91b9e35c86e6918b184c41e806300c200dc01c819f23763cbc3ad8d4e917f08cc032806300c2019c25e90f911be22641df92ff044a0d0c3a6871d0c2631bc6e382cb2c16421a3c7c7a712251c76309878f07021c740d7822f107a1e9c832471d8f1e0e0430981af117e08bc031806100ca019c16584bd107a0e04462920314aa06bc1198035006e290452590f9312626447e381090e392906119937b0c6a4b744458ff72f6226444aac225077e4e72462c23300c60184032806711a223248ad8fab25ba18d46fb48bf845e08cc3c68061006e019437082ab05963cdc7ee8f3c8f1f08bc30982330f1a0184032878f12d222fc1658965055623144a38dcd0d5a255450f8061006600e40338497093a34dc7b44a1f80c601843c3819f2c3123164b2883d00c200e4033846f07de255c28584e71ec922fe3c787a712d11e3e309883d0e7648d44648fab0f1e2594119806300c2019403384bd232243e44b0478f907a1cec91a88d1111e08cc35c93db27f65b244b04613907a08cc01b80390f1e2574579860d0e86184c66c896912ca18d447587370d724fea3c7c23300c6018403280670f1e22fc4838d9304361ae44628a4518de261c1d784bd219626c646d8fd32d29231611986b900c60184032806726fe1a3446888c9111e3eac25e90f9219637a452048bf907a1cfc119806300c200dc01c806500ce2bcc30687430c2618543218cd90d12242c48988bf0e9a0e146a5478f846600dc01c88c5143e22b47d589b115e61d0c3098643149e1d343c749b1918a29141198a1f115e3f4cbd88987213a33e44d8883d00c6018401a8033033e04240498dd299f31ab47bd4a1f918a0e04117823300c60184032806719f229146d5876b1b3626c46e68a1f145616b478c89871c9e3dec43c88e121f229048139325139d3dee031806700ca01846e68a1f107a28ac11985ad0a2200cc01c9717256615cc4e7814d08a644043c3849c9e3308cc2d6883d0a221cfc1d782cf2d02143c32f9717140e1d344e790c31481366e4628cf9148a1a743d38d9a9b571a2435086ad1362366e1198a430d720aac37484e7145533e6119803700722bcc3a186131e2a18d46cb48c5806e00e47f088d11132223c67c8d9b0e86185435488c49b3733e47f088c91f562344447823300c6018403280671486365c31a8d9a99f33f844648fab0466018c030803900ca019c30684bd232236aa462c6730cd61dcc117823300c200dc01c806505961acc3a186130c8618d46cb8cf914960ea48be88c49b2f1ae48444d4b897a502269bc4b50a11336601b80391a9528567f08d371f8527e631a86371b2d27ae01980370dca1b9c27382a11a8a26e23c7c06500c6018403384bd046643e43c78a4f0d72464452a48bb80ca018c0308067097a08cc46888c9111e3eac87c88bb13d61ae4c10968f12020ea410d910893d7004cad7919100ca018c0308067097a08cc506874f0f260ea41d78db1132122ee119890b141245ecc108a4a907b20f48b7806500c6018403384bd0466253c4fc88bb11fe3f8446888c922b63eac87c89f12a864decc0d89ee917720f44fc88bb22de253c39c806500c6018403384bd0466086c8bd89f50d721a343bb940911a223243a6888f1f5627c46f490ca917745bc4a7836b06f23f1c4bb483d80ca018c0308067097a08cc01980371e3220f44d28695117623fc10d917b0d5e31bc13089f512ee0a8435c83af2196237c44786e70c6a18dc66c48bb9e3245bc4a78233117627c48c8937b13ea18d435c92dd106622c484448bb9e3245bc4a7806500c6018403384bd046643e446f915b25ba18dc3d389f4907b08cc45d89e5107a23fc7bd86b90d8a1afc4fa89bf11ae27c241ecdcd142a25dc4f589e90ed60194031806100ce12f411981b5107a))) (q (ReplayFast.packedGroup 6 0xbc43a687a70dc2293c78a919d2b6a073c3fa87fd112d0bc60c682390dc20134bb988df0ff256d43d38f14847308e402687a7122659c435294b70e021c14178821f13290bc63d3804d22ee063410c83b90d8e0134167836d29764d3440e874d100246345274239831a1b1c026836b0f4e244c3528a37076608e48b78969059e23049a691130e9e1d344718a11149e432c46b85b713b908e60c683b306d601340198037132a087c13082a107ae20947d595d8831b45bc0c642338f0e3b320c6c0c9031a24e402687a7127d063606489270dc2032448d804d127e2bcc4988061006e0194164818d11ce06bc1c082ab1e6e1e1c79e418d8192246c03080650dc20b24026893f15e624c434586b90e7a00cc01b80390d5e423cb388261123e462c1b582130d0a0b3c1a3879122261d04445880b10aa22b4178810911c60ccc17990750e26015c89097e32572248202bc6350bf61d842af852a809b032402686e10d72015c119818d0a1e08e4493916f12360324473838f0ee64fec31a84a7126206bc8324239831a0b640268057046608e4487986f06d60cccc4088d507660a9c8c044a7806e00e4b5142398472015c026823304764b54aec85c7143108e611c804d094e568c34686b9054a015c11997c111a2223c37484dd0476018c030803300720194033846109321aa4aec9138894f013402b8233047657644ab423b91b61eb4be04239809a1b8402b818d0a1e23ac11c93fd11b508e602686e100ae063428795d91205063602b8233009a1a34308823b22de063411c88ee831b08ec02b8233009a1a3435c874b0caa25dc3ac836b031a118422e897f0b8625ca0c6c04d00ae08cc35c875906d66204468888f0cbe1a3411d874b0caa261c4bb86b10192018401980370072126426e86e50dd218d431b82a1031a09842f986830cf618b43158109094e1e3c13992270e261c5491185fb10251e3e01a8037007238242fd8e0a8eb31ac43468033006e00e412e962b0542126426e954b2f811d2e11d916f128a205c4a7465f89b2015a32ac3790c2908ee064823b22de246a11dc0c9123e0134a9588c91fee0b3c1bc80570c22239c35886e100c200cc01b8065076a0d1c109823a8c23013434686b90192184448f837d042e462c7ba461180ae08cc026868d0d7200dc01c90fd054a45bc4a28db52b4623444c3888f0d52572430842338e661cdc39a823313dd143e0648061006600dc03286b1043e08ee164826080af143c1d98057135a45bc11d88db0f5a5ffc90e894e8477143c026878d2d1e41d485587130e121d3c11d8a091402169c34680c900c2003405c8bbd0daa50ac26e907c847708ec2d385c70b9e19544f889e9137e17cc3ac46558caa28844e392df0c6a190cc238a1c8cab0134bff88d50f6645bc287865512c20e14b574655847645bc16c8771009a1a342f987592f8e252c3a189d9139d143e11d804d0d1a032449089270e6e5ffc4648fab076a42bcb4790751266169c3a785f31252171c2e7892b0eb2248a11dc0c90476248448f916f1236462c1678379009a032449397ff11923fdc39b868d278a42bc28788e7126624a466c893120fe611cb8a892284770134346823b0c2f0dcc30a423b84760ecc02689772ffe23247d588d1111e1cdc34690af20ea06343a7897b054e540c86c863525be25ca30ac3b9107908ee026868d12de0ee441e910b06d6372202bc04d0d72015c34680370072237c46d888f0f5a30544d284e723de2bd4372873319ad015e026868d0d720324c1195d91242249c49484e72ffe2344469888f0f621b9431a80c90b7649ac87c892325be24ca026c7af0072183402b804d0c2a032411d891b11ce24c40d780c911ce246c3b98033006e36e211dc04d0c2e23fc02b861713de0e4c30a8093233e23443fc8615042a1a6430b823b035e253a11cd13f2341015e026861508de015c11c87731a29015e02b800f001a004c3a542398c2e032449382d330de0ccc3a28035006e3f8c1b586150caa241c7d380930e1208e232ac3b305a661bc1998745006a00dc7f1836b0c2e109c15188fe809b45bc30a86990c2e195432f88bb0f1e0dcc026478f8d4a1e3c1b594b7043e0e144a2478f8c2e22ec32f86150d321ddc46488d50f661e3c3528033006e087c13082a12cb122ee39c894e8cbf185c06489268cab185c45d46158c2e195430a87af134a23fc32f88bb81920ecc493465f8072197c349860d13dd197e4a787391176197c46d87ad0ee922ee01980392e6e03243a68927137e27c488590a10be61b2c4bb95bb13d11f4e3658c8a8c2b195430b87af006e00e430a87d311fe243c1b5839511761a4c4f748bb8192249c4f791a312ed20f610c98908cab185c32a8745134a08cc4f787350192249c1c482a3076643f4213897706660b4cc3746558d36185c06487af124e253c3638739071e0ecc91a922711921d3c7d5865513c91ebe30b89f48b871cdc2e190f08cbf032401980392ec241cc49086c52e6e248a30bc6170cbe45bc38e88c91fee3eac39b80c9231642ac3c7891f123624cc1b98851059e143c49488d7124616dc496478f9f5603248c590ab0d8e5dcc865874f0f1e08641b987908f1f26344bd88d712e616dc4c1465f819200cc01c860d22de1c7446490cd1f56197c498891b264a248c367973712420fbc309800111ce) (q (ReplayFast.packedGroup 6 0x1449cc80c9094600cc49c84e10d7608cc49f869900c2019c007846f0a0a003405e804d006e4874468888f0dca18d413596751c5a0c9c0c38e9e84d7032401b80390c6a17ecb5542398192128c019893909c21aec119893f0d32013439c806100ce003c2378505006a00dc01c8f851d0208e47a640518192128c019893909c21aec119893f0d32013439c806100ce003c2378505001a02f401a8011002600dc01c806503ca107c499805104d609bc2558e811e9a09b47ac426f8192128c019893909c21aec119893f0d32013439c806100ce003c2378505001a02f401a80371c5a3834719826d85d61ddc30d93ec84d708cc064893f0d321ce401a80371cfe3d2c11cc2eb0eee23444478cd90dca17ec49840338472128c01984e107a500ce03084a30192019413582c500ce003c2378505001a02f4026803305da09bc118826d1ba10bb634e821500c2128c064806504d60b14364845500ce003c2378505009a08cc01a80371b3239c479d8d9505da0bac4539187115e2344374877714a908e613584a30466243411c891284db00d401980371bae37e46ff82e904e609c45c8426b894609ac13683d389be28ca136c4a3046609ac52a8699009a1ce43b186c900c2019c007846f0a0a018c00680c9017a01940578d2323de234446496d32f760b244c88e37078209b471d426f89460184033800f08de141400680c9017a00dc137426b80c2019c251800f08de141400680c9017a00dc270823904d609be0578e2c84d7128c13580c900c200d403282c9054e39c2135c04d09460324030806505d209ac16482a71eb509ae13584a304660324030806505920a9c66c8a450eba17ec7b3426b89460324030803900ca0b241538f6484731a3c02687630e721dd4270868f0d92115403080670946003c237850500c6003406480bd009a004403288d11192212444786e90dca18d411c84af1a46100caff972104d60794719423989c21a3c01a803704e609bc13895ff1b0a36b46988d7b063a0ba46d2400f801e018e25182330f51003e02684a3046603241e9800f00c624fc4968239070a4dfc46490cd1fee109ca799775125224ac8fa90031242143c48f44278466003c1e982a1006600dc251823904ba0f041d0406387a60a9c007c0c9094624e41d884a3009a08cc52a873907a61b64064806300c2003c006842729e61e7cbba8129141a169c05c819d144647ac7de89b5121a291c2878166884f128c1198a55019224e41e9804d1f7a243466c8a430d26442c1e0899087b7061474443d387a608cc064893f0762003403080b909460194164804d00c600d401b819d1caa3b7470b90151d8a061c1748e89063e3b621e9c04d07a64dfc46a87b3070a0324030806509460b240318035006e067472a8ec505d20f6a1e9c04d070a1ce425180c91272109c1d883d2884f128c064806100ca0b240268063006a00dc0ce8e5505d23b121e9c3d3084e209cc1585fc809b01344b58611001a032403080b90946259448d82a700ca0b24031800f033a385c80a81811d520f040ae46118192246c1d880610946259415380650592018c0ce8edc8947128c02687a512d514ae1d09670897b0f048af44a38466013425187a514bd128e01c860d009a032403180610066019403387390f4a02cc4a0912f13fa1a4c25e89bb0d465cdc4f0871d1476128c46492a9122e3fdc51394bb08c2266c81486ef093112f61c2804d00ca018c03080670072183489786930192250405987390c26245c3bb88d11192210c7fb94bb1476266caa7914b13c2221c51344a38e72298211cc0c91f7a0a9c47342338f42018c0308035006600dc0cf84a3047239446ee816f04663b22251c04d00c601840cf80c91282245c8b382a3070e61aa238c7871dc508e6026823912d60e6c4874239809a018c030819f0192250401a803700ca1e9c52c82c9054e423c72a899b05d24f22028c0511c7e39042518e3c831b1d149e340578d2e2292026c0c900c2019411c82c9031a1b1c1d98057054e013410c84712ce20dac1794471831a013410c8057054e0ecc363916f08e223ac1b682f3a6aa0f5a026d16f031a015c15383b3019201840328239059214ac363804d006600dc25e86af2ce2423c130836b1a1e084c33d85c30d16181413b82f2897b11c40c68057054e0324030806504720b2429586c7009a12f447583830c221a2c01a803700723cdc7378f6105d217ec9bc4471870e015c348818d042a0a9c064806100ca08e4164852b0d8e1d940198037007218ac79b8dfd1ec2363c31681af0bf6573c2298471128e1ab450f849c8c5b14ac064806100ca08e4164818d00ae0a9c31580351cde00dc79b83b315e61b1c4ae8a2b05d216ec4f5462b831a015c15380c900c2019411c82c90a56184603180610f0e067c77142f390520f5a02bc0c900c2019411c82c90a562bcc0c686c70eca00cc01b80391486015c4c88d3b211e25944868381042a1a5c0d78fbd1bea3ce479b88a50f0e1e142388453093a26d202bc52b15e608e45218741031a1b1c8b789650e7a52ec1b682cf103a206c889838f22b6216440788e30e2627d4520931705e60ccc02b9121136a373451187951465170e34583b30d8e43bc83d90aa8a5708e4637438f859e4d32178d773054620b211cc239009a1e9c8bb4239847206341d986c7009a) (ReplayFast.packedGroup 6 0x236c3d68733007607445098c1513cd09d627385e683a71c2402580450032134c2d3800b115223843d885a700b601640cb804b008e3c7474c85370bc9074600c804b008a134c01d85db08ce143c24d957d002e0054bb385fd073205741e387f30b2d06762739868823b1d043c540ad82ae4b64882403b80760062005c019001600ee7f3852a8017006429c86cf0f52012c022801909a6176c29c8679001626f402d805907f60674c4b400b803214e436a8a530d9e296c36e894311ca28fc27382751fce285c0258049007601140238ea31eae3e2c722811b023a074c0e88405080e02b40054275803214e43678a5b0d1e28fc27386d514a61b744a186b5008a012c0248a290ece115c7ab8f8b1c8a186c13a95450dc914e6022804b00321354233852b80b601640228047032e469c8d4450f8cd619c426a43fb80b2005c00a87410d5a5d9c32096ea803300644f183fb0032012c51f89e309c6296c3e98a530b7214ac02480450a1e177c315862d1c8638d43ad861b1c91006629c80188c3b1c842ac43fb808a195200cc0190c3a006c02f89d10c46277c32f83fb1346016c02c8197291e37bc791847388e63c5a32fc52b0036017c23086ad17451906c07900f02ba423c80346239eda197a00cc61d0032188c320894d0cbe236c3d6940b1381197e2dd804b2bb243e44e9819b1249190632f861d0b6e188c00c852b008a143c2ef86550a2e16dc2f8804b09c61a5c4a489671f6e19044a8814d12c61cdc3a690f911b61eb491a88ed27aa54d448e469789c616dc0258697136e19044d9933121f11a5e28b86a92dd63edc047814d072248f4946465f8c3a011426f86559c8a18ae02d80590096067470240198032188e2f8852b1756016402d81970bbe1f9479640198c3a18ac2db852b003250c43118a5709c61954a9c804b00921d3452886430c61195602580470abe18b42ef8a131d4a14dc7c6462d8096011c32a46238b6e016c02c804b0092011c8ce8a51033a43e447084a50f62177c28b8fcd0ab1006630e862b0c5a14ac00c801b00ba017c3d4869f0c1a188c01a462d86d618742db852b00b6016402580470d2e197c291862d10fe1e9c0ce896709c612942f485df0abe195234bc6a70e8e016400a80190036017c1cc9007283e5bac1fc465f80b6016402580470c5e067425285df0cab145c2ac462d8b6e0eec86088db1fa650da315c9df129a16eca1887a706d6276c1da968f11b6238c7e987b307ae0aac47e83992d2a25d2311c3f9038a0954b75461d8a722732309c611205a261442089048c230e5ca1845fd80b20054803453980b601640258045032e3814712452b8bba14e4295457980b6342a29cc05b00b2067429c8f2c894b012c0228f251c4e129478f452b8bba28fc51489e30b56143e0258045116914169d084d489b30034114955a899f52b4ac0441d899e13243434033801a012c20e90b100650c463a28310895f1d147e844ad81a620d2253c13b266e4daa251d11f099e5542222c00d20924352213c49d0936111406b8508810b473c05f80bb0a12140c04286d12ac10f4e01580c50f6d0bb630e884709590bae19792c706550a962dd930b2d1d0a063ab937684df00b40158dd28343050c0d0426d86721d1416c93ab2b1a490c09b96f084d70034ba4968684731aec447884909c248b211bc083206d08ce3488215054a08da0d7c00d0e52445c86b40c98042598a033c745072a0c32032c6b10442026c1304063801a1cbc85a97bd0051018611380b70119014627384e117b9013640f911310f223542bc865b0ef500e61aa80f7066100de1128296806b1a7c324937080671074a8e84210c46135a009c32b05020cb2008c66b0cf60992007c2cd068d00368b7823301920184006803700ca128c026800f017a004416480130c6a00cc49f8a5513ba26e42538035054e291448981af015e38aa019c0110066003c4d084a3136a0324490868d009a4dfc468888f2e36138c4d64033802618d406484a3001e01342538035181600cc48688e711f64dfc468888f258a240a019c04d0e720324251800f006624e449186bb2a92138c4964033802618d4253804d00660a9410a800f26fe2344ad188012512273a019c035002618d425380c900c2019425182c9009a08cc01b8a431f7a0e9ca914013894600440268013006626d401a890d22f217f2019c013002201341198033137200d4489917909b2291201ac0c900c2019425182c90466143c295403390fa4dfa009c0c909460044007804d046624fc49c892312421ce435d93fb11ce143c1d087588023003c06480111246128c4eb86bd0466277434c804d26fe0a9c468888f0dd2139c4e540118066032425189390d760134119893f0e721384008954911cd004606484a3006624e427086bb046624fc34c845500c2019c007846f0a0a018c0268011006e019402885a7002648744688849111e12b437284030c6a09acb9081e51266186c7994013809a00d401b80391e9239f41748f6b0eba018c01c804d006e3d2401a8e7d05d23dac000876d001e004c0338f8704725c84b3a841d06321d5c80e423981920044009803900ca019c0f2841f12663d5430d8f7e80a303242518033127213840308067001e11bc2828063009a00d401b803900a24e6411c8f491cfa0ba47b5875d063a59d211cc23900c6)))) (q (q (ReplayFast.packedGroup 6 0x15ec1ea887b06661f8c54d49958f26432c3a78982932316b4470881f25b526262d688e1259d26064c489810b5a23843d38990815b16b405649918e325a3c3c6853121821e4c8658c670e9e60948618c9e931b1c6c1a449898b5a2384b4788d313122644860879321961c2432b86c70eea26344c18c93218633724c8c5ad11c24bea4c6cb6f1676235c5a949898b5a238486588e111a616b432b898925ca1e4a4c4c5ad11c21c6466089818ae226042d049838d8e1914bcb88d72322595a4c0c7a711c2260c4c088d3131a26542d6968f0e321e3429890c10f26432c3a786c71312055c4c849958b5a1c64b47878d0a6243043c990cb19261d3c36392cb19b92636c0a8657274926164c68b1e930315c42d087871301260e2b88d5e9303260447089830b5a5a3c860879321961d3c32b86c7130a26244c88bfb1642430c5f1499193221e9c58f49918f4e26365f090c317f1262636385710b423f1c4c487a71671262e114822b0ee22d443a08905177526263d38b51020a25ea4c1c5ad11c21c642b8878d13061ae429889878f4e16824c2c5ad27c1260e2d690ca8e331afc38c49818b5a238440f92d70b5a2384865427784320dcc35e82a70d1a09dc40e88d12fe21c3cc404647aeb23ae20fec1fd2d6101361b996892226013446a870d0ef1076e0ed864722c525fe226850a92f71b54b6290a908364b7c0f0820312a22414234923909b6113406b91b300e9254696f90a90406078420d86d52d8a25442aa97d3024e04f4472800d09b51d66346877b11aa1ecc3ac49798ece6002015c02b005e00c40168e6d1baa123c73549778ff223443bd497380fa05724b7c373075e41cc46d8fd30f5a1de43878fea92d74e0c1884969a08258524b3c4e30bcd25961c2837316e90036006912c92c700344bc4107801a041a4b0c00d2df5257e006951092bb00344c04957801a577a4a9c00d30bd25460068a24929f0034be8494d801a4a8a4a5c00d2c252526006963a928f003487f4945801a4d724a0c00d2b811d260068748927f0034b484939801a4f8a499c00d2e7924c600696ec925b003486e42d7801a0b5a495c00d2aad24a600693d2924f0034aae4925801a44a2491c00d2a7524860069414923f0034a0948b9801a22e248ec00d2801246e00693b4922f003484b4913801a4d3a487c00d1ffd2436006929c921700349a24907801a4bf2482c00d23ad240e00691d89203003482548ff801a476a47ec00d23a923ee006909091eb00348d748ef801a46c2476c00d1f3d23ae006906091cf003487448e5801a42c2462c00d2131230e00690949183003484048bf801a3e72014c00d005101d60068074917b098c110821f02b922ee1aa83a0916b417c84297ce915347b42ba48a58a3a145c212488babae620243ec6db0da60792423c00d08964452420c3b31bf520f639b91e68e7b1d1439e482d8d2a5b7a411c74f1179206e39b93fe902f1cdc878424d8d4a0932409c73723d1136604484d890171c9c0d047fd8ee2496a3dfc44d0f7d1fd63c68c748fe717dc4ea47c186e25b423dbc5b324651ebe06b950480cf0b4c033406188d201823d5c3bf1b6107560f481d48f2b1464bde47918baa26223c7c74524e50c363a2830c8ec7174c4cf46078e8a181a3acc3b72d811d2e39d87c08e7b0b44a57471d8e8a3622372c6792f7d1b2639b8fb08d3b1aac6ba46978d9e5552189c7450625197e39c959a8cab19c4bc542678d3e099a320c3712e0918ae0a9898a8c475a9c77146138cfa208a214c031085117f6024895e8a731d149df452d8b5a3ee2295d32d2d19143e1bf979a880f1eb47e982cf275219741a343fb878a1b6c95f438d86620ca407d95ca84eb0e5c7e341d38d5a409a0e8c73f263d0676006815b0cf2119cb86403b801a576a00cc00d2e9243ca005c0450096006426985a70a1e002c01d85db08ce1354abe86cf0daa067451a893d141e14c41de88c311ba236c47188591fa61eb43d981d114ae04741b596d113260e647d2891083a3074439b89f683a347bc4db849507da14b44fb419d8032002c01d804b008a134c2ed846709aa1b5435a957d0a1e169c0e9819d140a24bc51887ab11b61eb40e897c11471074650287ab11be456c3a781d1145a184ca18895b06d60e3c4c28399305224120e8c63727620fb424a89af224227b20cec1d30032002c01d804b008a134c2ed84670a1e169c00d805f033a43e446d88e10f5a1ec4be08275092a0744509983113f509d6022804b0032002c269803b033a169c87c88e10f6209d44d59831134d067600581d3003200ec025804509a6176c23384d50daa282cc1188db0f5a0674be08a50833b002c00c804b008a134c01d85db08ce135436a8a0b3046237c447957d126a143c00d805f033a26cc24a81d183a21d1c1fe41d38032002c01d804b008a134c2ed846709aa1b542d387330e12074c51888a911b623843d687b1071a29440e8827513650e3660a89f283a70064005803b0096011426985db08ce55f428781d3140a24bc3d588df0ff20e3451c873713d90e3638787090e66016400a878b06d64d341c68985135e0e64a03438d8e1e1c24399878b06d64d344c283970732256c1c6890483a71c2400c800b0076012c02284d30b4e22a447087b103a60fec13a89aa87f71c2402580450032134c2d3800b1152) (q (ReplayFast.packedGroup 6 0x351c693816b1aad2b263b6876f0bb52afe336867d09312af66f6816d1d6d2ab66f88ebb02da3c020f7c24b2ca107b60f88f4083d707b40f781f903d63d4a0f7c1ed1e9e07bc7ae41ed83da07ec0fb8f50953712244d24a9981a252fc10e8fae950b386c75681791d1929d60b5816d1ba52986523817f02f6383a52fc54529d92966146924494af295c6be8d7294af384474181871d752956b34873091631b642eb983e909722c4425453b8d8214ea1bec37d042e1a6cc36834694a70aac5364a4f954a1584553484d8e7e2132525c7450be64dd2522c8c320f1170628985c10ae9290e10d8a418be21aac34341af8e5a06ba51dd2b320a2480a51bc7452f0128ce36b92ba914f1d9c27384570dd222bc84e97e9114d0036022800c945f081412482ca848b09140d281c4945704cc09a8e56944f19f433a84d4944b020c044829a94473c8426595f0944311349ad4a1f887213ba50ec0f92805262e0a3856e80733f1c97f82d9044a0f1436d832906620a5c14f8039027603544c591f894331d1492f4657871648c44648656942b11ac508c46d128908b6011801d0459283ec11929f26012836a1b8fd50f2d09c67108ed504e23b7a505c4df157d27be27389ee9413035403a49f582a2054c5ff49e793ce27d466a85c119d10dee0a8837a940f011c024832e9403151419549fd8092080c03a49fba56a054caf049f98e763f14b1a41a7834e072a4fbc16f1cc927d62e38cca93e7379c77b816f1cb527c65ae84e1166d17fe39d85fe93df138455d40e9807e03a490049eb80a24b8c606405180a22f342718bc493d3054c54a49e78b7616d42d78cce913f19cc335889e93cb42ac62949e18b7216d463b49d78b7651224e3ceeb1d960ba472d49c382aa26024dad4dd29be0592386c28d239e1a1a2b9c65b0e1a15ca17ac2f515c124de3a785cd0f250bd617a8ac892131b3ca1542f592122bc417a893715b50bd64e38aef12122bc417a83a9136a2bb44e1906910a926d64e38aef136a275646d87ad2d75271e17a83a912122bc492c8ad3138e27524dac90915e216ec17a83a921564b54575919114e921562dd968e85eb242457882f5153221545778fd915c121563a0876b05ea2a641b8890915e20eec56489e1150a0e740848da72d2639ca3dec58702bd0bd64eb89e515de0bd456d8ac90e8224245788ae124b22b4c3de97ae85eb24245788ac9136a0bd45698a8510aa2b824f2c38b0ee6278454283a71592592cb0f49e1a7564e0c4e549d792120ed457849cbab1a40cc4d749b385aa071a484cae10f4226cc4e5890914ea0ec40cc98749397272c54c83c1121229d44e58a9907622bbc0cc838b1ab63bdc1d38ac90e8a0b4c39b9597110260c456989bf8a2e40424d9c9cb13ad24264e58a99137e2b6c4f089cb153224244df8adb044a0f0c36d966f12663f2498789b293c3242411283c30db659bc4998fc90f0226ca4dfc7a113c2279456985d7137e2af24f2caef0a2627842d389cb153208941e18365071605342ba88790f4a234c95b877a93c3272c8698a9893bb066475749dba0660c424e5c9cb0f421e942d38aef15da4adc4ed8adb0baa2af427190c52765276e3d08aef06e61e9495b89d9a3364eca4ebc3c1153127563d38aec93a30b3c1b68346926f24dc46d909d256a2b2249bc3b5126d215628885ad03a21d3c918885492c311ac4b049cb8f422bbc1c587a515da1e8457792b713a22a6486989cb14ea2b4c1538ac92592234446a888f0f665c6c2718abd2d4253ca4e8c7a515da1e8457787592cde29d24e7c5e711961dea4e5c7a115de16d49278ac8938f272c2dd85e710fe3eacb4783bb138e2a624e5c4e709c62ab4bda8abc938f4b5487c8a750f562baa4dfc7a515da116457089bb89c61ed24dbd75f2d750bd63a289b715320e5c17a82d30ae21dac4da87312e4e26e40e38027004614824dcd7270e8a01bc1038305206126de28883af02aa260457049b5936a0e5c4db49b5936a26de54287d58b8e0ed4b7f815330f61f524dac57112121d14169890d2b6e1c724d9d32d25fe160400c49af85a20ce418849adaa5a12624d4c0f102bd1ed62d781530f6a15da4d3c16f1bc51eae36b8225077e078c97f87ab21ea020c14f49a580e249da107c209041e0c424d1c699279a47d24d0c0b5056a5e624cdc21d2a7926561808fd0885b532ca8a40ed807e03b421691fe880f0de420349918a2e17444a8498ba9e604a20cec22525fe0efc3f6819c9313171c2ba49858be21d0c3984981815a16b4915493b815a16b4bb648a9a5fe2d3a384c7090e2622a232bc77b0ef2195c38490e4926f16b40568793219621e497848d99f5a3e92451c1fb308520ae35593708fc70b441864475828653d2056c5ad11c21e4c2d688e1219611d436286630e2a16b4470968f10561f8c3c68981103e15c405685dd11b23df41df8be0815b16b4330847511c21c64b47878d10561f8c29886c50d8e1d3c3d580ad130911d62d688e10e325a3c3c6882b0fc614c435a96c50d8a1b1c331874f0e2a1c242f9881f16de2d4449d893716721dac3a0841b25be228c3218b6311b226144c5932d304a146c23a890f0d5a2cb2415c8e111a616b497347e38fc61e9c47085ad13291f8e4c489910f4e16b4470871910562dac302879321961c4c3308fc725fe0efc16c836b029a) (ReplayFast.packedGroup 6 0x39f63ce872d298e0caa709c255036a19f43968e1300fa53fc7024079828e06d403c875f271e370c2f994570cfa1cb433685f7237239b424c844b0ade04f47184079828e515c33e866d1b8601e40a1856f089612640da8e73a37239b62d28d6680f31e740a381b528ae19f43368079298e532424c8e6c80f3051c3af879d00f139b63af872d1c26450c71fcdc323721b8441b8e7c9c6359bca2543f9888e55b21f3d5a902c20e540e44257a6ae295a0a3c6e11b861d6c3aa87a1028e095c12a824704b64d941f383f90cf21b649f38e311ba238cc706c5850b41374622383e32a350fe63b6879f0d0e118470643e78eda4ddc3cc8df70d0e56ec1ac960084af051c3aa8dd107ce434c12b86db0eda1ac4ba2966084af37441f381470db61e7c3aa876d26ee434c0d0938f0eb60fe435582571c7e0944bd64e3f8f421d7c6e385a5117605842c8872f06210f9e6e8876d028e370c3aa93770f421d6c3708e3f0d6239b436c845d2ad6486c6fa868712fa20ac10e804b285a00a46c783e70b4206347354e6d9c7e1b849c78dc3059237440a387550f424f9c736879f06aa1ac46fb4e6d8eda4e242d085851cda39aa71fd38f0eda051c0d087a10eaa1d6c71f879b07f239ca6bad5bf0191095e12b8df51aea163cb304e738d5622ec4d782571bea35d42c78e0c9c7f370c370938f059237443b687550ebe1d6c3cf93990cd619ec1308e3f088e10042b781b9214a04f41974dd1828e1d7ca6487a11c79051e3aa81470db61e6c3698ddd271e24063af82ea828f1d546ee8dc3028e091c3b6825b2996093c3d0875f12021e7473991c721a60284123825b0d0e532c12a845f034237441d04e7392021e746e1814723724cec52b49018f421d7c7054147a71e1d543af875b1b861db437089010cd619ec36d879b059209840a38e3f8d5635d4397832910fb068c43e41479b861b6c36c879b028e111c2b7813d017e291a480d38f0f42370c3b686e1120239cc73f844b106e4f9c2b786b11c7e4e7c22e805b059237d43438065043a3a0645f85a09cff24043d08e7f0d62125c24c84610b4139fe3d08dc30eda06848dc85a5191d39f62d28c509ce724043d08dc30dc239cc3588d8f0b4211842ea93e70931363e6c784969ce71e842d28e729cef09448c74e738eda1d6c3af87a10f3a370c37088371ce60684709872f1c631d547184e739b8609248dc8c509aeb28dc6984c519aea3c8a480d38f0f421d543af875b1b861db43708475088e0fe42b7813d18a2546c22f938705921e844d7890098a31db46fa83e107fa4a5462843f9888e10041fc882b07c237d2738c76d26ed39be6ee82ea9bd719d445d879e9bb7397c0b78dea94eb461453a8ddb1c9939b6335867b0cea28dc1304e6b87423946728872d0cea5c0c1aa879e9ca31db43988d4f06b258443cf49018742240483c4e4f8bea19f46ca4e49afba0282722cdef02da3ae2487c2570486068c4874e439d323c340bd8eb89c83519c5134e3f88ba56f271ec79d1c1538ee81f81c89c6f3bb478483c91df538d6b9082ea9c67026c04e95269c631e840c6932d0741384e1888e129c5b38240d04e2b821e384e88d83a09c1f4bac9b991569c1b4ddc1aa97b69c174eac628cdc9074130a66148c81185213846284e098cda19fc1314e05aa4e02826ffcedb0dc63bea6fec671250937ee33597a69bf3398cb218dee9be73c0c733816f1be537de3b697469beb090c9364de982d237aa6eec13d16c5375e358849a9bab0b441884dd38dc63b8a6e8c9290621373677283cd1e1d06960d281ca9b930f0442f4a6585560a9c532425984b254626e3c6712d853706153969699b30a9c1b6928e8dd35c7437442e599b2394472b82e51cb136e61d88edc9b6b3c9471084ab1e3536c634686912fc136be34693ed1b5536b64e38ecf031645cc7094dab8e7262026d3c043008200f47184da5840a57941614d9b84920b0a698d42f26e634c25c1c6e12f0e138c5c14d99a70a57ea6cac4213081364e1ae87309b1f112c5de461f841a187c17a4d898106135a6c2c673309535f608088c09af705ec7564d759dc61b8c7974d738dc659e46874a619dbe3bb41e78efa948f291c5308e11030a3a0a68acd151cbd2e46a5682c290732e4441c4d65a9e64e64823855c9a9f1db46a0c3510e6134ee0f881f71d8d2e460678b909a6f50bc01381a32a39069e0d381cb1a6317dc3984d2383e607ec79f4d159caa1b8c7334d0f9db21b8c77a4d0b878a0cba1e9c3d30f8e4d6266bc03f19ad33e602481ff00e933666b282e705d23b22660ccc11c99335e01e8e0e941301145044ccb9caa3b6c0b58ea89983392c0bc8e0699170814105830a818b385c0628de098ef381c73281811c9931d602280d100e920e641c840d1c6d31be102820b0621314e70b8e89030e3b92605c2ab054e29c25decd410a152eee3378681093522768cf8735113929ae15582a714d502d605a80e497471b5cb624b25844e478c14c49f18dc22c944f88b2a9723031c710442b88563e3a5b1c76d29dd2d3e11882f49673031c0658dce965b04cc0958e9691d30aac15388e895eb17dc336872d25360c42579d50b02512bc606e850a95df1a8cc0546ab8d561d0c7df4aed8ed61dbc0cc85a11ad1051e0a394f495d71db433b866f0ed61ea4570c75b0e0d2b6e2d7984895a7))) (q (ReplayFast.packedGroup 6 0x21f43cd8dc30eda34dc249900701221caca654d3780f217ec3d092791b862f0405f90d313652f062fd927914ad2d8e12087550dc2370c9f38b631bba515c2224b638bf649e412b85fb048249e46e186e127ce125c2238a9f017702ec52b4a9f892e0084231926290fb4e3c3aa875f0bf61e7c9cc86750db639ba120c0791b861e842fd91b9014e090470946f79b8646e405383a71c2517ee43e85fb0f421d7c3ad87990f3a01e4a7f8dc32a5a47e4a6486e1271e0b2c9f384970dee488414d8e3490fb17eca7187a10bf601e43af879d1b8653248dc952d1c16384a2fdc7a10eaa1d7c3708dc327ce1e7403c876d0bf621f40a1847503422a660889501157d21f66e191b910fa52fc05f80bb044e0d944d9c3a314e921f66e191b90dc24f9c43e85a10afe291c09e944f16c600743369457178121f63b685d91f6e43cc39794db065517ee6e180790f421b849c782cb0eb638fa282c37107160e1c54f448182c229d2222c66d0cfa1252200c3cd1db50c3e336867d093906e60dc9030861737fc7814241ac6e0e8a0dcc9b30615051e1aa83a2819316042d14079828e100404e80790eda1d7c8dc80c926560684396830d049652a2064c147080202748dc8f27271e1e843aa875f0eb601e43b686e101921b6422e81b90f3a38042b7813d04820c3c22294b116ce52644be4445a14e4ddc4b9430f8db21db422e9361271e02748da94990901090636c876d08ba0c3c358809b0bf61a1c1208505088917ee396872b1af914162458e48888b1b643b6845d26c2026c8da9841285a34dc7198a991d0106e636c87550eb61db422e9361013a1e843af86b10dc21e7cbba85a10372531c26084450eda090482d8f1128ea0a7a222c75b0dc21e7c80d9721298e1d543b693610ebe382417541b988ba38cca2b942d0a0903260a38401271e1d543af80790dc206e422280c90f3617ec6ce84819e4e4e3c358876d29624ddc240935f205225ca240c6b104b2120491f88c28bf7051c22286e1271e36740a3844526ae100404e91b90eaa1d7c03c8d8e8193051c22281b90dc2100404e93e7271e1e843aa875f0eb6026c03c876d0f3e19ec33c86750db6416cab7887d0bf639c4064848f0b4216140ae903f1a610326719844707fa009cadf8e3b019117ee9c786e120b602749f391b90bf629846e980910e5e0ca2222c14708021d543af875b00f21e743cc809d23721b849c78f271bee2b4c9f386b10eda383cabd8241088a416a724ceff1cc605ac75c4445ab8a1112707c5fb14c21b8c6654df7813a53248fc8df70cfe51d4a58829f20b537de358876d1bee4ddca108a449c13086c707825e8bfb24a4818448183924dcc12c80270046619c39841b9828e100479387550ebe1d6c04d876d0be21aac41583f5090206e49b080290f3641222fdd3f31ae63b9a200c14700f21db4370875b1b864e3c41b8f270802050c9b691b90bfa17ec3cd8e091c5b4d5c09b8a569c13050c4af875509a2134c338867d01021194a4c8969208248fc01445fb8f4216949b686e10f3e447436d905b0bf517f60a387a1080216946e191b9271e050c4af8f270dc220dc3ad80790eda1e642fe85d50bf655ec12082531c12359c20e4e098eaa1d7c72084d512d224ac18645fd828e10040a1936d0f3a370c8dc813726ae291a200cdc3028e4d9403c81470ebe1e843708dc3106e10043ad85fd0f3649e49c78e091c9252646e1879b1c921db43af94a92741382603c81470ebe1b84200875524f24e3c9ab8d8f1b3b59bc82d4d8fa952377452b45fda71e370c370879f27e219e436d905b24f24fcc2fd89f126ca1b84994859913d61cbc66c9031170510063708dc3106e1e843aa875f0eb6051c03c879d0f3210022fdc59d18a110066e193651b861db420085d50b3a46e4628825329d6028472094ca88034ca43b684010d5649e42fd93570b4a43cc6ce45fb8dc216746288f232af60c2c3708c2913d62e0c1b68f771ef217ec7a3440188020fe49b0430fa0620c2c3968258828f370c0a386e1271e0c3cb3782c8861f01e4187876d1c590c3e3af938f1b8601e43b686e11b1e112c41b93e70ade17f416494d1273e0c3ca0e45fd80f2370c3708d8f106e1ac41318221271e17f49f3845d1c1241e43b6844b0ade04f402d898b028e1d54b4686e1106e1ac4131821d044217f49f3845d1c121db49c387a1117e168482796409cd73b8c77f83cf1de1363e0a386e100f2370c9c785fd0eaa1db473586b11b1e118424c9457088e4e1c343856f0592088410e805b117e4ddc45e4d8f9cd61ac46e191b9028e1b8403c938f0bfa1e7c3d087550eda16846c786f728ae098c6ee82c92932434cb308a569cd701e43d08dc32372384e2d28df88bfb1b6c1648dfa828f01e4370879d0f324e3c3af87a1028e19b4396867f0cfa515c70487eb0bfa40c40a188470932370c73941478eda06843d087551b861e643ce876d2372051c2d285a10d6240842c0904f1b3b536c52341479b8646e46fc80799c26051c3ad8079036a515c33e872b1b864e3c6ce814329c60444a898091003a38126cec6e1028e06d433a8e130f3e1d7c2f9875b00f209542fa98330cfa1cac39683111b3a112c9c8856f09b604f402788bb0201367612781b50e561c7c73585a11b39384e0a3875b00f2515c3ce8dc30ebe39f470995fd2655) (q (ReplayFast.packedGroup 6 0x11f406e87250f521db436c83e68e4b23fc370856b03824e44578848d08fa03743b583970f4222841f386dd097612fc39248ff8dc215ac0e093911fce517c578847d0f2a123406e80df07ce1b7425d84bf11fe1b643d448ff81be4e843aa81990f423b8c7968e6f073253a4392880f808e15144ae4725878e419a1f3d4cb178107063ad856b0dc2203c0e087250cda17c43969457061e0c445de850100d63f9c1f38af48e4b070440786e10eaa1d6c2b588ff072e1c940b08fe70a0123fe0e086e1101e1ea46e888ff1daa35f247fc5d329c20582392c1630f0a0e5cb3681610a2e118451b951b0939070637087550ad6070433687250e5a1caca2b830f177a140402c80d716c6152447f41c18332203c370856b0382142c28080d714021ea46e885d71bfd28060cc88a11106295a0e0c1990dc207043d48a011bfe37462a2818c94031b842eb8e811de907060cc856d0eb61e1444188a114ae473c006849d1d3a070483748a18a8a5de2441c5412ef1203e0cc86e10ad6037c767880f0a16140406b8d671fce05841ac81990eaa39c481c8882901f3b3c06f86e10eaa3a949bb880f1d02020c7f3815e901f3a947678755101e0e8445d8e7106b22802407cea51d9e037c0cc87550f0a203c7f3845d02c2127473888a111071514b20480f8f0a3a9476786e10eaa1d6c26e856b0a124e1402c880f1daa0584ad48e71073223ec0e28dd10939203e3d0878503321d5406f8ea5029a1d6c2b5855f06d6169c2a085dd207239c42c682cd2a661274a8d81ad1dc6203c1e68ef0901f220c407968f196e30445d9834928f661da407c8dd11b6203c7e9834917d261dc5bb48838bd23a7c4418881101e3f4c1a48bf130ee2e0277ac5490f3a291a767c199191d2d8e33e86751d9e2d8a773c33911753b567f389710a013b3e2a584da9d97050c995839b16d93b1e3b581a08cdf1d540a1932b02220c24012951b061e0684337868109393a96a2b830e9d4707041cf4e9f8bd23fd4b474e9da8a650b428c855c9d2b111ca904e8181ae4f9a73fc2d1073939f6269917f1ce719f433a84d69ce31dc49524e6f8dc25cbcafa85ad1815228625f88a09c6b583c0da8e349143515c45092a52cc138d63b5937700fa54b41cc816497832f048034dc79c6a371cb9c4e4f8d0a06ac47247298e521cb40d04d3b9a763b140f98ed89c8b0ecc1d78b0e9c7f3bcc1e78f009b9b37347794e3ba6ae4ceca7594bf08ba5f2271acdc704c219ec2684e338bea17cc33e8675306938a63358673052d384e7988ee50dc63c92707cea91d7a1b8c75a4d0f9a1e3bb2705c2a7055629ba704c2b5056601d2700c059106e002a239c4731bdd06fe0df882a837306e40e64dff9d723a640be8f2c9bef03c40b244ab89563cb26f4c3a3074209541884de184aa0c4445d4d3d8a2234f259cc68d2a966202062cb39018912ae78e84ab1c49377675a8de91cbd09e68ba82789b2700646c9443d887a536426a4d9d8b16579a6c7c2df0051362603e835902b935d61e0816097831ac4123868696cf1174abe4b638e3e1cb439588fe905f20bc6a34a7b8d62098a53cc383070e29ea4d6ce291d7a05e474e498b850a447a43ece451dfd1326264989a85d7093cb1441c39d52385c0bc8e8883533a5471081791d6905261b283a281e7070c4d740a385f2489203cc079028626b40518b630db201e40a1876d022e04443a2802501ea03cc809983309a219f40d0407981461b6403c876d0dc22f040a4887d089606a46e1856f13161d7c28594c31f2e1d543cf82eb14f252a4ba342eb88ba1b643b690d306ba0d7c90d902723ba136a0d4c149014636746c780a30db22f0443e81491b3a1e7c370844b1b86142c22e80790f421d6c4c58d750eda136c5b3951d03524e34175487d82922f0405186d90eda1e846e18d8910fa1d6c03887550f3e58e4309808324360a3cb3a8e4f2d1936260a48bc1014636746c48d8f810605840ae80ff305d362636c942b02c1184ea15861309ad26cead491a702be23946c4414980f2370c0518bc10f4246e40a496392cde4cec4d9414981462f0436c86e10292112c03c8dc30a161db44be8b67216e363c6e187a1237226ca0a4cbc12cde2f0405186d900f21e843ad8dc32372377443e80712c72169422e84d1236a1db405c933b02920084827951d0d5240cc4d7839f14e9377637080791b864e3c16591b918a31d6c6284dd38c4e0cb26cec0a3178258e26c7d24127192f06051875f178253042ea8d7d9b9205826b9ce99030a389269bcedd02f63aa25e0c79d014606645b184c1298e291a5b1c0a300f2370c370938f05961e843ad85d50b4206646284a619db637840b78e54935b112c2b7487d8ade3804233845d0b3917ee22e86ad09350bae1d18df8848356fc84940a381464e0c051814326da370c05181431782545c08840a3848253046e18241014646e43d0875f0eb61b849f38079271e0b2c2fd814723f229846b98c528147028c12086e11b864f9c9c78f270bf601e43cf866b0cf20bac09e8075088e26b237bc7a11ca20e8a051c0791b861e8412086f7014646e40a38e128def01e43d087550eb617ec3cf866b05d604f42b784471f7e272c37b40a380fa028a175c5fb0f3e1d7c36d938f27320baa120c7a10eaa17ec5b182411bba1cac048424196c601e42fd87a10482) (ReplayFast.packedGroup 6 0x15ac2b68741014615042a490391256002c1ee80b70dba291c06a8785099102de3b586e1058609442518a468147028c0b3874100a21dac25d80550dc20be436e8e950f2a0f8402280d504fe0a0c05b8a2f0f0a554c40784c70aba1cbc28d8e4e87c31b7473e84d309ae1cbc025846912b90be602a80a305d6059c3b581a100a2150c7f394110dc20b0c1cc828982c2323a051c543105501460b387a105120be42a081670ed612ec02a86e12822028c128824f073209241f08755207215ac2b68e0107ba01421f0c49b092e1d543ad83e1088e546a051c0550976059c3b5828905f21b847cb856b05861e143ad87412072028c8378a5d0a82123470083dd0f1224c473f43ddaef20f723c4ce711cfd028e10280a28513059c3b582f90f120154a088549091a16042bf88ff073239dc1448a4714230a1c1e348ff8dc20b0c5c8827d148d12362ee82f982ce1e840b3876b03421d042a18055282212ec41582eb0f0a0be41cd8399091a01467868f230e520ebc028448d891a145c4cf85912b7e2844b43448d9e46323c5c19661050e01446e089f085f3059c02a94110a861dac415875b0f0a1d042b586e1091a0e5c47f82052bc60be451b96870a8a146c91b929b003e2a7e0b28a5691ff059c246876b034226ba246c16709760154a08854310560e74bc48f231e5a1234394482b8ad6059c25d80550d5a1d6c47f824f049220ac22f48ff82ce1d6c356856b0ed612ec02a86e114ba41bc102957b145e028c54f805911fe06ec482898491ff12ec370805502ce1d6c3b5856b0d5a2974837957b271223fc1ce8225284e0efc6d24a5d88be50949db802128a6589a47fcd9b058620ac127845e8a871e1c0b3447da39652b21eec35107ba0e7222fc45f0935059e0b386e108fa059c25d80550dc21ea43cd8a5d0f521e743aa88ff09a6150c3074a5da04a0a14a6248ff8e8a1ea43cd876d11fd02f623180bc8c1f037c6a083a082cf12ec02a86e102ce145c52e82510492093c3aa87a90eb6183c2e98e5120862b6cb3685a50b0e514c24c42898512447a52ec3a72db60e8a0b3c6e10f521d7c0b385491c79059e37087a90eda06843aa85a100aa50440b382eb14ba1e7c36d911f2c8215146f04a5d931649bc5b141678dc21ea43aa85a100aa504425d8a5d02ce1e7c4c58b6294bb1b6c52e938882cf1b842b587a90eda12ec02a980f153e059a5b1c79d16c6295a394cd7d0e52138c615488397560e8222fc45f2cfd152e34690e689770154370844b272a50cc22e8d230ed61ab425d84c31cee2e4225dc6e100aa112ca19939508ba348c35687410ed612ec25f90391cee1a1c1ab8883073912ee3708055089650cc9ca845d0a96348c3568e1f0ed6038c71a88b9108e081483787871d3a127412793b70976360a71ac05d00963fe4164427d84fa0a1c3434e1f9f2e5f249814d238dc20154225943308fa1b8402a844b272a50cc22e87a90bae348c16190d3074518fe346954b1b19152e370805508964e54a19845d0a8a15242a5863f0ed61ab43a093b91b06093c0d087871fce37864958c8e9b070b0c5c88ff88c7f18fc3708055089611f4a19463f8a961524370805508964e54a19845d0c7e0b0c3d48d238eda1e6c73b463f850a3fe21eece09078d03be0c08e1c80ab1b840778d230e3e1cb4395867528ae1e1c3d4875f00aa16842e9904327ea1bdc2d294e31bc22afa02ac0ef0dc215b42b587870ebe1ea4691871f0cda515c3ad8001006219d4395867f0a5e4e4c9dc8e1f29c653fc2d085a50f3e42d437b846f117609840de800d00ea031427b863f07ba0c9c6c18d6f1a4e3c4c6b080551aa9387e07786e10f0e1ea4691867d1b1357a42d04055826201526bec4e70e5134f6925877a907f387c74981791d6520c60ab8d3c8f73410c2d0440f82c64ddc0af815d06b25a1a1f9c7870b490f762ae85170b41015602187b900aa20c441f83dc83eb07d40fd81eb062a3cd21eec3dd07e6103a691c75501de1e1c2d285a10ede145c69198130ba61bdc7389377074228dc032815c9adb2eac1d24d499ada35240c18d5c9a471b847ee80ee861f00041f69391061e1402354c6a92cc9343607b931a98a3145c7db4bc1928a0caa5b1c76d14bd0a961da82a491171ae4445438d8e5e0e320ffc1ff21152276349889c93c316ec4f046218ea21882578c0fd1b112bae7208e72940707dc69148b188ca22c2327c6cf2ff906fe32781be8f2b11943ca493f8776487a075c02d01d500ee1df803a85db1b04176434d8b5e0d32491c76f127d23f63b889228e5332242708c568cdf46a449585412c810f6e2d6874d245d070676e83db1c2d03be3af8199038203bc57581a10eb6343207ac5dd140503be37080f50ad607042b693b915e2142c02c80d701de1ea43b687551ace0c12077d4e30ed6068447e80ef105d03d60e093b90dc21d542b6866f01ba3b2c08887290f5203d46b390108cdf07043ad856b0cdd2bd671d81a895b7145cadf899f0b22164c045867d0ede1d544ae4a018dc21ea2495ce7102c123fe2698e7d09ae012c4954725aeae16ec56d448d8b765d5a0e0c1990381059e3aa87a926ee059c1aa835920721e7a0e0c1c118a10f9e7f8925c83630ec40d841c18dc21d542b581c101ba4e447f383e71c6a49bc23ed4f30f510f9ea2c86e10ad60704578848d2722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d54add86cb076a11a43b2881793aa4c923b2cc830e9a26da234c1992db62ec408484688e970b344c24715888e06cc230860f0a2e1dbc3a596db179e2ecc0cc81a116c2042438a474b8c1e111c3ca8c890366103c2d38c1106d60e8c9ea87df16c1103e23085170ede16641d083a30e8a28dc032840e8c1f06cc223855f0a5e183c3a5977f0b760ed43fa8fcd10fe3eac99290f92196260c648474b8c1e06cc223855f08c21e542dd83b50fea1d2c5e7965724aa432a3a5c5bb06d61d2c3b247f5876a16ec49247658abe618a3a5cfab0a464c945f1460f8366145c0df96db0e9616940cc8ee30eaa1d7c30796a71de11d2e22381b3037e145cb6d876f06d6157c230879503322f3c3a592c911a61ec43ec85e50b4e16e42cc922917251d2e0d096db24a22dcc38ac3b108d3396c3aa860e868b1d54bd742f98ce219e457041bf910606ce223856b037e06cc17c87a70abe0d1465185bb08d243e4aec85c5994e1eac5a04469a4aa328a1a2c469196a171c2648c6511ae1e5465883451861132665a836b09910be622387a70ad6111c0df81b30b8a0be467383b50c3223247d59325215631e446b8ce28c330dac96442f98abe16ec1da88cb124a157c63e88d705f233ba2e2c56b088e06fc0d984690b8e0ed42e286190e1f402c96988db0ccb1984aea4619990e235c3ca8d0118aa1afc3a692068b8b15ac22381bf036611a41da85c708b24b4c28886650e9a34044aa87d316be100c5f544698abe11a20d9c55f036632dc656870f0b5e20ac9eb8acd110216763d688b283670dac3d381b283b7042473241b38abe076c67a8ce92592234c3d885e50bd6169c2dc84dd18fe1b3c3ca95210b3a06cc62741db8abe14440ed8d090e6e150c64487950c31150e39b85110b8a455440b88750d26216467e852707da18320edc55f0b5e47c444d8c970f2a21c462f41bf888e0dac2a181bf0f4e076a17cc74d1639076e0ed8be920b2328a0edc1db17ce3f6465541dba0b22fbc264874a837f150c22387a706d60be40df8bff19ce1cdc0ed8c7911ae1c5435f8ce283b72ffc67383af0fea27d47e741bf8eca15b42b5836b0abe21cc0ed81be90e71fd422c83b525a6303c7b8887285f30dac2af82f90b760ed447f89258bca1ec497448ff8b76157c602852330c5232e3fa84ba85f3157c2d682f9076a5c7c44d893b17a50be63ca85dd0b420be22a1c44706d6157c2a18bf1196e32b4364870f8f4e3322364c3ad0b5e20443878c008a87111c3d384470ad60dac2af85430d92342460896cb19d11b262af86c9180e33d463f87370d9e1e5460092c90b3a313c2d388d30f6217ac26e95210367183467583ef03663c5c31a91b901a655fa364c55f0d924b249ec88d28d93157cb8f8c1e8a870dac25085431a1230446749757102e0eb432e86c88a87150cb8f8cf50b722dea2b9c77b0ae61de2423c739172d0be62af85ad1ed21d7c17c482b872a2e74407c5e511964a323a5cbe717ae16b446b87950c0a2f1c1a2d07721f106fe1b58511037e1cdc96488cf119221647d5852707da18341a283af21561d2c46b8cf68e97309c1f78c80868b5ccc5e641bf98aa303c51c8c870d9e235c68085ef0d7e1d341a28cfb006a1a7c32481bf0e0e13ec03a43458a221cec1f7869513f21d2c293834512f2216a0edc6a30f2a321c5ee92c9075e23247d590ab19061f4c365864503b6257c27f87068f2b1d6c3c44715875e25bc3bc87150e9a23246718ff723225fc45aa47898d465d920dfc1bf1d4519be1d597f08c33315c34c8777119e216429383ed07de183467e433f867e01d22a1cc07183e44f4b8b44c9a13e1de446490cd091b3eac5b4444780a2157c3aa87a90f0e3b1c24683970332128c2648447053f11dc14f44c98a2e5a1c73895f305be0b84628846d08d63804014447788ee398a251c19927be398a246c7a90eaa1e1c3ad805106d6157c24696871fce0b3425184c7181a32141da815128a24c92263cfe70332131c1d78f2f1e1a0f1c191937b1dae14c430c8b1c898f02ac5f084bb8bca3fd499244a39a0e307464a83ad0b7205441a488770bc912360cc87a90f0e1d7c3aa81610ed63b1c7718c8f1de25a9c71d8a5f0cdd111e2238cb2853f559465485e5076a0a7a23bc1092e622e9a234c3b5053e4f5a223cce50faa2eba1bdc36b075a0dec0a8834915f2207c1cd87d9260d0f86028855f1a0e345c66396bb11a61ec42f283e101560d0c44143e180a2157c68b83e1198d0be67b783cd05f10f866838bdf19e50be62f2829f8f6202b2141cc1b2e3e33c213fc3af07662c7a11ac01f2785083673c81051cf502de5f68c0d2592234c3d885bb0bc9028e1dd8c1a80ab30741db8b7080a3015402880a30ad602dc11a86e1036a0b0c2f885f322ca50448a1875f041a2de4575420d80020fb42f88d63041a30a211ac00107da19f43368787092902de02880552822028c5008e6d00020fb433e866d157e1254c078d888147028c3d0805501c6112c028872b0dc250cc05185d7216a2494a79800107da450c396866d0ada211c05b87b9177a093c5b6816786220e9a05bc8bb29c631ba051c6e100aa112ca19805101c600041f691430cea19f433f872d0cda28040da8e1f08ee0b0c67c8787177a3b2ca5f8311046a0a7a028c1670f4201442a18fe700aa50440b3876b0976) (q (ReplayFast.packedGroup 6 0x594b6d941105720af415b8887016e282449781a113da256cbae89cc8573025405187a5057205962b5856d0366006c05183a306d60adc12480b7125e00d451c862f147e469451640a3812a0aec00d8051146a06cc150856d0ad630341d18e092cd62d7204ac01b00a2028c04a83970f4e32cc6728baf0faa1e8468340958146006c0b280952b1632d403f8ca306d6171c1da84c918ca235c658918921561ccc83b83571861025600d8165073e012451c8a1b233a28c43d28095147d0e7e0d9856b0ada059405b87a5003605941b5855f073e0fbc6738ad9076a1cdc34d8619231223246718fab11ae609c63c43ef8abe006c0b2839f07de186446490cd1f56171c3328fb487df06cc00d80a302ca157c1cf94110ee2470c1da83ef0bba168479643ef8d9e235c680874d0d7e481c62a86a30d2e13d422e85472aa613521cfc36b19d234242a18ae90a221cdc6449203119e216429383ed0c1a33f41f78c570b422bba0b2c0a3003601446598ce502ca0fe468341659a0a171c1da870e8147028c3d380a3036615b42b585a101ea005400b8165013e0444a088c8e8147028c2a085a7003606cc2b6856b00a20dac6068cb319ca0e7c682876b0e821cc416683ad10610e7e0ab8a3514761df457290fb1c122d72144d1132a81028e0d9856d0ad6028ca088289016e1e9c1d14289808e011400a8017153d08fe022804b09a5028e00d81b300a230346728155014650443d08d0702c2171c75d40a3803601446728cb3181a0dacb658d0480370a243d38289014606cc2b6856b073e145cb6d83e700b21d8c4cf801b0ba2002c28186f31f6e0d6c80f401b8ad615b40d9828901460e7c28b96db07ce005404f801b0b4a0e9c2308771047e0924add86fd006a514c24f43e7816e0e9a1cfc2890f4a1684051877103420a240d9856d0ad61d543829411073e002c05b83a729c20b4c6378a092c810f861da8f0e86af1dc4ab18f0706ae240a1cfc54526590a7e47284d68513028c14487412f5e028c14481b30f4250441cb8771034201442af8787053e128a144c0a305120aee20787a88573145cb6d83a68513028c3b881b30ada15ac028836b0512093c0d085a128221ea4647926f234e5b94a798e09223e0a0c7128f2d030a152474c4289814606cc3d482c321a653841d340a381461e84051876d03660684a0883a10746093c144851703190a262d082888147028c3d380a303660a842b6856b06d60ae4a0883a3057a0adc15f80b71412257c1e380470c5e1f4c1d7839f0576267c2d38fcf029a291a1cfca3d14a10ae605181b30ada15ac441836b0abe50441cf82b919922fc43648cac873f0af415b82bf016e28241e382bb936a011c52342b986d60e7c1f092c911a61ec41f3846905720aec03a86c9145111a61e3846916b62b7a234d2c9119e216439b85110a4e14a41f681030c1a272a1f3d3d7180d0f8660f8cf515f614440ab85af075a0f9c2ba437b85720aec03a427b91ae181207ac3a3016f0af415f8074814706cc150805106d602dc028856b0ada06cc0518741282203d428b968704f6157c3ad8787098d09ee1668a5b183a0eb41bd83dd18ba06fe2cd8f0c81eb06cc05194110ed606842b580510abe05843af87870f0a323c23b957b049e50949db88a106220b0c01086dd0dae1cbc07a40a383660a84028836b014602de6638bed076a06fa051c36b00a206cc15080a30abe02da051cd171836028c0dfc52321a102de1f092c9016e148c46441b383661e9413d81bf03661e841fcc0511966103c672836b1a0a1cdc3bc88c9219a5af48db8c8484f706cc3d281b30f4206fc0288cb3181a0dac68296cb04f633920dfc1b30f4206cc3d281bf036601441b5855f081e0fe46628ca90b5e4f5c440909d0f5a15ca207c5170ba61d5472843f9837e06cc028855f0eaa11a41fc94f31a9e14348f9840e88d346dc14143f987f2103e678924b0c310fe644d91f119250a0e2d785b918f506fe0d987a1036601441b5855f04f606fc3d28cc517da1b24654427b8366145c2e98763081e0be44b083a0837f06cc3d281b300a20dac2af81bf1ba209ec96488d30f620fe41418447878a4eaa141c36b259223247fb80512d8e1f045ab427b80a2157c14141bf8abe09ec39b92c91192234c3d883f9037e59bc2d38c00837f3fdcb6381be87f34f5c601427b983633c45df85af075a0b3c41841bf98062e9ca5d8b568367111c3d3827b0366145c223836b0abe06fcb6d83f9196e32d403f8b970e721ddc8c488c919623eac46b932518c90fe628b96db074e221c1fc85bb076a24942dd84bb18d10fe66648b9d18d616e440743458d32137c4e7427b888e1e9c0d9834504f50be628b97cc84f706cc234977f0c1e145c3b7844706d619641da827b0e6e205c5ee8c270d32462430a8c8323222cda13dc56b18aa303c64386c50b9e09ec5af91911a0217bc38c88df22b64ab457386a52b62086c1fc82f90c1a513467d92a704c109ee22a85cf0d8a0864057827b1a0217bc38c847911b61a547e98cfb0e965fc213dd19d0fa6073c201827b100612ca32cc1b308d25dfc307876f088e0dac6848c8918ae304439b8699075a19643bb88d11192210cbdd8b610e2a56c46b6471598ae0fe417c860d09ba20b467e44698c1e06cc28b876f088e11843ca8715037e5b6c5e781a1074e) (ReplayFast.packedGroup 6 0x211a2c9c0910b2520ae3a193ce85830894160447b88f6031240bcebd02d6399a401cc8f0f0e29d23f5c39926511f9e1cc923a8fa30ebca2890ca8f2b086428747659e0e523a16ac3a107460b540db83108ec7166c84d474b86aa3732394cf2d0f0e1c5678089f71be11c3e11482df03550f4e01e83d28c47166450a970283eb188c7af41f1940607d47a181f11eb91bce3b786710cf21184b19417d9d5a05f4746417b82f63c3a125c24b1d5e062474146c99c36060475646658cca1402362ca0717811aa65968e6083eb07e40fa469780020fb455f42f7923a165a0e6c0ff1b3906e60dc82f703991a5610381c48ccb3664ba293808cbf01c403485088cb3351c0bf8d1a8c9f1c7c3b0463d8f12193c88397368c4718f47a28b4f1c05187e1fe86a9246d186633886790e0d183e0bf8eb880f701ec99d81dd0051178e32286388007134400184d28ae709f41e345478f5e0084a874545823a1ea22a1cdfb2af11006339867b0e0d092e0be81831d1d07be0f7824b003e557a15ec2bd1dee100477445298eae04eca7745278e0a1ea2288ca4f09ce2b2c2b08ad48a0f01f46fb44ff93ae33542e58c8889f335cc78644d7955627bc57244c981ba1f449208f1082f73aec0bd8e9a898f1b7452144bb8ea61cc2251c1c904b911e606e936483671ca40d9427f83c60cba02ac27f00a911de3a29374820f19cc14c40198032041c2ed89e71b950066083871f0cda1e2c33e872b0b22177c3d480190e3e19b43c584770a0a355a23bd0f300020fb4577846908ee1c04b77447780020fb457790f30cfe19b4b178469037a1cac2fa94b10fce253c1a084f909f6537a234cd2d00fa1faa227d3231bf1102e35c8506820f102c083440fa75a25fa118c2311d91102e3b5811d0d5e1ab43a0840b25d650c409b83468817102cb498e4888175744a408df8868f0b4419c97b32585041e08387a885731ca46834107868e041cbb88efe820f092415c88e702b2056c1a388870bbe56fc01481072ed2102a083c2df020d0ae61a382b91a3e3bfa1fcc69b26910c3e7e987ad06f90ae61fc834704921a9418782b90817102c4eb8f008817335464485cb1e010ede36882b7076e5672187c3f904921dbc18743f9868e5d3a1dbd3572bd90d1e124876f07f2239c0ac83b707de2484796834701890ede12483b707f2239c77f81590ede244c2c685df0d9e102c20786fb2aa6251cba884d51e1a59544368d72881f239c3b78e6b1dc61d5c6c9965e88171b3c38286f9128e597c771433f86820cfa1fcc3b70a0a3bfa1f7cf291e5a178479143e79c7e3b921eec4ff09fa01d21e4c0712fed0ede12483b7110e177c4f08f2c876f3bfc12483b71e5a0f241e3821b0576275cc3843c9acbe3ca477185e10e0a3c8a1dbc2490ede177c23395b1073f0f1c0d88f0c86af0874014434788ce2782187c5df08ce56c41e381b11ded0c1eb6a96ef22ad0be69b58760857b0af41e583c91db10af677583cf1db90aee3b790e285731dbc23396f50d9e164407f97ac84d706dcb9342498bb607ee4f38f2c83db0e2cba98c0e830b389c0c28e9a818b1bbc06241e78d4a42ca040d4bf014a1f4404084d682d339946f881691d7506ce62e84df192905963118ef0825b126c3778686810b035c04240f583ee07b2062c6f90d0d02de227844b0e0d025636784da80370edc32f400d8ad6006c395800d012a42d405b87630ba21e1c3d3830f00150256006801b036a15ac33e872d0be217cc2fa8051016e066404a87a721e600647f395370eb61d7c29894e3073a107c1889033269502de006801b0be615b42b580510f4e1d6c3af87a1016614c43a686bf016e32ccbad8ce4816f06640598001006216ec6b78d551ad610d40fd85490a8e177400294771a6a3584250812d081502563c3800d803617c42f9836b001a025405b8a3913da28b451887370d261e9406240b7816e516400d40b7801a15ac00d946b0cea19f433f872d0cda1c7c2b685a10b4a1d6c3af819901ea09ac0b2914307ce1c1405b941b15320c420b2c5a50cea17c43368707091646649958309072a187a04ac01b0e5a02540b290f30366005400b815d06aa45220d9c01b012a0594006856b0ada00643ad81b282cb006c04a819902ca011c022899f0b0220ba0b2c5a50036003404a87a5016615aca3586750cfa19fc396866d0be61c7c2b6836b0abe1d6c3af80f502ca09ac2d385d106d20ea40f385e309ba1c1c55f914307ce02dca0d8b6d0621079e440887f0f5a3eac87c8fdb2182324207ac3a3074203d4383848b09fe09840de8074836719d433680f50e0e4ee46b34165933e09ac82140c5a31202ca006c00d05760252006c01b0cfa025400080310ad651ac33a872d0cda15b43d485d32bd24fd417c83a30eb61d7c0cc94e3117611bc1178de9062234646b78d551a4e126412481bd086a079c098800d018a346c01e80a3a29a01da04ac01b0b42516200dc0a30f4e025405187412d0e145c00d81b300a228d40b283991ce20d4448b82c31fca041449841658146006c0288a35012a1d04b4382cd0ede06840d9856d0ad630340b2839b04923824a088b5d0f422ebc659873f02120c1c19983ab146a5a1c28b83dd138d059616181652f1e341a0b2cc0d15ca085c150836b075e45841a340a3812a145c3b7801b036615b42b580a30f4a))) (q (ReplayFast.packedGroup 6 0x52a2027c1210c9e013c0e3c48b2031013e04781c7024200149c185a1009e04363ce903c809f193c39587a90ca2194c24385590bbe289c027810d18e9071e1b581210c9e169c00281030e5619fc39685f30bea3f441d0836907521e747ee80b30ca2071c46d81d70ab2107c265882e83af432c36387930e9e43e445441c78fae05da090c0050cfe1cb43368141291a359c0048da1132a0c043c383a7242a38ac130801d0f3a3f7415b82bf017220ba004c005001206d419c8a9e801319fc396800505520d9c19c8b78800b06646b3812100121cac396871f000a525c0e387870b4216940eb8761060612e42aa9547063e0c8421f84f711dd0c0e00294970e3e002409081c70f0e16840eb87610b4a35ac33a820f1dce1e7a107c0b30f52149c3c489d683af19fc396866d06ea1d7437f87bf288a083c1048a291141071e002949700020fb433e866d09320fca002c12100121cac2f985f500622c346de85570d523184a7d8425094239cc71d933b297e53ac23781670f524fc414787f10009059e33a866d2fd90486004872b0e5a1c7cb818ad31abe359a004cd67001200c4a4b80e79aee4662018cc8d036a2eda004c00100620fb433a85f10bee00242c094ff0b3e1e9c0da87a10d2e52fca969575161a01f403580c3286a1aa418181c71b02039c0b085db239214bc0eb8db31a690026395919915a61e1c2d085a50012340c2e985d126ae10a4327916b0ab2193c569919902ce1ea404d809d118204844b1442995a6466433a867f0cda1d743d48707049e31bc0a4400988de2b4c8cc85f30bea002432794fb0852196633f872d0f3a0da46f44429945600046b18ad323320fb42ef8a27297e292412a8d53019e34ec6938d6128de10a2004cad30eba466400485d50f3a1962004c6750cfe19b42ef87a90e0e00241278148945319f42fb85f502b6249a020cc5528850016020800489db4e0c6ff42578cea19f439585f30bea4e0c2ab94fb09a2095a002c00500020fb46c0803109da36ec69f8a288083010401f8d3898c300041f68c6082cf1cb42f885f730fe059a637c31f105d31a602f80590a15317e51b878a98bb03dc4b94c55802e016c088416f9c0e05bc6e74c4d82c24d8c81f4659a6ae19646ad4c439c8a2cbc1d58bd4985711dc2a7903c98533edcbc24c279756167a600c54f2db5276e16889db26f92f065648bc097d712142d24be18afa16825efc00107da5744b07844497af177462885de9787585c76d4a87950e3ba25e0c5db21c2177a5decd371d112e867558e1902f23a2a5c8d3631f910806100832a9717022c2c6815e8f931eec3e480b097073bdc6bd8e8c96f7007c00a801d044225325bcc96f1aad2dce0bf8eac96e31bc473b4b6994ea16046fc4b638916140221cce391d4205e475f43f18a4a0fc2215c439086e10aa5adc5f30ede119c98e4b5780a201e255ecabd1df92d3e36686cf0bb92cb6815841e95f7240c1b44af9890a54a47df4aef86aa0e72570cfd1265634923f7c7ef10092b7e39087270e565a4a56dce0d0aad2afe06d8abe95ab37640b68e82957f0334b1946398c4e18e254fc117022a01a4a80442d81ba10b254cc6ef09912a1e5438de2934f269c7744a8782da3aaa53cc7890d461214a92904693ef3bf44fb8f0094cb17846c84a5f8ee25d0a0f4cec31da207a47624a15942a280a379c67d0de529761c189b484b73c3c2f08f0a848f091c12d868694b7374c3b0490b8ab6012c4854a3b93d60ebc0d94a378d5e1ab4ae842e78616343c1738d149437178477046a9965a1aa40978e4a886b28b450d8f93086a3e0a517c02d006239724fcc9f91df528b621b8a2c945728ac51740bda08e02f424c806d239928d6016802f1cd102f6b9a80bd093128be77781311cc128b621884391f1128a62b4970108663e1a50dc43308763e1a0d5d57b03fe06aa50ac715130617846f6816f1cc128261c59146826739640998efc940f010401e8e2e9407376c4bc49a7934e395a118cde504623b6a500d461022e4caca2d9692936f06d44db41c58412071215cc21d120906ce0d982b893f33ad40b58e5e92df0e0c4b74817902e3c0a091c117022a4cac09149f78bc23bea4f7ca65150d27561b88a78936b26d4bc349b7843e1abc6fd8dfd0d0d26d65c18b8a819b036c0668482931b313426f8c7a930725e44bfc4dd07de1e1c78085e11df925e679187871df525be1b8838b16fd1ba615586910dd10bc61d982f0891b138c2f3888110fe4274246484b8ea23482374c6e90bcd196e831865b109524c64988c2309ce31ca498c4e326190ee6a4081150a3e3eda144c3b905125fc2326c93115bd0fde3a1864d07ed257e022804b0129256e87c8c4292ab0294c0280a6929f0a8c56a4947991e0d54786493b87665d8482688969263024c627492f804e1082444c88921112496b7989ae92430e0c5e148ff84320ee49a848cba70629d245cd3031171195e07d95f88b7f1d3c2df85130cad1da63b482cf0e7e2e82450c2610749220eacf8aa4884740ac21141df8dae077c319487583c65632432c7512b1a21949d54277875609da439c98d2d0909663588259093121c643c88d325e90cc639c8d8a84030804198486d88da11ac3f68028908f5bdcb1042398d1e08e2421c33907361cf2176c40905d920c60e7905e8a7f046429f482d8e6e) (q (ReplayFast.packedGroup 6 0x11da64bc00128313256000919499230004bd6427d800209f2096c001025924ae000892a991300047384c83800258ca640c0011ced31f6000970698f700046fa4a4580022912579c00115e529560008a54964b0004592470d80021c3250ec001143926fe00089be937300044dc4969800225a2253c001094d0a060008280899f000426744918002124220ec00108391ff600087fc979f00045e7423d800208f2042c001010931e6000936a8a570004295480b8002202a5d5c0011755068600081a098e70004c4c4c6f80024eda636c0012aa52576000895c98c30004b434c2980025c9a5efc00130112de60009580929b00044a64b6d8002429a586c0012d252bee000975095d70004bbc4ad380024f52524c0012ad528a6000974c944f00048104a2180025d12496c00112592836000939e93b30004b4149958002407a4c4c0012b61221e0008886927f0004add493b8002558a48bc0012db5243e00094ca896f000425b48ff8002535a475c00129b523060009376860b000418248b98002539a454c00129a91bf600086fc914f0004a1440f9800203e2450c0012741222e0009386831b00040c644838002120a417c0011e212056000904e8fe3000447547c5800241023dfc00120911e2600090788e63000481c472d800240a2343c0010d0d1cae000873087b30ccc1ec471f99525abc5a04711871649349de470987065aba381c74505a62bea37fc3bb107a1cdc32e8663127d1bde1da888a85ff329417f8ca68d53054c4c446978e124a4a2a5c1530a951a3e1b989d8853f1b6414f467f815643e233ec0010ede11da33ac021004e11ac45f466d8742109232cc1891d19109621289f28c9f03dc9f481288c570004a77460194ea53ac70d43f3aba20fca2fbd709217517d634f87068be7171c0a992708be3052c93f862a87e753ac1f9456d80d204a22b4c2d10659004e01180128aab1ae4aeb8d8c8a97171c2a544f182a6170225cc5c7210621e497b44878e5e11f61e3828f065911a688f800101aa11f205dd383022e0454a408069003a147c60b80ba884b109438a424b9df6092c6f9444b88ce5b6217cc00105f111161939799078d10a62b4960484971b8c530417b849605ea08fc001023d10960c5816f82de386a077c0ef0846060c0c58e10884703bc75d817f1c4d03be78780ef1d5d0fce05280a7003a01a40948a5685bf06c44f9406388ce3fbc16f806286eb13446e386d503f90c8600094ec86070004bd742f780024cb216bc91705ae0e82159c0010b0a39c2129c2532c510a266c68c3684af00041239706841f1b1c47f41d78d8e0a220dac6c71275059e7cd842280f7011403d412185ee436a086c5bb07c103b638188b8813f1af404f40e78d1e229a068c049121d02ce09780ec8077147c01d409f8756414a029c3bb1419013e6198c71186901062c091a68063112c9ca40098e021ea2002c05f00b2140a000c199000a002402080d1000200c46b34041800a00240a18001089600342b7400980020024a4b805315a500266b387870b4200143af8009008235ac8cc85f3001a0004395872d0bee1c7ca60804f0622027c0b386f6813f00143ad800d041e1692027c5f30bea001400698330cea19f46f580b313ae136c0228a29074101060738009806200066b380050012003402794e31b42050c08b856b008200041f6872d0cda17dc3af830d2aee01ac94d81b5013a1692004c04f000a002404f80d1a9c6368204fc0d100130024002804f29c638cc7164009800a1d7c027813700124cac086809f1b41043600480d180020fb433e866d09320fcc6b3409f902a2bac08685de801300143af804f0286010439685f10bee00240888dc3003a2db40eb81b5026e19d4336809f0e0e04343d4404f800a1cac33f85f30bea013c090800d0ad615b4a4b8ad3161a157420f8aeb26760344a5f8c750566539410394a88243013c00286750e5a17cc2fb8e330242525c6b391991ad653044eb80b30f3e1d7c3c388bb028e0c440b3c1bd1c610486002804f1c661d7c0908b0d02ce02cc9c7872d0be617dc718416793ae35aa090c005009e38cc9ab85f30bea60cc395872d0e3e5c0c68d87111ad6279c3d2807905063212027c00500020fb4396875f0242013c0068ad32062059c222846917bd059e396871f0b024784a7f91a7120e38ec575863a824300041f6867d0cda525c6b3919909320c0a027c00500020fb433e812100fa013c09085810bb61e84a7f41218e562b4c09081b50f0e1e8461485da82432b4c002875f008219642ef8aeb267652fc0b387a8809f370c70240418eb60012004d32b000b0664002804f00122054020864f06ea1cac6de8e7322d6155409b84f118da1c4468d4041800a528c004c009009e1cac6b38da10f0e0242004c0050082013c00280090c9e095c0e38d66809f0014396804f0082048432783211ace10a406486970c021efca208209084910a639685f10bee06d43d3987f28821096186810e864304843278005009e0c841bac60128824db2190c005009e010400083ed0cfa19b424c8d6706071e1c0644121800a528c027c121009e359c6d087870c9e16842d286970f8a1804510901b0f5213043c8404f9ace048432780050e5a17c42fb804f036a1e1cc3f830d153d013e090804f0cfe1cb41b385f10bee2de40ebc30d267e) (ReplayFast.packedGroup 6 0xebc8c88cb10d7e0fe46389057158d131e2868aea8837326c5d58ca2852f01fc2888cb527525e544648b43052e32dc3d2807f0a2232d49d488c92f2a2d0c14b8cb7098e0b3c7fb973f158e288461883ad13a2199c659986118ca138420d45118f420eb42638cb713620aba263cca302ae01fc1b683ad20b24a0c65b911311aa4ea4ad0441b98ca1aec1b682e3105a4dfc59c954911a20a841538ac710922d0c20d97130961106e05483fa880b13c464d42afa156609c6588c65132224dc64d429787763eac855932521be0a5c658427786e601fc1d68277196e18548889059168605346518fe50ede119c64d90df11b63f4c3d6837d233e2b1c2638cae84ef09dc3d28cb284ef09dc03f85d50d1e328a13bd66f0db21b843b6837300fe2d0cbca96cd054e540cb8d8277172e18d426e8cb10e8a0b4419c96ef0c6e01e40068e7d195e4b0c7b192092bc50a5e0cd8c9b0836319208dc2ab054e29a42888ab50db623e4150966f02362a3411291c900724f7497f87ab0106073c0a68aaf052e03241578aa90fe224cc3c28917074d0abe9ee85a70eda1884551841d0d121e1455993e115490a5e01c81dd044a4f7447c94b9120a2a8c55582f70e661e049f28ab282370aac1538a690a222ad41e2966f0eda0a5c53e811b055b0ce4615411b85560a9c5348511156a0eb414b8a7d02a20634286966f0b4e0f1447988f7055e0ab4064838d039e078c55786b70cc612842ea8aa910ca101408d88d3103e3ea43ea411b90f21f842bd818f0322116c08d87c88cc72abc55184090c422aa42c588a51d810a5e1d682ab0a222ad41538a692cde169c1e286db0542211c94189d102ae084c331866715524e7414d82972eee5dd455780a9039e032455184092b2a417a423c2ab0a222ad488988d526fe1f563d08ab28a230aac3ea8a8d0a220324423837117564164554484786e21ae453e82cf02a24164bd587d115521d342d385cf0a2e2abc4a88aa28fab144406482ab054e29a43ea90bb15662eac2a58aa88fab0aac28880c9054e29a47e38275154a29f43ea8aa90f020c0a288c2ab0a222aaa408c0a9239114462d9982311c21ec42f288110a5e0aac3708510902316cc3a7852f0556293ca9c4523b11223221e9c5b90bcd0de62dd83bb06f2148c20388c911b63f6a064c0c918921e8461f80c918923364594819907a6211c61e8b871022232486692b51859211e5c3966f0b4e35044d585d5108e2f243d087f1188e1e943448931139d211e5c39695222623543d08811a51a311a1e9c6db078a1d143d288111a7e1e7c62287a10b4e311c9de868d1192273c86689310baa30f469981530d1e3ae42ba8bc90a1a3222064cc3f076a0f4c5538387019231142fec8551f5a59ca064cc3f07a62a9c3eb8b29070e066469c85fd01922f223ebc3b511b25762064c3b5077e4bfc0868f91019117f62dd8cdb2226308c8c888e312b50f4e0cc83d31a721e9c2d243d3833234e41da8c3f0b7626ac6228855054a237c46d88e11262223c3d687b1277a1794623855f0ed61abc0988bc9043e0e641e98383170e4abcb1f8c410d1611944238b2888cb1b743fe89d917be292423280f1050217f21e9cc3f0b760ed442a88e10f6217942af82a50f1a607c4bf8b290bb615fc3fe4131876a215447187b311c21f8446d87d71fa60a9427184e90b760dc40a887c10c8221441ea819102e60ab409883d29a730ed461f8d390e821e9c622885511b6238c7e987b31a762a9c816923b170e0e64b4a8bc89a770e1cb394d39876a30fc2dd878d188e0e2c7ec91190aaa4bdc7968f0d179231143d885db0bbe0d4c2f28887074e2f042af86f52ddd33663d287a1188e1c446224c238686308c5948cd90f4e311266cccd90f42312266cc6bd054e0eac10c837105e5308e6238bc916520eac10c883d1859204669c8d3b170e1e946228d411a8e2f2440886d90db6308c59480af19b2447c71c48119a762e1c6a38bc9059e35043d28d390f3e30fc3d08c471dee2044ab48c3d1ee617544984d479a762e1c6a087a5188a34e4b4e8aa7055658947af4d41870a1e846234d3b9a7634fe1c38371154e490c5e44d3b9a72066477b4d39875a0ec45e48fc71651021e9228087018127761d689dc9773138c5dc4c25ab0a4e524c6c98d09ce138c612485187ae209c4128fd31f56214269bc57d0cf934d637886869a5b162c23b4d2787125b3a1abc22106ad348e7128f2d1a43060475c4c0782a2054c6034d1fa856134c36a9832909741744254d1b8b0a1caa68cc1fd2b1934563a2862b2755343e982892a812f25149b9809704c1340e352872c98172394c1f802894a7302cb5c4087810e1a1a3a3c2a714a5099e3a382669a03424cad495ea99fb0dc4b944cfb859e0424a414cf99bca58a476d42ed8ea20bb237ed66d0ce90b0616086fc99ef4794149870c8cb327cc32c87149803035c8fc400180023002615c0011855309e0008c2696f700045bd46ed80021bb2216c00108592f060008bc088f7000423d4b7180022dc252fc00114bd033600080cc957f000455f42478002091a54cc001153133be000920a84b3000412c41b9800206e22b9c0010ae5199600086648a5300042944ceb80026062664c001226512ee00084ba84d7000413544c980021322062c00101890aee00082ba83cf00040f344778002)))) (q (q (ReplayFast.packedGroup 6 0x4342dd83551e3e3c041c387d3133e2454509888710e10b062bc892f234e162c2c08017171623e43b887a700b60164024801500ba017c3d282d90ad2002c4778985022622ec8d682c106be3ebc5b4492f91f21e9c02587d314a215e40248045008e20fc46c861b122326b416c875d065923660248045008e236247cc7a70af2005c00a899702ba33f42b483a091ef1b3434348f3822229d2478c39906cd23667438e1502f23a9a466c8c70ffa264c15588f0918f23a448882a3127922c610d82b70da2471a438c87113bd1fb61e187ec913f0f0445247ed8fda227c51448a585b2452243aca4d09c628c2438c40914a10f6e02587d3133e274c1ed89c884bf086c12f8265050e0332432c79d2c8915a60248047067215a226fc4df1b6921462c582f6907f012c0228047107d18ce02580490d9618ca424d63d0585105e35d97e6812b3f940ad815908ce17443b786cf0d3e1a1c3fe84d90452105c605978d0129211e28b876f130920b607e8d8f02b920864a78b508fe31e0c3c28df88f0311743c047d58e8a24a439547c98d62087434347a3808a012c11f897d18d11e06358868685731ac4343822105711df61c590bd27791dde36689948e371b1c3cb46eda6e612ea11cc8490472233430246e99162105cbc687908dcf086c15b959d26ae449236bc0af30210ede10e83b68d13138c35d86e8869b21c48e0415782ae16bc3be834d10f2234c7d4466f876a0eb45ea446383320432096c463003a0d5c04d812c8cd3046c9e0466789ce0a92030c90f00c10016002800a8cc7020cb22466194be324231cca57270631da310c03b1929185648b879d123916762e980788a2316140af44e1ad7607fa263c3af310513061e28874883344240f1819b0dae208411384191296251409392f88967113403488c70dda197c54d84bf0d0d10de21b939a8963016402f850b0015121e0068dc285f70bec3954195888618e4313892e810b13040424139827206521f2c02107ca381222ac6a516f510163508afa869f05544e180ad0e261c6c43c906b0cce19841a743f9875e49621ded6e123510eae2e3818e855f1cac18d8556852f05a4937871484a71b7436b9046819b2afc066825284f30eac13c866e83ff01fc65b81cd17d2095c0ff8b43055e2b1c15183c10f460b0c14b42af80fe32dc0e68be92e4a095a14bc1ff168606646dc425783fe095c6598cb50e222d0a12bd58b00ff0a5c65982571946171c0a987a7194607fc5a186c700fe433c65a4297855e0a5c12b8ca30b8e07fc5a1981f07160e1c65a902d158d0abe12b8ca30b8e07fc5a18841172d0a5e12b8ca30b8e054c0ff8b43077a61ec4128297172e0abc3848cb2855f095c4c3429783fe2d0c1de8257194616842e386c72196236c84e84c70d51095e12b82971969095e15782570b360fe42d385cd12e2326a157d593052f07fc5a183bd039a2fa403f838b082a0abc56388db0f5a1ddc8cf882d255e32ba12bc1cd17d20a5c23384050d9e221c6188ac7012607fc5a183bd039a2fa43b88199070e0a8c20a8cf9196a1a8412b868706a6379a202c29703fe2d0c36381cd17d232cc1fc85cd19362644658874d054e170cc1493c1195e2b1c1c192af172d0fe665981ff168607345f4981f07060e2c1c38b97196a2b1cb1f8391a05a16145754297986207fc5a186c718ca173c0578455052e32cc27084b1109219a214bc1ff1686319405785cf0f1a07345f48297172e1d1416987a70b4a31842ef8e4719da3cb214bcc6503fe2d0c05785cf077a564c618845503fe2d0c363921d11a223244248fab09661c6420187d3196107fe0e68be900fe07fc5cb8277196e0a5c65a882d07221eac8c48cb0852f0a5c65986a1039a2fa457d89ed25fe0674ad488fb19290a5e0e68be9052e0e645638277196e60a43a687ab19610a5e0e68fc717d109de0e68be903fe2e5c3d592ff2cde32c40a687a10f4a32d4a7f8cb326fe23444648899219a09dc651814b080a52e46324277839a2fa401c81cf2cde4bfcbc7858b305e326c82f8c6483ff07345f4827504ee32dc0e68be9196a07fc56382d30e8a0a5c6518c611936437c2ce88da852f09dc65b8cb500fe4eec46490cd210509de0e68be9196a0b4c3a2807f13da0f0c90986db22a61e7c0a68c890b4e143448e8ca327964eea0ffc1cd2cba2fa20e6c277196e0eec14b8b9703fe0fe4659968f11be223c0e682d100fe1ea419c84870dce365cb1082a1158e2d0c357839b258240c4a5583e6890f0a5c5cb827707f21ea43b58339196e0eec0ff8cb32d1e238c3d982d10c6a5bbcc418ac70736106e0d0903083ff17342e3841a839b0a5c5cb83390b4e09dc65b83bb07f232cc3a2968f11be223c3d48aeb0a1a07343b086351b2e2b1c288902c839b0a5c5cb827707f21ea4575876b06720b44659874506861cc447581cd0bb6370c81e832d0afa46e40ff8487205a070c1558ac68a2315f4bb78ca284ef185414b8b97031a14442d3876d06721e843ce8799196a4eac6158277026e176497589af0b1231ea30ac3f919660a5c5cb818d0a2215ec2d3876d068627b456383392dde1e843ce87990c6a32d4ac693ab18560eb413b81cf026e07342ec8fbb135e276c2be85891686180c491457b8a8201e2288d66f16860fe4b4d8cb287f3562cac9837f052e2e5c03f86151686) (q (ReplayFast.packedGroup 6 0x32a43d08cab080a139c2718c2f18c61b645b692ef1589101665582ff16820a9c35e836b0c7d0bfe17f8cad0f423f1c20282ff195a231c1d3440585fe32b41e187710e8a5c6416995c722a6343c02288c121a60664988800109f10bfe7e387ab194e1d341da82ff195260a456290750732597446d8cab27fa2e5217fd2ff2b520bfc65584050b8b043464a42ff8f564bfcad48fc706d61dc417f869f15f604342e28477172922fe45f8be691b316e44e748cd99521db434688cd2e26273a463d66f0b4e32ac10d88c70eda1e940ff8ca90d1a273c466c4e709c630bc5068c62918f0dac1b993dd17cd17161c2873911862b1434d9189194e0e264618ac5071217146529543082a2d022e2c7730b8a467a461c38b0ee6230a462c8c3071632aa461c8c30b8b23247d581ff117e16ec96a8be721f21712461ccab233e32949468d8d172a562465448bf99563f640ff46278bc2384a2a8c4bb08861d4c313855123b922c633d867301ae2052452c00d027b04f4579489f843e0e64ad5487587323f1a439d6f325d521c65d585de90cf0164445483f8d5a32443b140958f8a4852002c005012920b6002882c8fab00143ea42b9800a0ae2096c00502591066002841888cb00142324615800a1852310c0050c410d5e00283568fdb00146054097800a025a37ec0050df90b5e00282d68c4700143114675800a19d214fc005053d1c0e002870281db00140764121800a048219fc005067d0066002801887bb00141ee437b800a0dea3f2c00510cd1ede0028e4e8f47001452244d9800a13620d7c005035d1d9600289628e9300144b04717800a1c5a32ac00512b918ce00289568c5f00144a9462d800a2532314c0051291186e0028944889300142244579800a19522b4c0051281142600287488a07001449144df800a24e201dc005007512d6002892c8963001449444a5800a249a248c00529790f6e002891e8597001448e42c5800a246a160c005122508fe002890c838300144834197800a2412089c0051205043600288fa8127001447a4075800a23b202fc00511cd017600288e480b700144624059800a230a025c005117d00a600280288093001403a4047800a254c4ca40458e8a26fc2d04041a8da15dc22b80c8802f055434693bb119243347fb8872802b3b9450d8ede8017138c4e74005800a016c02c804b002e0054022804700ba017c04981970582002c3f680410a1212fc25a8c690f221e240af82c5118e070a020c2c100161fb402d8059032e0014022804700ba01041628049118e0702024c00b0f3a024a020c00b01261e74160821f00161dc402d8059032e024c00b8015008a011c523924317160104089810d1c0a523c3cc849080830104049400b80b2017c00280930092469c2c0800b0a1212fc258805b002e065c00a82c1127e401c11f404985820d0c02d8059032e024c0028045008e017c3d487410596070c0248105001612c49938509096a1ab4466404980b601640cb8045008e00143d487410596070c160804907b606a437189108597016c02c8197008a011c52382c10ee2001400b805d05960b243f3963f050e044c066880287b70b04049800500b2017c28484bf096a31a43c486ad0ffa23a2160c2c100b601640cb8045008e005c00a815d148e024c002879d1fba0f6c05088f287b7005c00a815d07b6016c02c819711b10f6e02d8059032e01140238017002a057452380930f3a00141608fdd11e6005c00a815d008e016c02c8197008a291c049879d078e011c02d8059032e005c00a815d008a0b04002805f272606a452380930f3a3f7441f804b17462d9c2ef863b0c5a166c3ad8c5507b621d430d881687b727344f189751fb2277a160c05b00b2065c0228047002e00540ae91a8847f08fc086c017002a323c086815c847f15a4089410d808a011c6478df906aa13e2049c10d012608fc02d8059008a011c0cb8a5718aa0f6cab884de821b024c02580470582156c00287a3021a17342da8a3e821b28142dd8a168127012c02382c10ab6016c02c8017002a01140cb8a5702ba043402c805f000a142402d81970096011c160855b01250f6e02380452c81043644f810c8583011c022857914ae469c4cf8f26821b1f944f185cb142d00162bc8017002a0b04002815e8127012c0238f1f1d363cac252914e800b024c00282c1021a011402396410b0e257c31485032ae212944e689c10f6e0f6c4e24503802e016c08884df802e00540ae8045008e1c541aa941681271dbc16085810b1a0b043d28017002a011402384f902ba002c1af80c4800b0b043d28059002e005431780a1137a05748d384df0b0200146f788870126246226fc7a5147e016402f82c1234e18bc4de804b008a011cb20858712be278c28184de8c5f1e9478389e3147e0b0400b8015008a05748d384610b722f3c4a180af1c4e160471242c1858222941d4805b002e15a4089804905b2011c196804522d218cc3d28cc10c5e25b408489fe8c5f011c0228a570b4e0ccc086862f126a4b547d696a88c5f011c0228a570b4e1c6447187b306665aa408642c185821e940868773008a011c52383c711620e8a160c045008e15a452b805b002e044c53a87650f4a04342ee85df0c5a18bc1bf8045008e2a12086c7a5008e15e402282c10f4e295c8d38017002a057451c804b14c6) (ReplayFast.packedGroup 6 0x10461d804f0dc2075a04fc04f008230ec370809f03ae2f1a04fc04f041e027c3488aa5001e21d461c420f801e30e40278041187622dc1c487b3178e3f1c1b5839902360ed41eb409f85e6238c3d9800f1872013c0208c3b041e2f1c1d7809f098e5f8c55286af043607fc2718c2113b20bbc2d6834e85e70bcc5e3820f9f8e0dac10742f3809e010461d86b9075e0dba13cc2f31869083e0078c39009e010461d86b9044a0b641df9723221219a43a68c34801f013c0208c3b0d721a340078bc7041e2e149bf83850e7223444478279164e08941df9109231230d213cc04f041e2e149bf88d50f660e140208c3b054e0ecc1eb420f808230ec027820f1756152c177420f8716010461d800f178e013c35c8c2d0e9e083c59382a72781083e027804118761ae4b2e8668808301043d08c38808307fc0208bc7075a083c61685b50ee606642d2985a80830e2c020804f04f22e1448b82890e222c9a144d0d307860b2a13cc04f041e30b49bf88d111aa22643d996af164e0f043d580392eea30d40e7905f184101061078c2d0b6a013c34682ef07161dec46490cd02a60102107c1ff009e1b841078c210a02138c2dc81991e4a174c177826788b21ed2107c20f0e162c9a107c3b1009e0a9c3d0877d187106d671185e11c4d013e1bb81b5041e2c9c61d82ff186a1b0c3a683b3187241cc46d87ad04f22e1402788b31549013e0078bc7255e0e2c027420f986e099c107877306e630b461b83771876003c5e385f70b7e0bba107cc3705122f1c17f8c39001e083a17fc7a7186d0a2661b82ff06fa30ec1b98c2d076a06d461a86bf0f2e23843f085cd0da20a221bec03b03190bfe61b820f05fe0dcc61682ef186e0df42df8c3886fb1a842cf8a1885ff30dc5e3837718760bfc1334373986e0dcc3d38c3906fa0bbc1c78bc705fe083a1c7cc370f4e30e40ff8771122e143428d8519041e30dc36881b5186a1d342d6852d21f21cd484f853d186630840a6869f00c211221bec7a718721d143d28c6118760b4c0078bc686e70dcc61d83778f4a30da1b9cb85076a06d461a86bf0e9a30dc36881ff0b7642ac47087e105120ddc5e34289876a3f1c97f836b029a28f40c882a1102106d60da8c3684f34a3461c41b5836a083e3d28c3a836b1e9c61c87d329ee183461986930e6a464459381ff076606d4064874f0b664a820dac20f178e1b2c0da8aa51a06114c8c88b270d8e1f4c20188d704f2308436b92d4836b1e9c61c9191164e1f4ca7b860d18661a4c8ce81cf036a032446b8279184256b48508b8517560bba0dac74f0369083e3d38c39001f0ebc14488db215630d41b98c37001e083c6194373875e0a2446d90ab186a22bc04f950320ea5a3c593874f0192430c2e78c2085130dcc1d78fd30f5a101c1be919f170a2a94619958905110e2635c83af115a3eac1b7d0ab20e65a3c61a874f05e7032413cc5a703fe25ec2db8c2083af07fc0988c36813f0ebc31a809f186a1d3435f81d7186e18dc83a8c3311c61eccc418aa5252a1c5a0ebc09f001e075c133c7a71871075e1d78373009d027e04f8c3303ae30dc3d38c39041f1a4c30b826683af027c61986350d16075c3258c3883af027c619868b0c6a0e2415382190d720ebc0eb8b850c622a941b782f283af0a9c35c836d059e0e3c107827903ae1d3c25485a7019225ec61046318ed60ce4b77839b03424b3204fc635075e003c61b869d187247f4a7b937b0c622c9c0e7809f0ffe20047e988292976620c5c2929515491a760078c370d1a192e30b8389a6f62c9a133d191164d003e00788db075e42ac3258c34801f0ebc7e987ad001e30e4203837d170a5624552400f801e5a545c2400f84ce30d41d790ab11b63f4c1b883af0e3e30dc35c800f07122a92007c76b0e8a0e6c94a92670d3a2954109800e8e3f1dac1b896d119b6220c5934717970a0dde16783772f551ade16c876b0d6e0e5c3088477258606ec2cf8709a192147438b82c109491ade5c286b70b760bbc4208621164d1ade2d686a70d720ed4aea80ad091a238c43c8c210f661adc22987fd0e122c9a35bc5ad30990bfe60c82ef8d9a0bbc65682f1117d0bbe17f86cd05e20e843d286cd19560bfc1b581ff05e22f9c6548405168223345628b570e8a1db416883390ec20f14b3784c1065218d46158ca7039e326435b888905dd1b361788be705fe05440cc81610a431e1c75c440586e61d621c4c21705560bca17fc2f117ce0dc4b9542f185e20b4c3a2840505fe2d043b883890f4e32a436687a1043e4abcb1f86af0fce32b4652859f0b86329c97584770672409c84988c12706068429085dd14b6156a366c2ff168210141c487a719520a9c562863f858654321c4c2ff168232ac1c58389158a0a8c6558ac50d360bfc5a0821505e20b4c2028771185206b44bb929687130bc4202963f062606dc9578ca519560e2c17f919f11aa1ecc4628cad122e043438f86cd1a050bc620282ff16822e541788cad07060ec40cc83c11ded0bc65ca838305fe2d04178874d194e0e2465587a7118d0bc617f8b41172a0e0c36382f127822b141538ca911861e9c6554405880a18fa463cca9303e16ec0ff4405880a32b417f8b41072e0e546558415158918fe2028cad05fe2d0431f8cab07322b143eb81fe8c7f1dcc46183a6880b07fc17f8b410f4a))) (q (ReplayFast.packedGroup 6 0xed40a982a5015a208c4c084eb09d221e43d887d90fc214542bb85e50756064422d812f0ace21a443587c70f861f2c05880771082042c0b8404382625cb4370846f01a6028c357876b0332010c2ee85df0e82166c23095330a2e3144630976711821954578805119220d5cb01849d0dca4e14071809700ca182478682f90362094c2ac404388de034c02186e101460664098972d04b205842cd84610b2225c41dc851f13ae0bc64b9872884b311bc06981990ec61c9479687870efe0962098c6e108de034c02182f1033204c42ee872507120e1412c438983321c942ee8fdd1e5904c61e381990d5e1dac2cd84612fbe289c08e953f0e8223044b986e5090e04c42ef89d71e590bc61cc874104b31b8423780d301461dacbb38a0104b20bc410f82d906ce177446081990e4a057c04d829685e309643b586e108de034c0518a0124765d9c357819902c2177439283c71006097c245957b13f23b9437188170eba0f9a12cd5b30ed61b8423780d301462804bb3819902c2177439288031142108a0c3c16b1e01028e3b5839b05a20964975833925864e0c0d088a9241250fc18340438712166c069818705e254cc3578461165a40b4370876b033254fc3a0811d046a23044b9815d1922109cb75849d0dca197c07180c319de019478e8e251dc6559c7978487085e07e43b083332a66118459681992a7e23044b98f1d008608bc137838f01462ecc4068c10871f31ac5f88cc3075a102478681311941028e7948def0aca028a1c4c0d3030e0bc40b08c070e4a06642ee8eba86fb4e0c0d08117022a1564038921885e31b841cc821f05b20d9c7e386df0f1224fcadb85c4830f034c370876b030e09641788725033217741be8399043e5cb416c836729020a5c04d815f11820e163bf8f2c86fb06640b08c071d750bc6bef84610b360664a9f920d0e821f9c5f28b23078e06c498942598ed61d141cd82d125d62bac9c181a10f8a0c1408f8c2904d65bbc32f832d26ce01643128258830f034c1a18199030e5f7c1e3859b037f0eb4786418786861c942ee816102a23aea098c4612a66145c59683210ab1034e06981bf0ed62834370819902622d841d8818719d2054c15a8399043e0b641b395b703fe32549828197013626dc98188a925d658745d942b5878e4bb20c3c59b205a1d045d987e71b8230420b7c3990a8904c63b58a0d03321b840b783c70362210c098416f8e8211743b58a0d0d5e0e6410f972d05b20d9c64a976707520534ad4850d260a065c04d8083136e099415093032b0a0814454804925d605bc27b941b200a280c30481870b4e1cc43b08333056a4cd42ba42b585e258745d44187852e39f426981870bc2229c74b42078b4e25ec4f341bf81a611743b58a0d037e087c0e982d90732087c1b3972d0dc21abc3b58741192a5d9c460930502be026c4db826505424c0cac2820511520124975941b287a0fb43048c950a1a1d040cc83a9040e07fc15a968f2156171c67142b591ba236c42c909d109a1aa45d24207875216ec42a829711c615043d983d90ec106fe069876b141a0f1c0d8884303321b84098c1bf03321d043b581611fbe280406ccef71d5e05ac72d40d382620ce409886af01a60e6410f82d906ce58bc10380d92b6e368c2cf87e681b3034c1cc837d0d5e034c020821f16b604c4b96831f0752036447087b1056a16ecc1885e50192157c1bbc5d11a490ad61bb8b8881b321544f240d38e8204c4357876b01a6228415a83c701b24d9441a8a4702760dca06cc8a100d203641b98375918225ca1b9ca4701de4cdc63c42b58dba320c15a94910289034e09894610d5e0dcc10d86dd13b205840698802828b1b744d040d3828a20d482280d329225e621b9c3c718860664786878713e504c63a086e10d5e1dac098859f205a15143f38b0d02c2066464782eb29d60dcc36e97992fb60c9c8d44373878e0592098c0410e820dd41b9876b08ce5f241c28b0d033204c4084873f141e03247f38fe506061e1c4608973078e39144f9413195fe0ecc92c813101920c0c5ba438588ce5f241cd873d072258fc1e3437586e61b84357876b0e820ddc5c4902d07360b4496687e3184e11dc95e826b27061f14182859f176a15e4196834f00d22694a1f93030afa18940ca8c8306e90dde3a086af07060ddc5e683991f8e227c3f38c9516561614c0f85c718950dde82c8dc118962cac10d89d886e7315c1b98c4f08ce5f245978377171a0df41cc8dc117a90df65c6804102121dac3a08199161a623a1bbc76b07362eac16892cd0fc601046249209020606b462c868b0e764c0442d915b0bfe18d40d096ee86e715c4020859f205a2e34084838313f50dbe10e9646869f0174be442ff883e110c17c427fa6f61d7413f42f3832e11da13cd67b078d083e2ed85dd0aa65faa0ebceef1dda1784779409f80da117a020c04f013e2c9c15380411876083c552869103ae2f1c1d9800f18721ae40ff827911be200444788971b2e105c0e786351842533c61a85c30d6e30ca13cc1ff008230ec04f8b270766013cb4790ab304609e2107c0411876027c59383b3009e1ae41b781d7178e003c61c8399043e1abc0208c3b013e2c9c02782a70dc2237c447820f186656942e18c35023a07fc20b8c2116b6167a107c1d7178e003c61c804f008230ec35b81fe83af) (q (ReplayFast.packedGroup 6 0x5a026c01719ca06641c583b10be2321402690bf181a2b940ba85a330ad005e00b814b0ba6175c08588c9219a1e94672984f1909042e270810a829759bc00b87a516b9042e00b87a10f4a341200bc017039a052c2e9827721a6042a0a5c1cd04ee073400b810b0dc21e8467381532972321c0a5887b0fb61e8401c965d17625bfc0ff41cd802e073413a825703321a343b9876d01a62ffc4fa8161179a0e2c9dd8ead11920e8c8668a0d02962f7212bd6b70786434c3b6825707164ef446987d902e607fc08482ad1749095e86985a70ee64ef446490cd2566095a13ac68d16aa028c0a993bb119243340a591b7166d07362e98017039a434cbbb80d307522f345108a9703fe1cdc69341cd802e06642e985170146245c583812306060f04b1b963905b21d0c3ab8329241a0c546d6401784ea005c36d978f039a0f143b6829f855a1e7a0e6c34302c21dcc0cc83a119f9005e13a837f0ee606641a183ad002e2d5428b85d3053e063458381232c3a073214fc517031a0e8213ac27504ef1e845af4275af1e0eb40cc8151068605841e28eae81e71db41e284470982345409b80f3287d00e601c81dd2cde1b6c1df92ff1f8e089416c8771074e1d140c68447096a230499b909300523e5c51242678baa58e212cc51727d2129c2ac4233876a17f210ac5b5075a066477b81d38f3a3c020d6c51f005105d636c8b6c820316ec6a540e7820200a2056c2b704365e8a03fc38b1241015e46490cd256901463d3805700a21b343d08cc7076a07fc05688790d52143448b405780a21e843d38cc717361b341da81ff015a1f640cc838302a65ad42f981750206041404789472c85014602883992d3a01443578399023a010c2cf40518f42014402b86cd00fe0bd465e8b9905560e0407387ab076a28f465c40e7968a07fc2d6884080ff014403f81990e821b843b592ff161a0b0c3a38ee30f0e332a03fc0e700fe1b3407381ad10f20ed405641ad8d9a039c0a685ad0e8215d428682f681cf1d0407381ff159a01445ce838105561a9c37086cd033234042d7868918d611743fe82c330d5039e5668051173a0e04366819902a6191a028c6e10d9a0e5c16981d300a22b3415580e706ce089431f40e780a22b340ff83970d4e1dac07383a906be1a441558313070e34ec0d688290ff2223c11984171696119463540e780a22b3415583970dc2571c31f4051872e07fc1698051029a039c1d4887281cf1dac4c0850d130901461cb82d306c60d9c10982250e8e16b41d486b901ce01442d6821483a71b3402b82d3072e0bd465e81ff0b5a074c0a6836307520856b4788e30f6634ea0e9c1ff05a60e5c3a2840b193a245c0e0850d0752260202bc1ff0f421b3412c85f90dc22b34155827505862d2c35e821504ce30ec02b8397068e4e0c9754057959a085435e82ab0bf21b843b3876b111a2e741c095b500ae1fdc3fd8459106622dc6358fc320e2074c1f684dd034a36143c3952284eb09642fc86e104ea1eac44642678d1617b43b3845729665f9212cc6cd00fe60ec47187b30cce01441da8d3a84a71dac1cb82d3185108e62e385bb19c905c607b9530826319242fa40d3acde034c09887a50f42306a098c5a70262034c36d84e702e2174c2ea87a117f62f8c11c88850bcd05c609884e701a61e8460284570f6904c6069810b8f42303a069d66f01a6042c5fa86990b4e175c2e98bdd17fe206c13b40d38f4a5c4c0b880d308de27ac28098a71f29034e237817113d6094c2e980d30bce04c45ed42538216034c5ec4171821659bc2ea85d717f22fcc27385e7026343b4440410b8d3211bc085838b13461e94b8989cf13d6139cc308c0282171dcc1c5834d17fe066423781ff0b4a54cc77f83a30742599c60483ff2c59034e1c583448147028c59181b101a62c442e7810b218223843d887a716462c642e78967163d042e0698b1101462c8c0d885cf2182236c3d687a916422c4ca0587372ab22bf491a810b1635034e0518b2301a62c540d88b1924b22c4a085d58914cd034e0518b230362034c2e88b17163202b443c92b51625034e05183c71646118c58c40a38eda028c0858b1701a62c4436c8b1902621e842eb87a516422c7c2d78b1320161cdc930889b1102349c587855f0bce299c22e8781057208843e4855709ba049c3f641319632042c58b8b150f422c848868b1282171e9458f810b162a1e8458c8b21162604beb298c148217028c3b685d30a2e1e9458f80d316221b644c897750f42305c3028b2116321ba45d58afd0e724dfc69388d111a6299c8ad87b11626042c2ab855f0eaa17ac46086550fe61374041829e821703dc19083570e861e0458d9591161d034e58c8b130f4a2c7c27187a11642305446987b107a502c628b85d30f42164a051c3a901625dd458880d327ea2c4c36980a30c09034e1d480b116325dd458887a5163e2c543d08b211a562c4a058cb19162e0ea43d28b1f0eda02c458894f3162a1e8459080d315fa4dfc46490cd02a651b2069c3a91a2a0ce40b081992606054c75583cd1d5102c63d28b1f09c6099a051c3a90f4a2c7c360876d1632138c05185d31756145c3d08afd12de2c8439c937f1b5e552446986350c6e299c3d88b1b0bd61aac3a1855f05f23592051cb151a561e845904097928e01de712818b1e5901462d6848d0d72) (ReplayFast.packedGroup 6 0x6943a08383068602ac1a083a90be60bdc310857d05863b8c0ec874f0f26237442c81d115961f5c5a445f38332069417181ff020a04242f98e6287c306941a180ab070606642338f0107320f843c3859487c30e0c78082e315de0f821a0c5171fca17446448f00834b1e84233819906820694be483c703623c341c19368834b0d041c181990f421b84171839d0be2069416183c71db63bdc1da95f48be31d043b58fe7023a00644b48df9146e39220d2c6dd0e820b8c1a0839d2ece1dac3c189d919d62c343b58c7d05c60e743a08199100659b41bf95eb0502069417243418e8212a42f887a10dc20b0c3a0819905c61dac1818b0d06820ea430881091caa5cbcafa92591c15184637082c307061d1cc35434185c61d043b58b0d05ee147428f82d90dc20b0c0cc861106820acc30b87471dc5185e0848e628c230e0c171964b1db658743a345f18e8217c464a45318e325a3c298460986560cb41e3828f2af917fe1da83ad17010d06c3e834106d117f6119805086930b3c1dd83488bf705841aa892b0a9e13e22fcc76b0d5a580c25f8a488bef066479645f58e821dac1e38321062e28cc2ac98530ec117ce3a0876b140117c63f38585113d17b608481fe8bd72bd46ee43ff8da624ca119c5eb021208cc3a087e72ba606641ff8a832c0e0e1cb7283b50f422eca1ffc5eb0206066411998552c0e4ad4866887f2126169c0cc87410ee21e849eb85e70bba157c26e885d1182057c03e85fb0bc20ffa2f5d5d30e821e9c3b88a010332398a119c1090e821e9c3f395d3174a2e9c540838704661e845d445e18fce1a9c3088d008b8b008c00e88c1009517060a992050b81170e9068e1d06aa386a008c6db255600422dfc19913ee260c1d040d381a6028a2dbc7452f0516b636d906c85472d241518aca8af33b74772818b1c2d15de169896a8aeb24fcad487a288f320bc23c456b807e389217dc74505f5145640580908a232304288891682d727dc4fc851502d63adc2f08eba86bf0dfc1af855d94921ef4343454b8ebe106a2a2d48501751506a1598870f2114f653a848b13f103a62738a0a805b00b4074453788da00a2296c6dd00c114ae0a88cfa8a2b39942f08e6089ef12ec3b044118dd61bd434343d985a643243a2877106ce104434283d90e5513b60cc801889d71dc48e780d715f60e3a270d30506cd0c4e169831306cd134e3b8862d068308ac014433789a61d142708341066d13a63a2833689c34bac3b888a889a74bac3b881a0898f050c00c44c3a88e55ba258c2d902c112a601d82f6894b245c37e87d4893b4564999949b050a1a945bc449783de0aac13a449585b65e82246d0f7078d11ce504845f12dd1196b7595a90fc9041e335810688c70c9c7e4445f843e5a74bce82f90f51116e1048771122e1bb222bcd07015608e2229cfef094a1614adf44498b4a006221bd21b241a5e340368d94885f020cb2044278d461262212d4210469108e3b688f6883f29243de8660845b08b41bf44179d76061c31c440b9e166294787440782c24c1417b43ed81aa3f1c90d43e58596245a1f1c28f107505be357816e87bf1dcc3d443d98afa012a1e9c27d05850f361e38f0c87731d1445c92cc87572b2469685da871f02fc36788148713054c2f842598ede09621c2c72f0e11081e103872483b3382c41040bd83b202f21c0c9471bf10dfe0b18c90869b1c8418240619492018217fc3ad24e90be63b889b6857301d472942a985ba008c07b820083eb09740fa41ab8cd62be205ed48b0179036e06d81aa854b1cc473e426b82c614aa12bc6a309290706390872f03820d8c2c29304807f00fc4508245833235a20f9c4b10faa09ac0cb408587be0f9201fcecf048a21f415482451ad23b3c15c808505f214bc122887d0572095c77882a51e5204d47678d6927063a6401f8f23069a3c742ac861d15be145c18283090c7601c476684a105fe07cc78b94f1103210dc6f7434d8996153431d8597202e1d2403488fe85f3091415c8257054a3ca47678d6927063a6404288a900e201a480b82f90a6e288c78e42f985f20ca42cb923705fe1e745eb43298f3a176a17fc3e30c3d0be6791849708e60322042c08500e222a215cc24509da3b3a152c2451ad20684767427789861c3445884b684eb054c0a88c0284af3b3c4488ecf2706390a122c8911d9d07be0a889e883db3a5c2928e90839b11042b7414b88ee3f42085c20503de55ec12286d1090502c637089a4809b0ed41d883ad16c24bfc60840178f4201343d285d30a2e005c134876d016253cc7f38fe50332042c1a18fa3122e0d5464b8ae103fe16940e681750585042e3d0804d03321e942e9801717562b841d081ff2c3a052c5d740b1802e01342e98517033202c448b8ae10782042a0e6c3e72c3a02ac0a5c7111761042e28b81ff0ba61e7c33d93dd001a3944bdc8fb307623c1472d85251e1502c60cc801704d20134058920d0ba6145c3b686fd0216155c2ae800d0ad6591420f8a4b03d9042e02680b1046a174c37e8199002e09a490687a50a2e4e0c07b8c5d02ba15a404485a502961d14085866c8297174c28b876d06424e64212800d05fe5ee2085c7450e862b8445d90052ed60b0c530404d8f4a1e84026815319ce042c672404d8b420134673801703320ec4b038d751e190136026810b8e22))))) (q (q (q (ReplayFast.packedGroup 6 0x7043c385f683831e8402641b3809a3c3a0b7c7a7033203a400181c10a0206cc3d0816f0bbe01344da80bb0bda39920d9c003038214043a0819901d200c43b581b3038e089c58681ff13f258744da42278e82318428b819901d21dac07e832506ba09acbb18973010659145868b68838f140477b8a5d1e1106ce3c38741002e145c0e080030ed606cca9f846d08d619520d9c00d06d61d0463082cd0a2e000c280819901d200c43b5814d01fa32240ae839d2a6608d423686af0ad219842fa85a70d6a3c244f587d1036507063a080e900061dac356859b08c21e84bb3953f06d605340e0851718c225c464482cd01fa169c1ce866100861ad460687d11a0d0706001859b0f42177c02685f682df177c0268f2481d31e845d580030f4e03a40b783972bba14043148199009a3c047928387072201820b7c19901d21e9c01880030dfa05bc1e38bab2b5e01340e087632bba166c1688bab00061dac23b83390a3e20fc44982910dca15b419641c18a023c944f581b306e205442988f0111b60e6c7e9925d00c105be0cc803100063c3c5d5804c81d3000c3d0887080c3135c0748aa309c62ac2026c9e109fd012e2e2868706fe089c111804a80631dac00183a900621e840d8816f0e82018402683ad076a30445f281b106d61dac0cc839d1312307427180430a0225e2018c3a90c2200c2026c3a910e601320b7c031000621c2026c003009a344c3d385010332041c4fc8a75136a38ec1c18b731c35041e3a080a18ed62c32040c87d1c9248ec4aa404d806216040cc874118be52045b440318f4e02043d080030062577451d80a1020e06641d4876b009a13fc3a08873290223044b98714820f066400195dd0a02278479240a18332020400180312bba1e8451d850107521dac28b80a11c6e155c3ab8c7881430ea43af8e36810300c431481590752508402d8453038215a2018c3a900061dac3a087a1006206c4030940d03620ea4001872f0a2e0e34ae681cf076a02041d68be481030eb45f8860518222ff4204875120be278482e8ffa80c7212c82f40618d0a19e4236846b2f3e186c436851f0e5500c61d486330062163c64a40318e820ea4319835918c20d6c3d080030ed6325425a87a7071a18840f086df0f0a1a1a001c16f0f0e00c43b587410f4e28043d3874102de00c49c1859b08ce01841bb80630b024db4078807100d2269400180812cda057421080830daa184a040c16f00c616043a0876b1fde1442031c03127061e8423380632f92227c1e393aa80c70ce4961803127060d1c01882fd02de1e9c23380630222166c4d28071270601841bb87410f421dac41581bb010212ec8ee83850c11020603096ee80c71dac28f847680c300c43b581a080634bac3a080630f4205bc2cd84670ed600c403085d10afa23ac9c78dc305ee029c05086af2f9208845ad83c7120101860b78e3b0f4e1d04031859b08ce1dac2e28061192a161431440618dfa25cc7f28dc3106e347a018c7a70e82018c0b781990f42166c040876b16d229d42c2826b05ee1cac04182370bfe1b74225806113e600c4191810680c74bac031816f0332166c3b58783038e2da425f93390859071e03182b902de1e0c3d3859b08ce1dac5db957128be529c99c81c7272610b4be48c1723fa007cb73958509850ae63d3806302de06643d0859b0102119c15c97c9046e309417c42378bfe08da15cc16f033229d42c2878301021e9c3a080630b36119c3b5910314c227bc36e80610ffa1bf41bf882d050213da11bc3c713e5018e11b85d11fca145c0b781990f42166c233876b0e8231842ab85c527d253dc031983912e60c8422582de846f06643d08081046e38ec5b4871505720d041cfcbb30b9a2e7a1a0c16f033238ec53a80830b0a2da43b584a4857306645b48a14846f08dc225816f0dba119cbe481990b361dac5b4878318f908de3d0816f046e0f1c64a85850afa18a211bc74103321dac0e081b101b20dd44f941c1838232520b7cfe708ce1dac3d0816f2a661e9c15c85950b2208d428f80290112020c1a097c90dba112c7fc883f220610fc512848d046d0d060cc839e85835dac2dd95f485730b0423383410b2e1cbc0b780810f4206647f381b10bfe0eac3c282b88757119c36e85028583119c1a087a102de066478683c70756119c1a085970e5e1e840cc8fe70ed60b042f843ab8dba1e1428143418f423f9c1d5816f01021e840cc84670bfe0f3215cc76b058105be3d087a702de06643d08fe705721dac1cb82d30583152c00c42b9810206643a082c108ce08943fe87850572317c22742c1858627bc77141a585c60af4aaf82e482f317141ab40818f4e1e840d2874103320e0c0408179068602ac1a08cdf1a0e331c0d3c1d110b261920bcc1a5010230741d683830a56331a040c19905c6119c16083b501020f3417194810706066423385851f221d040cc82e30ed60f1cbe486dd04d622e41ce806105ca1a9c0d3408188ce05e416083b507061d040cc82e30ed61d8c7c88a01078e5f2436e839d010229d20bcc2c1076a0e0c3a0819905c6119c3b583e10be6166c2be8f91078e0c84be4839d14023ab474681790c0117ce16083b503320b8c23383cc87c30b041da819905c6119c2c083cd8be20e74be483cc85830f8430885f305823252308c2cb192917ce1cc83e10332) (q (ReplayFast.packedGroup 6 0x4c12072c08101320b4c1cb80a700061382053c08101320b4c3a28397047e00c400186ad143256dc38e876b122e03fc284835f0a32044c12989b90a96029c24281ab25361d743c79383069a12cc2ad40a7810202641698745072e08fc01880030d5a2864adb871d07ee1dac2a585090f4e245c08683d30a2201f40418253033212640729367067e1d8204cc1990006058404c8107014e02043d3803114ea322cc064107814e1e9c04c80810f0e323cabd89ae814f026401887a71f2e02043a2876b0609026604c8471013200c45e18ccb297e4e0c0e1409980621e9c001849700621e9c04c920f0c8d026604c8031014e191c75c83cf176e3aac3ae8e0e814f0aac018800303dd026604c87a70062000c24b852081331e9c0188003092e3ab453a876b023e0f3c54340818102066404c8107100502663d080032b52058404081990f4e00c43b580a70bba1d04460815f0216043c1999481013237e4524852d097e0b0c53089ef020a0b940e282e6821f52040858003014e1d043b588c102be17740b0808103321e9c01880991bf2269c524852d0eba12fc1618df31406298437181048217000c05387410ed6176c460815f0bba05840cc800d19121e1c56f85f90bc20144266885c814f000c0b081990f4e00c4053810f2046048c7cb89e71dca3bcc1e7874b1e01029e3a0800302c202040cc87a700621dac39487251182057c04180990a5a0b0c053878705822982053c0810332025c08e4099810206643f8408180061dac040807d02be1d04460408182de00c4a5f81990ed6060426487a10e82029c0348081014a0bdc16c92ff11fe061c08580990f0e05ac11f8dc2830f000c2ee85db08ba153426a40998062020405286ad0f421dac0c084c90332000c08e83ef001a07ea040c181014e1d040cc876b121e02643c287830101029e018876b014e401c356890e830319ec0b7800305b20d9c3c385fc82df06643d3803100061dac4ea839d02c22a7c7568e49092e332c1619425301a033400f820b050e1b6c0d285ff01b1042e01894bf03321e9c001976b05863b9470b8c530302343475440db8b5e2ee2050c82b2149010e13b8cf68063010c3a080310006101a021c19901b61e8401880030216279c2ed8ebb0142010c050810300061e8401885db13ce3aec3b58f0102da37c445086388087000c3d080310bb61dac1b5839913ea16fc47f87a7134a010c13a40a180061e8401885db13ce0282085c39b25d6210cb1f87a70736036c3d087410ed60b44b77833924121f14088938304f250fa06dc76b01b60e6c168854a81b71e843a0803100061dac4f389690bb602867968e651d761e1c0c3409f9a6a098a02ec10d13520ee202cc6d90f0100c602c80030962016439186af0006027c3c587a1113e00c42ee805d0b3e1e9c02180da8063016401887230142027c3d0889f033229d471d80ef0d5e0164391878b033200c4001876b078e017412f83170e4a042c1f3405d878e5f2416d82dd00b9027e3d387a10f0e0e64018819900b21cbc391876b161a05bc40180431c76093c04f81c7078e0c84a8f81c0838f0774786416f800609d475c40e3ab52057c07b890a813714f472440598f42016428d876b02dd016601881150d5e000c0cc809b01c601642cf81c7023a027c4018f0d1c760bac0eed7db0361071e02c809b01c600c408a83c70383000c2cf81990d5e047404f834f2b8a0954647409f8332000c2ee87251e59016604d80e30332000c3b58059008607041e38a0d0bba1c9475d827504361dac50686af0da2262443395c503ba0edc4cd825505321e1c67b809f2395070604d804301c61e9c06dc19900061dac06d8a0d0bba1c940e08ebb076a301a0b7c7410e55038e10f88f080b3026c01881150086066435780030ed601643f587a701b628342ee846901dd036e0cc8003036209d415a405980b20adc44f83c680b3066435780030ed61d04395851906ae038c50885730f0201642ee872501b60a5a071c399047d026e01881150d5e000c3b581612b524d8c0af8a4901160d0c1cc925300fa020c45e827d04ca08146d187e70de2167c164804301c604140cc80030ed6026c1528297142a115a04dc19900061c9414b40318d5e000c3b58745205a0e6c0b782d100621cac2cf89b90a36146404d819700b20b1426794e9189a09f498188a925d5070600181990bba1c94787416f83821abc1cd816f06de40b43b58021003a088416282650de208f402c8c2683830e6c0b786af06de1dac179416f8ed611dc04dc39b205a000c3b5851b0a3200c4014809b0b3d03a6110821d05e500c6013801f03e5000e0e0800300621e842ef403181d20664018816f044e1d0400197670f4e071a113c16f033200c47ef416f81d207043a08c610ba6145c001876b02de0c8416e8227001a0e743c395330c3611b42fa422781d21d043b58b0d000607043a097670f4e14040cc8b6912e617ac67e89ea82df03a40e0874118c205bc0cc800306a20d7417097670f4e017c08a8501020a27e44da84e72c3a01020e0c16f033203a4018800303821d046308123044e16e42dd87a1172631ac1c1961d021214ac72d835117c9089e0e080e90e82318428b819900623c3c11387410c45089e091819901fa0d7417841c1833203a400181c1044e57743d38f010a02297479242278006) (ReplayFast.packedGroup 6 0x1a9422a810f02c256a41ac815f0e5a065c39580f7098a187217cc6cf0b3e35a41f786f909f6320c6f7864d08aa038c087c03f021e323a179c23f19d20664179820507de3cb427a872485e708fc35181bd033217745a7845d09ea081488c8d69093624ec63781312e1509260cc81bd040a4464006824885e3002411f401d804a007409386c485cf16bc6834003a9c6000a170c225248908761c5837104390b7e6ee8a6502d10b760be8f00835b1dbc0d687d485b70ce403d42d78b121d22001c0030a290b5600184728593000c3dc4039800600e2162c0032ed1011600180448583000c16b407f800601fa15fc00317d50ae60018be0856b000c64642af80062822152c00315b50a66001896e852f000c16a42918006164a143c0030a4d09f6001977084f3000c5be4277800637a20a4c003029109d60018db0828f000c0a3426b8006446a132c00311750246001809084c7000cbfd425f8006410a12cc00306c9094e00191de847f000c3d4423d80060e8a11bc00316b108ce0018b6a8457000c585422780062d4a110c0031a0908760018bfa8417000c5bf4205800616820fdc003177d07d60018c0e83e7000c5af41ef80062cea0f0c003183d07760018cdc839b000c64941c780062dba0e2c0031a2d07060018c1a837b000c67a41b1800633c20d5c0031a21068e00183a4833f000c54441878006316a0c0c00317a5050e0018a76827f000c560412180062b9a088c00315ed037600186b281af000c5b240c18006331204ac00317dd024e00185a280f71d5c03d811101261e7406e409380f602543ab8111012603041a88c610bbd03063ab807b01ba044204ac00300f6044404985d501ae1ea203dc7570ede0444049807b06a202546308c97063e06640018355074e1dbc52b88a10182169449f879b1fba221c026816881831654b7a846d0076030203dc0030ede044404987570c66322428b852906b60d6425a82b32b7e163c46083a709520e340f081a300f60dac0cc810680f7000c03d843701ea1ea2088c0030742024a086c003074103d65b897a280eb01d4c3e812106d211ac23682e10051037616582f681af221c1d340b3908a46f2049c0930eae1dbc04a80b30332026e72483751bf1024e0cc8003016625bc04987570ede025406e85a50ebe035c2c2857d13ee137404d40d781661d5c001896f0ede22e463c80d70b022e0a06bc00312de035c04840dd8ede1d5c00b852901ae29d40be8b8311421e7420b40d78ede23040ae85810cc5024e00180930f5102ce04980030eae137c3d440938006024c37d86f10f4a1dbc3ab875f1b0e035c06e896f01661d5c3af87a50de21bec06b80dd1b0e0cf43b780a701ea0c6c30d810d08d631b2086cd871dee59140d8858106f60064209825881eb1dbc3ab875f192e31842c2801881bb0b6417b8fc906c6147426c40d79b0e1dbc18b88b918c200642c185850afa1a1c1ed85728127000c04987a50eae1d7c3ae840101ae25bc06e810d063a0c5c1e38c610da2332414c84ad01e904363af87570f4a035c3b7810d095a02ce5c184a70165043619e876f06e644940d88439143a0c6c63040dd8ebe1d5c3d280930eba100406b80030ede23044b7921502ba06644b9808316d237e438a89f71212161415784fe81af0b6417b830306ce161427640b79dfe16044fb4093800602dc38287a50ede1d5c3af875d0676024c06e80d709f6043463082590a2e0c0c18c831712de467414a90470362183469881f4821b02dc04980e1067a0cec1ee87a50ebe03d600c80ef8006169205bc7570f4a1d7c21f825900061d7c03680710f5213f4001819f089102ce7808ef703063ab2042cd4901de2284465817a8063000ca7f402f863e04dc9664009867200240db802f259a0e541218aed08ee066401887a50d4a2f04042403188ee0ce43a293ab0f7e00c43b0841100ce57e2042c003078e262408680670cae16846ff406787d2147c29b402f8006002418487a5036e06f419c86a505a21d149c1832d00ce0c1401786830ede01b415f8dc304c61684248801880cf000c0a180130ec216942d08ad30bc500be168833927060cb40048309036e06f43528745060a1d9402486770d061d840c080b70fa634a2009c13f098d0026001833905a21d14188801309d21d843d280090c8a194401794fb23ba0094341876f2f4604442d08069010900be001801306721d143b086eb0ca619143d2800909d2019c16883110d4a4e0c196902f2f4600bc23b88a90f8a1a1c03486f32bf100be00193830ede16842838db71b3e35fc6df80f51a9a37146a1802f019e02ca009c33905a20c440a181cd0fa6061c08893830025061e19c82d10622050c0d086770d4a02dc2b7418188824e9a0b7c0030a0905ae16d96b2823b152409e4113915648340bd410fa70646a2085c003074d041e1de84f881f3000c1b582d9242e2822072c1530d2d02fe06180bf0819029e37886fb1491026601f91a88103000c0408d090b6a3382040c0030b76173466940519486128a018c0f92c11000e0188099000601442cf82328063026464a809901ca08a404c80e504560894040839704a61dac16989b90e8a152c3568a190062041c0539007091e01a494d83050eba1e3a053c0310f4e0b0c0538003013202041cb805103322f0c55e81d90ac25daa083c0a70006))) (q (ReplayFast.packedGroup 6 0x77e04180f106d60fb40ae416d810603c40ae836b02da55ccae382c482db020c078836b02da05720ebc89111421fa41b5808301e2057422f94e304fa0054a5183cf03ad064e448836b114221f4120808301e200a40ae84250fd2117c0c994e307de09f20c9c89106d6228443e808301e2090401484250fd20574114815f2f1a473c3d780c5051e164416a870f10164db4a5196e70376077ca1f4081912202020b6c45f04f902069c188a115aa3a6474d94e3010603c40ae82a52a9a486c869838b0101031e2c380930e4a11fcb9b405587524fc402a4085810a4a4406a933b018d0216042933b305a03c438a414183c230444078b80825f08e41738cf2820307141d981c6818f031c15e8d59020204bc0a088fe825f0b6c6ac8a7509020a045c8410186720af2063c0c7057a0f2c5e194a314c1031e77b8de7057a27cc0b694a31d5d02be34297c480db1dc47e38a0d021500f69c2829d275e3512007c7450e4209942cc4007825e0ed41c5800f000e0f52007c12f076a01b41c58827104a1eb47d58fdb304e42ac86f85bb0201001e09783b5007a01b41c5800f05ea467c63888d1119223548ad8fab0fba1ecc451982721be0f5c08085bb2d1e57640578135019e159c4378869100e1f3415880c70322001c0c940cf887610cc44e40afa33e234c3d881f70bd2033c158880910a613bc50f84311139003e03680af04ce157c00742678e86099a007c06d0ede1d0c097803d015e0e2c0ff85bb03ee003c14d800d0eb608fcbd283f503320684780911929a62da214dc03d03fe04bc561874f1639099e1248649047d07de34c8d3c825f00f403680af159900f6b5d806d015e23244698ff70f6200f40fb983115ae01b428b80af0ede0e2c0cc81d9025e2a2cb4a961d1542048c9918b0d2c9612bca4085d114b22a12097c917025d07de01e806d015e2ba201ec8c91f5601b41da98272156437c01e810185362b4201ec3b511aa1ecc46987b111921f747d588cf10b21cdc1c587f5020257642dd826707aa0f5c2b285630f26033c0fb871305625a94402803d272d0a6e55d899115c5099e2dd85e6807b560c01e819281b7040c1c582670d1a363434788d5152e2a443d9910d01b65abc5498a8f0e16028a133c38b153a055c572425bac0e49bc77f406d80da040c1c58199040a3bfcb0381d92b521c849828197002e020c2d785fb1e5903960cc81ff040a6172036c38b00da096c1da8ad90b8e039212dcae900db0e2c0cc8205223208f408582f32dca0ed40368acd00af015cb5d41d983b208f211dc19904b5076648b810a8207040c057c0af033208f488c81d90afa06343ce87990eda1e9416d82bd019a3e5c08b8b6883b30a6c0cc80af047a0e2c780966f0b6a1e941618edb03b22eac09189ef2c3a08ea057c199015e0b8c085969f25c2160488c40af853606641c58267015e042c53f91190b723c043ce858100f61e9442482bc815f0a6c1c58917051202bc2da924f14da1c443d28aca815f245c14482d30e8a26fc0cc838b156e29bc05783b10b8615ac08783d885370a6c18282d907825dd453981991576060498a430587160a6c11e8305075229cc54b8219107a07fa182ca7303320ec477b429b833259bc1e2829b152e08f46b8429b9f8e0f9408541038f4a040c5408739060a23543d988d30f620e2c56e96af14e259bc2d38ad905de60c42f38acf09c6175c55c410395b20e2c0c6829b14e2111cb37854f0b4e040c567429b8f4a2b7420283b1152a0a6c41387ad2d760bba14dc2d30e8a1db41c583d705421e9452983c3044a1b6c8a9829b11824c42182c38b31021e9456e41b7843e1dc423b8313036e065a17dd57308bd0be616894ab259a52ac13b403f807e348a087c199021e0be2179c19905e50be610282f3807e0264712860f1e1a348479680010651043e0cc82d32c7e1dc43a28c6105e618cc1ed810f08c20be402386cb067210443b088a5090e4e3c52b83e306590be6b1b823e821f03bc1f9810e85e71d140cc82f70ee20b2c2be858906a6026418f88eb0ec21e7406441798d4a1db40bc842285d74bac19c860d02ee11d40d08bab05d5093636882b7043656741268a0d29110bae1028da885c303bc2ca42a385f6593a145c19901263c8a008c0111bf502863a180a084f71d5c253423b8e8e0a8a0ded72f1c16094c52993cd28d90606170920d06d104be3b78bab258621cc1688477078e00bc19c841b065a05acb77828b00ce0326208823e808306040978bd5037a2f44175804104762eac06490df11b61eb491a8009151908ee0c08b75025e2f545e6823b01924cc486f423b825e2f542dd866f037a2f4411d93250e3209ec5e2423b83022594990804183021cdc02041bd808204bc5ea8181037a032439b823b306d06f60c08737025e2f54be088c91f56234444786b90d1a2f3442a85bb2bb20ea487c81bd014504be5e682f3019206043d28bd1025e0102179c2f305d70bac5e542f383021e945e8978f0e22028a175c571012605840cc960684930b6c3b041bd883218120bbc7430c921d82036c1bd071633a40368ccf13ce040e92782ee80db08fc0de8ce9049206641c582f3189e167c97a91191ad2234c3d887d91fda31fc36782f90b4e179c26e8305011e22841758c7302ee04c40368103087a217417743058d9e167c6b48def0c9a) (q (ReplayFast.packedGroup 6 0x8fc0cc805700a60e2c0e9805700a60664c2c80ef040a118439b838b0ef21db446a87b307520f5c150879d0f36003c2e2806501030d54087893f02150196230823d0dfa1f2463d80650051015e02980630e6e0e2c3bc88d30f6217942af85e700ae08ec0cc8ef71aba3c3411f8799040a04142bf857d0b02043411e82470545015e02b806300a61cdc1c5877911a61ec42f380bb075a0ec411f808117f22d44666803914425dd4498408180c6014c39b838b0ef2234c3d88057075a0ec411f876d0332179ca7980812d7e300c4c686db25fe00e42ba801d85020072040d7a92eee2eac2e9808103b62c2202bc05300ae018a05dc053307a018e03180530176339410281990716581c12d816124862ebc08480c0817702ec031805303321bfc1d68d0702222d7451083c501de3c32088c0bb00a60eb40a887370f2902ee0318c0d0156066405d8395175e042406081050a8a3992060ce6329023f4404c40bb80a60e2c7f981051e01018e029873715ca1a6c98488c91fee02ec5ae80c10222341c66d8c0d1a0e1eac0318cfe8223014c5728393020200e46064101842e5cea060c05315ca0e4c34d873719ca5f0c2e080c1025d02ee0298ae507261a6c39b881301763394be185c108ae030600b8cd08177014c572869b1026303413480bb020a0664161976b1dc502ee0298ae50d36204c0558c0d072602ec5d781090a8a042c73a40bb8ee211dc04281990b0a3cb2031c0530eea42bc46483bb1f5619fa02ad5a9191d014e11f822100aa06c4029876d0176018ca5c83c321a607340a9943910f61f6c15681fb2dfe0302031c05300aa018c0d881c703320e240e685d7040a3cb205dc1c100aa06c40aa806302c2066a031c055036216bc110405580aa02ac1d6834300a62eac0fd8299044216e40e68fe5029a33ec0604055847e08840298055039a3f940a694f30752174c0608bab2c7207ec0e0827919f5015602985d3094201540c3981303325e3c906826280ab128402985d308de4faa029c05303ba16d4110405380c6070402980bb03ba0dc40808111038a1754b3780550442066410a810d031a04662c2985a8223088403181c103160772080c06302c202ea031c0c100c606c408081c70762077408883c1038a1c6c47087b1068602ac9588220822302ec03181b10202071c1d8834301560b6402981dd2eea403406081c5039e1d3c38d8f9911ba044442c924303f6074411041018176018c0d8803b077e0d0c055877100a611dcbba80c1290207ec0e28109076a0832031c1dd0a2608848f985610181014e0ee81cd00c607142e4874f00a602ec0a683b52a6a5f3c0e388e111c61eac1df8fc70fc21ecc0d5836b0322063c45a80a90232073c197829506660a841e8406380a6088408081b1026e245c1ff8062826f08840fd81dd034e0302080c1cd03ba08842d885bd219a21fc0c940538382073405d81dd0b960eb40b181612cda04040e3816d2b5e04dc0d581c50ea21b04be788b500a623740e781fb10c6060a09bc3ad03ba172c05d814d078a59bc16d858b031a07ec941881d103e22643f0818f023209fc6858831035502ee05d822082030dc43ef40bb826e06ac08081fb0176073406081dd081216c43a8856120aa218442b81d0817704040fd81dd026e06ac3a885ef037606c405d81c52eea1754b1c925707520f140e082990a1a071c3b480c08203077409b81ab0ea206ec0d880bb038a0b440c6851d0182018cbba85d52c720b6c1d483c5020207042da81c7015208643619831058e4a1c442406383ba063406085610a1a0b443a281ab0eda07342d880630a76073c31a8339049204f41964137817607140dd81b100ea07040ee80c102d207ec09b9775078a071ca5d8877306104de0b481fb03ba02ec0e281bb03621b4c03a81c1075a16d43b681cd05b6075c0e383c5092a09fcaa18bf70f7e508c09b9403138d01d61e09637020a01d20ebc36d0fbd05a605d81c50da606ec0d8818d1266070426081c701820774c188169110106ee0a981dd0b5202ec0e2819b83323aec75c879d020a27740e040bb83ba1d3c11085b301761e4c47087b103274ac4060418b87f2030205dc78d075e02ea0c1c2d108ee0ce4286853f065905b60ee84030812066c0d541699fa61f020aecef71c36062c780407ba7560b646e4820100f657ba080c6d90a810376a16882b208d035627182ed0cb63e8205dc10125fe0702048c35714f5012e0488727114203bc23782050a3e0b24025817b026e58240b4964f071a36440c18e4d01760b7c2dc85b5090a151c75883f11d6502ee09b8e4d040a147cb048d91025204ec39787270e4207fc69781090ec23ac42a893671d660c442998b9e809703bc0488727040a118433a851f0e4202ec02580d50d0e1e6c1e340d586ae08f205dc0ef0d6208f2001c8a105ba000c53a4085821e18a2025c2930095020605d820480074e0c448808502f6000c06a8285093a02e4037949e800722841b580851122064c0018abd01020b5406e816f1bfa37ec12e80ef05fa222c55683c70a6a011410e40dd8c520812042c19306d6228404180f1135205742c38585010a5e3460087af057e089425b83eb091220b401483610fd20a3c16a845f0e1e0cdc0dd80dc810b020c078815d29c62244040836b1142075c0b6840b03be0b540c495c70109) (ReplayFast.packedGroup 6 0x42c0a48f9725e64eaa005c03d008a0e2c005981300020d543cd893f01e5002e022838b00be0054007868d001601ec2da8061139e138c598400b808a0e2c02f8015001e1a34030938b00162cca030c03d008a0e2c030407b808a003c9de88d30f6260c402fc03d033200540ff805f0c2a2c1c08480c10b02036a02fc015007a01141c58017169a017c2e58b3700c31b64bba8b6d00ae03ca02fc03d03320b6c022838b1e02015c00e82c31b99015e3cd8080808b00f4022893f0f360072022c199002a0b0c0a18253070e3b8c76d81d90216161402f403d802a00ec36c8b6d03320b0c01e823703e6094c2d78153008900f601d86d916da0b0c0cc803d14a60814771403d807a16bc0a982c303320394022cea91dc600c4772403d801e1a341618199002a011400b827d2ed62d340a985c101e63aa43998d0e8077003c01d803d008a015c43c88d32779015e00a984f166d011600a8b54807b003c3468015007a2cd41c584e311b100f6007838b007a4ef446490cd002a13c459983c1000100f634684e30b56273a01dc01503e6005411b81ef08b226ec00740078786288414481d90201000600e803b0332001c16190d329e604041b5962301de47ec08380010215001e01d94f3003a003c01e90d3009e169c05480450556046c0038061024204fc2f386bb0165011601d803d03323b8cbbb8d33020100f60cc94f30076140400e8015001e27c40728ede8077040400e94f30ee20764085872f0a321c0c022829f0da6005c0078b570cd619e436d8799165a0b0c906803b09361b9407084ab14d63b8a01dd52f2c1e0fba00ec00f02022d5c00a821f248600ec0ba801d08c224fc51081990da60b6c3cc863306b2015cbdc912318c2211c00b80dd0ea600f4c078b632c0a189c9f9403d8da6127c332803c80af490c3199481241a24fc35a84610d620dac03d805702ce1644b73863501aa36bc26e8dd704aa36b206ac4ab03dd015e0a6836b05661d0c02b928d03e607bc119822701ae4e2c31b80d480af234446988990fb205cc0848b3f168a2d1cb3e8b30803b00ec00e820500ad007692180db02ea1dc436d90d30aea00742ec40578202490c06d81992bde1ac40ba821f001e2d5c02b8dc9097a028407b8d0d062a11949c08d4480af0b640ba81812bde490c3b882812046057c3d1807d0f32025a01dc10124860dac3b880db01de00ec088879f0332041442f82812622041a01dc1012486036c07782d9002a1dc400797752f520664280811921a600ec0ce805710a2325c8fc953100d24bca08cc9f11e45044600a800f0db21b6c28089f10515041607b827b171632040b24101ad3a3f1c43982af01e706641618edb01cb003c12982ab000d01ee583822b160a2c046958b02802b005413482c300f64fe206dc3c101770b64135407b87820054134927d05864c0c00780db16ae094412780bb27e21e7c9cc938100f60aa4979801707de03bc1028585093e056c47e864e81771dc43cc8a5f17160a0405d40db802a09a4b4e82c2817705c446040ab881609cc0da8e20802b003c1538014811f0b6403ac363021e09aa00ac075002a1e740cc8bbd00623b8a00ac19900ea09a43b8964d18a64834bc693f106aa0d7476d969d055e09f42a5801480eb09a40cc807507820b64b1c81810af101d63ce879903321dc4134827b023a12f403a82bd05b209ac07b810b0aea521c77140758ee215dc15696ef04da190c0fe405f821e017a036d5a9039100863588020805b04ac016401f8446007a032c395036d018e3b785c480bf0f6402f4059867213a2029c76d00b1013e1e185ac807f1e940794021804204b200fc01f2f3d003e03a8063001e331c029803f00ca15c40078153011e16bc07283b1169200e4b2e8b9b251a0cc4464804f219a01b4c278c66811f003c0ff4075801e019401f805317da055c0ff40658716014a031c03f0972014a01fc00f00a600fc0318bab17360e2c0328cc7076a07fc1bc8bed06061d0c65d919f18e2232465f8fab13224c946334065801e2eac5cd85d32cde2d241d8806501562fb41e090b880cb006c029403f807e018e00782ee80af1b6c64083fa807f003c0298c9f071600fc663805700c60d0c16c83c100ea5ab405581ff2eea40345cd8c67039e4a2c1a288d1009e2264230878920be1b4c65f4063801e331c64f805317da07fc2da83ad07161dbc10a810d0332054423b81191aa1015e0078acb00a6015c01c92ef1691015e00782db1596014c1c5876f17da0eb41878827112a43ac1eb8b4905421b6cb3783c50baa319c02b958d1c520a5459281a32f260af202bc00f039e078c82f8cbe807f003c64f803f001e2b2c007805321be0ed446d87ad061e48d45f68733095210545a4403f801e327c029838b21be236c3d6919f197600fc957928d173500fe0078053071617341da8fd717d9003e029838b007e3fcc01f823f001e014c39b838b0ef223543d988d30fb223247fb820501de02ac1a183ad07ae0404320883d0542036c047821314f500fe02b800f0b4e066401f8063033208fc00785af00a61cdc1c5877911923fdc05d814d00ca3334141926f29e50196029838b01560d0c1d69689021a3c342db83c516a1015e11f800f00a61cdc1c5877911923fdc05d820501de02ac1a1823d021a0bfcb688a210e8a0b344df8b50801f)))) (q (q (ReplayFast.packedGroup 6 0xe600b810d02c202bc5b4800f2cde0372007c011021a005c0b080af16d20a6411a800f2c8a010c01c86730cf60a3411640438fd20a6476d8de501961a5418e82311d923b4c0f480d5078e09a415887ef03a900e600b8299021a05840578b69001e59143f4982d01fa00446fc85870ae208d423e81af008a072c17282310206067a007c01702c204340578df9307247dc0448039001e06dc077400f864e003c1e34039802e058c0534011802e058408680af1bf2161c14c966d02c6010c07b83570072004402f81af0ae5004614c80af002e010c07b8039021a37e404a80ef002e59b407b835702c2161c11a81630d62507480285730aba0044190860b283500e600b966d06ae05840868df90b0e08d40b1809102e6028c04d824b00e601ac01c4043802e058408680af1bf2161c5b482992cda08d40b196450fd20974028813700860f1c303817880a3043400b829902c202bc5b496450fd209746fd982d1bf2161c11a8163019a0144bc6824b0c0e2302066c16300e601ac10491f924360c2c5068038815f520400b409b9bf6026c12e40a39bf609745209470813729040e4404380be22840218168812b05840b187210b0a026a03bcf0d1e5a007c0c498391d31007e03b8f0c802f04340cc82991ab2066414c801f002d00762d387270ede2b242ee800d0ab2132c68e401783320a6400b8b831fa229d406c8ead1ab205fc4508e1a802f005c0cc82991fa22a1416e879d078e0a34147932b01ba356408b811f00d20cb480b81b52da9005e0cc82991c9229d46ac8f0111421e7454283c701ba020419381c502e2033405780170335006e2cb8e491016006200bc76f1142028c2d38299150a3f447248e1b0afa15fc15a80ef09263ab400e815102fe005c04a801b0f1a15541e383210ae602043a98006812b082cb0e8094802f005c0fa40a38ede1514086829914ea228400f841680832284647804b14e9006e3b7810d0332006c00fc17d0d923f444508a74803704340cc8f0100361e7400ecead0ede3bdc5c1817f1fa2386c4508b68803706640868ead02a22e0439c97410282068c16d88d30abe3ba40bb87b1026a0cd460985e7019e006c5fe983117e1006e08681991d5a05445c0899d1332053c2978fe517ca13943e78db32c3a3f447464017aec600740a881010036005cbb1810d0332074cbb1810d0332005c7808199003a007c2c081be803f5d8c08681992e52007600d8b7702a62ffc00b9763021a066478080d505b617543ce859d0f321a346d582bd17ba3bdc46882a10762223cb4c80a3008218d400f81a5003a40ec3b0410182c204aa00dd763002e006c39c8101059e0eb40a896f90cba143a080c73918221bdc99892d50201006e5bb910f1765005ebb181530036005c0e68b77174a2ecc0a885cf07762e3c4c88bad0e9a1afc855834b2f55073600d80172ec6054c39c81cd17fe33a416783bb2b1e1d341038ce2839b006c00b928d039e23246088fab0b9e2f744c8940f0c09006e2d3976300360e7c94688c91fee07440e68bf483a34a344648ff70b9a5a54608401b8b4e006c37e815303a22ddc5cf81510b962e3c36c84672cde1e7c58383a904321c4485f81030a1e1ccc0bc41d18b4e073cb3780a30e2203520e7c5232519006e2d3815317fe2e944f3801b2cde2d520e6c15106925b4466a966f1699054e2b8816102a60a64095c10d03323ab2002cfe70ba2001409580ee838f136cbc684d0820343e405181010c09034e39885da8083034c0518a210081003ebeb800e80031b8400040e58dc20392063c0c7001d0046370801082ef05dc00741c5849a003a0e0c6e7001d06f612b800e82f305e400741bb85d6003a053c0a7001d0026004800e813f027c00740f581ea003a0dbc777001d06d6208800e8363134c00741af8846003a0d5c427001d069e275800e80b3016400741a38dc20f7a0cec38f001d066e107800e83275e8c00741318262003a056c0ad001d0646681800e808f011c00740218042003a002c005001d063e22a800e83172f04007418788f6003a0c1cb71001d05d653c800e82e75e7400741719532003a0b6c63d001d05a62a1800e82cf186400741578802003a0aac6e1081d0536892800e818b031400741498576003a0a1c1e7001d00d601a800e827f2f3c007413d8eca003a09bd59d001d04be316800e825b5f64007412b931e003a090d709001d046e4c4800e8233221c00741119276003a084d579001d041637093a28203464400740f3a33a003a070d127001d0376370823e81af191400740d58f4a003a060c701001d02ce378800e81531bbc007408f8dd6003a040c6d1001d01ee367800e80c31b2c007405f8d4a003a027c6a3001d011634f800e807b194c007403b8ca2003a01cc6e10a1500de37082c2803b1b847cb4015856e003a005c4f5001d001e383800e80030f040008007003a0b0a003c3c3003a00e2000c3c1011e0f040a68001001e04041b580ef003a076413a80ff0332001c36c977529e6057c51281bd1dc5001e0cc801d00020404077800f16ae140400390d307de4834bb58578800f040400e81d901fe0b2c988804f007500063b8800b07861b6c112800702020054000804f006e4c4445088c101fe1d143a181d9062a351200ac2250db60f0c8a982590d6206ba000c00b078604041128001003a) (q (ReplayFast.packedGroup 6 0x1c16c813f01f2013c0a588a9022a0cb4038806f00d20094011819d07fa079454281ab00c20d4c241402180020372002c00100061614230800500ae19f40034005800616143b78033000a0004001858503321dbc23b8003003e1dbc06e810b055e00840ae8113114255cc0b6402181ba0b6c3b7862f008e0444059804d07cd001600185850332016c01a80010006056c3b784a52902008490680dd00090086010876f0002000c0ad84a505b6056400f846108de13742ab93e9145623f402e952d284a01ac06182f70ea61d0c06e81d9055e28b40ab81b908c602dc51a81f1140e44d202ec0dd0355016e0008461006a015e06e813e80a73cb40c48e9880a3004400140498102005422280e0806711dc003402f805e05ac186400181aa0004003803301aa066400080490082012e0b080028093063419c80011756147c02180030b0a60b4022873d005e5902022c18d0002010c001858f0a3e60b42c28339047a01146ea93832c8101163b68c7b0f3601da021c76d0f3a1e6416b892510e631ec11e40418bb21db431d82ac80670354019803f80021db400381610e8a0ce40c682d1000615ec2eb879d2dce563419588730f7e080c9c1823d052e375401f80d103c900ce2ea966f08ce000436c876d000e1bf40cc80030e8a2eac0c682d10086071c11a88c1305a16142218195006603b402080e51dc5010e5d580792ddd010622684670baa1d4c031875b05b61b643b6835700a62904058810502aa18ac52d40398422012201bc2af1509009e05d80068007000c1028aed004e06649c18c8f1142348a015c0930489009e0018199040a37fa001c0270b32147c28b80030252582401b8633078200aa01bc003004e166428f8517025204ec3b7938303321cbc33a8007259a3754020823d052e09dc121808d005100ae09d85990ede0f6c06496e68007000c31480270332295c0bd82e100ae00aa001c0270332295c2ca876f0096000a015c5990a2e1cbc3b780dd05b6013c196828f078e06741ed8dc3036a5b9a013c027033200ac23386790ce219d43b7817b14ae22844c58087051e00dc160803922a603740b384bb0b0637fa01cc46d0d0a19c4003823d04c256e4184806701cd00de16e8629258205ba01acbab000d00ae23391cf0069009e015938308c200dc0038bab0252500c03486f3004d00de33a846d0052118431983270e1e02143198199075218a49c1810b04aa03bc1c0403588c20f248e98a5704be04a4015c0fb0521009e0778c8e803f004400bc00101b900463b8805f01aa005c008835906aa06640138035212656a401b802b01ee06c42ee8205003d00aea0b802b0bb500de452875501a6505a01ac01103320b6c3b8815906aa005c02f80350b02107c0598dcc806b00440cc82db0ee2005c796858d03060d540b24011802e066401a801101ee057c01b858d0b0e3cb201bc199002200d407b815f05b6005c0c880b307ce160473540218eaa0c0a008c035033203543b880210eaa23040af8303002100d602f821f0ee2022c03e809e8023087c02f818b0ee20524090920d002259041ae8d1a8043066400b80d500be087c3b880210316006410282db02b2157405983e68043035410f8771006a044401b95b70bba0a94010890a806f1dc40ac815b08c2349428b80c50b02156447e81bc806b066406a805f043e58bc01a82db0a2e099c22d8306806b56dc049802b085e242a015c21f0ee217740c78143032e491a00bc1990b4e035410f8771002e0e541aa802700560a1c12781830166031c0218149136603dc27c402b802e0d5401380e1072a169c06a85790072095401a80370cf2023c054807b10721c9402682db2246003409181f101de00ac2478435008a16ec2dc80ab16790116515804d0a5e169c6d68959085100de10f877108f200da01cc017004e0e542d380d500be087c3b880390152031452480c7008605244f3800d01c5010e2d3804d0246025a01cc5a701aa00dc33c808f00f61c940269123001a03bc9f48175035500de1ac805f0ee229240c881090ea612ec460858f02bd009e1aa8359072a017c10f8771034e228401c8679004e0674ab9920d00d604c40c9814900d9009e00a80ad025a04c418a40178ee2005c450813705f5005e2d380d500be087c02180f7006e4e0c0ae835d008a05240268c6108c604943aa80f30c9e3ecc00b8027053a02dc0ff8ef91cb2149477e40178b4e0354021803702ba0d7402f80f7008a087c0a4804d18c21d543b89383024a193c7d9813308c6281c28b84bb045e016c2b480c5032203bc05b8435016611bc76d8f03145e005a022d0932b6e06c439240438b4e591401bc0d500be087c3b88043008a0dbc22f809f00b6029c01b404580fa01940044043858a16ec03f4039843e1dc40a1811b030100de10f8395207e58fc3b895a900b9005e41c81f9272e20e43dd884f09e609c2008c04d0bbe06142ef81b2801f1e7406e40078332005c08680070532003ca4081610b02058c5b48f0d18ba2284a028e8c801f058c0ae982d307222840788658800f043400b81630532003c62e88a12c8a1e74008801702c6003c450829918ba04340b096450b1a25cc07f80fd00fa0f1c040811b2aea583c052804f0976001a008c0dd002e058c00788a1053231740868864801f04340578011001e00e401b80e514c1) (ReplayFast.packedGroup 5 0xbc2c5838500410046078816302c256a47e38115023e1c7429c96ef065a180c050400d8022003404b8df88023002404194bf02be0e0407b8052801b3434b204009801a002400f8006801300340b18477001a007c0cc8011001a00240b0809517561614009936c80230034004969d000e59b411a8161031a00440d6858501060664b20938301290036004800d25c2001c06a800f8006003c439400d801258c4004800d000e0f1c439400d80124bfc003800d01ba0f14439400da5fe001c0018009001a07041e285dd05ae1dbc08d400d801a02040048137002a4bfc003821b003a0534bcc831d05f22e8454283cf0385007610d814900be000c20e820504890036004813725fe00740069356803b00541fd8048801b086c0a4805f000604e4002841c80130664006801d0006007c003804b00120114178401d8046007c00e4023800e00241788043006500761ca821f01b6176c06e81490bbd00460b18d2d02c1003600e8007002e007400380510332007400380d5043e0b6406f80250a2e0524008803101de00042bf80750f1201841be800d01523772006c00d049e4d5c245848f035204942a9831f064e12ec0164011803a001c06a80250a2e037c01380110045009e28b8199000e0d542cb846d08d602641d480071fa2049c19383810052095438740258332017c003821f05b2037c1b582050bba050c20e81071fa2049c09780552bde095419387b6803b00341ca8bab004e5bbc0b080030b4e066401980d500b2030406b803b007a17740158d3302220074012812518ea04f40c980b51af23462015c39517560584001800d006603542ee96ef007601640cc802b078e02641938125028a04f2015cbab067240f4ac68c2b024a00ac4fe809d177500ce06e803f0081009e34180e8804b1a0433b8d1d09a9006e3b78bab05ae11dc15c801a8043001c001804b02c603c4c16938308ee1614b204005840a35a2000c021000a16040cc80010ede0094003932b004e042c1578a75297e0474542402781ba087c358818b001a56aa012cd3700090086002857d0b021dbc010802388ee009a010c005033200842c0857d05b611843b784dd08ee05dc00382f705b21d4c011802506ce432453a821f284a055a012c199000a00842c0857d05b613743b78461000205dc0118a2b08ee001c17b8753027e013c0ec8353045e060c08c8191031602fc03080250aa60c9c092842b03d600b424780f51f9600cca1e819c806709bc6ef8da728ca46aa016c1ab08a2027412a8038804b14bc05f800705ee05dc02783070ab207c47d980bd145a2e84660802d1d0a0ba466b8e8303da03ac74b402388ee))) (q (ReplayFast.packedGroup 3 0x3c975800701aa000c00482af033200346fc95d1297e25c4b2294c100310046001803100120664007800525d60abc77f4003801e0014975800700120abc0088199000629d472480db2b562edca5f980701ba1a144fc8a850002066a007c005001208f43b8810b0672043c0a393ab1396229400b8176800b00440048005021608f418483010aee0cac1aa810e800b066400781a10ede0012007c0112706003a008c2d905a2001a007c011001e06641028098801f000c0cc80090ede22a4034800f25c24bfc864801b017200da007c009000e05bc1a3800f037500460cc800902c603c40088115023e21cc23b83471756) (q (ReplayFast.packedGroup 1 0x1dc400482af03320354008800d01de0004b07978d00161c540ae87250c5e061a000c00d040a03bc0048005001e4bac157819900023bea006c011000a) (ReplayFast.packedGroup 0 0x2800f25d6001c00b8003001e001497580071f8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40185 : (runProg 6 (evenMask 217) (s40185,get4 s40185 0) p40185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h112 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40185 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),Z4590,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1764 u106 106),Z5561,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6833,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z208 65),Z3759,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,Z5080,Z1160,Z1160⟩,⟨Z1957,(R Z5732 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z7160,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,Z4154,Z436,Z436⟩,⟨Z1326,Z5197,Z1326,Z1326⟩,⟨(R Z2077 u112 112),(R Z5845 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u128 Z2903 128),(R Z7450 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z720 15),Z4392,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1511 32),Z5339,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨(R u128 Z3197 128),Z7800,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z4630,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1815,(R Z5653 u106 106),Z1815,Z1815⟩,⟨Z2639,(R Z6940 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3795,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,Z5114,Z1182,Z1182⟩,⟨Z1977,(R Z5760 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2781 117),Z7248,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z522 91),Z4206,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1375 91),Z5233,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2131 u106 106),Z6054,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),(R Z7472 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4470,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5384,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6486,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z4674,Z1105,Z1105⟩,⟨(R u68 Z1853 68),Z5674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,Z7013,Z2693,Z2693⟩⟩,⟨⟨(R Z333 u79 79),Z3854,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1229 u96 96),Z5146,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2012,(R Z5781 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2818 53),Z7363,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4250,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1436 124),(R Z5269 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2216,Z6214,Z2216,Z2216⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7518 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z905,(R Z4516 u106 106),Z905,Z905⟩,⟨(R u91 Z1592 91),Z5414,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u15 Z2414 15),Z6662,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,Z4731,Z1125,Z1125⟩,⟨(R u117 Z1905 117),(R Z5708 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),(R Z7077 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z5172 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,Z5816,Z2033,Z2033⟩,⟨Z2859,(R Z7429 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4294,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1495,(R Z5297 u112 112),Z1495,Z1495⟩,⟨Z2243,(R Z6322 u16 16),Z2243,Z2243⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7644,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u91 Z958 91),Z4550,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1692 65),Z5538,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R Z6781 u16 16),Z2459,Z2459⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),Z4602,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,(R Z5566 u112 112),Z1782,Z1782⟩,⟨Z2602,Z6887,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,Z5086,Z1165,Z1165⟩,⟨Z1964,(R Z5737 u112 112),Z1964,Z1964⟩,⟨Z2753,(R Z7190 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z459 14),Z4168,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1331,Z5204,Z1331,Z1331⟩,⟨(R Z2081 u112 112),(R Z5852 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2914 57),(R Z7455 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4400,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1515 32),(R Z5356 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2332,Z6430,Z2332,Z2332⟩,⟨Z3204,Z7810,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z4648,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),Z5657,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,(R Z6944 u16 16),Z2658,Z2658⟩⟩,⟨⟨Z281,Z3806,Z281,Z281⟩,⟨(R u32 Z1196 32),Z5130,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1992,(R Z5764 u106 106),Z1992,Z1992⟩,⟨(R u117 Z2785 117),(R Z7295 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4218,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5249,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2159 u46 46),Z6114,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z7479 u16 16) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4478,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5396,Z1553,Z1553⟩,⟨Z2402,(R Z6556 u46 46),Z2402,Z2402⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,Z4692,Z1113,Z1113⟩,⟨(R u68 Z1860 68),Z5679,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2703 124),(R Z7032 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R Z5151 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2018,(R Z5788 u106 106),Z2018,Z2018⟩,⟨(R u53 Z2822 53),(R Z7401 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4268,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,(R Z5273 u106 106),Z1470,Z1470⟩,⟨Z2222,(R Z6236 u16 16),Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7540,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z914,Z4524,Z914,Z914⟩,⟨(R u32 Z1607 32),Z5523,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2418,Z6682,Z2418,Z2418⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3725,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,Z5061,Z1129,Z1129⟩,⟨(R u117 Z1913 117),(R Z5715 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z7085,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4124,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z5177 u112 112),Z1302,Z1302⟩,⟨Z2047,(R Z5822 u112 112),Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R Z7434 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4306,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1499,Z5303,Z1499,Z1499⟩,⟨(R Z2267 u60 60),(R (R Z6336 u16 16) u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7682 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4558 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),(R (R Z5544 u106 106) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6785 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z4614,Z1018,Z1018⟩,⟨Z1790,(R Z5571 u112 112),Z1790,Z1790⟩,⟨Z2609,(R Z6917 u16 16),Z2609,Z2609⟩⟩,⟨⟨(R u14 Z243 14),Z3780,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1173,(R Z5105 u106 106),Z1173,Z1173⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R u53 Z2757 53),(R Z7194 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4176,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,Z5224,Z1338,Z1338⟩,⟨(R u57 Z2089 57),Z5864,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),(R Z7459 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4406,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u14 Z1519 14),Z5369,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2342,Z6462,Z2342,Z2342⟩,⟨(R Z3233 u64 64),(R Z7827 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R Z4656 u112 112),Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R (R Z5665 u106 106) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2663 u123 123),Z6964,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨Z1205,Z5134,Z1205,Z1205⟩,⟨Z2001,(R (R Z5769 u106 106) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2789 117),(R Z7299 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4230,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5258 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2193,Z6145,Z2193,Z2193⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7486 u16 16),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z885,Z4490,Z885,Z885⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5401 u112 112),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3694,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨Z1865,(R Z5687 u112 112),Z1865,Z1865⟩,⟨(R u124 Z2709 124),(R Z7068 u16 16),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5158 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2024,(R Z5798 u112 112),Z2024,Z2024⟩,⟨(R u117 Z2836 117),(R Z7411 u16 16),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4276 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1474,Z5281,Z1474,Z1474⟩,⟨Z2230,(R Z6298 u16 16),Z2230,Z2230⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z924,Z4532,Z924,Z924⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5528,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3733,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,Z5065,Z1135,Z1135⟩,⟨Z1931,Z5720,Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z7112,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4136,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,Z5182,Z1311,Z1311⟩,⟨Z2055,Z5833,Z2055,Z2055⟩,⟨(R u128 Z2894 128),(R (R Z7440 u16 16) u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R (R u14 Z674 14) u16 16) u46 46),Z4376,(R (R (R u14 Z674 14) u16 16) u46 46),(R (R (R u14 Z674 14) u16 16) u46 46)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5309,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7733,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4570 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R Z5550 u106 106),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6790 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z4622 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,Z5580,Z1805,Z1805⟩,⟨Z2622,(R Z6935 u16 16),Z2622,Z2622⟩⟩,⟨⟨Z258,Z3789,Z258,Z258⟩,⟨Z1178,Z5109,Z1178,Z1178⟩,⟨Z1973,(R Z5753 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R (R Z7198 u16 16) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z493,Z4188,Z493,Z493⟩,⟨(R u91 Z1369 91),(R Z5228 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2123 121),(R Z5970 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z7466 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z4417,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1535,(R Z5376 u106 106),Z1535,Z1535⟩,⟨Z2347,Z6471,Z2347,Z2347⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z4668 u112 112),Z1100,Z1100⟩,⟨(R u4 Z1837 4),(R Z5670 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2669,Z6992,Z2669,Z2669⟩⟩,⟨⟨(R Z328 u79 79),Z3833,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1215,Z5140,Z1215,Z1215⟩,⟨Z2008,(R Z5774 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2808 53),(R (R Z7303 u16 16) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4238,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5264,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2207,Z6182,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z7504,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z897,Z4506,Z897,Z897⟩,⟨Z1568,Z5407,Z1568,Z1568⟩,⟨(R u15 Z2410 15),Z6642,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,Z4718,Z1121,Z1121⟩,⟨(R u53 Z1885 53),Z5697,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),(R Z7072 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5165 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2028,Z5806,Z2028,Z2028⟩,⟨(R u117 Z2846 117),(R Z7423 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z644,(R Z4287 u112 112),Z644,Z644⟩,⟨Z1479,Z5290,Z1479,Z1479⟩,⟨(R Z2239 u123 123),(R Z6312 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3092 124),Z7620,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z941 u27 27),Z4539,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5533,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6749 u16 16),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3739,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,Z5072,Z1153,Z1153⟩,⟨(R Z1949 u46 46),(R Z5725 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),(R Z7141 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4144,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,Z5189,Z1319,Z1319⟩,⟨Z2062,(R Z5839 u112 112),Z2062,Z2062⟩,⟨(R u128 Z2899 128),(R Z7445 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4384 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1507,Z5334,Z1507,Z1507⟩,⟨(R Z2320 u46 46),Z6374,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7764 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4582 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),Z5555,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3542,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),(R Z4594 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨Z2599,Z6839,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z212 65),Z3760,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R Z5081 u112 112),Z1161,Z1161⟩,⟨Z1959,(R Z5733 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2750 117),(R Z7173 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z440,(R Z4162 u112 112),Z440,Z440⟩,⟨Z1328,(R Z5198 u106 106),Z1328,Z1328⟩,⟨(R Z2078 u112 112),(R Z5846 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2904,(R Z7451 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z721 15),(R Z4394 u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5352,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2326,Z6402,Z2326,Z2326⟩,⟨(R u128 Z3198 128),Z7803,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z4634,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1816,Z5654,Z1816,Z1816⟩,⟨Z2645,(R Z6941 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨(R u32 Z1184 32),Z5127,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1982,(R (R Z5761 u106 106) u112 112),Z1982,Z1982⟩,⟨(R u117 Z2782 117),(R Z7279 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z523,Z4210,Z523,Z523⟩,⟨(R u91 Z1378 91),Z5234,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2145,Z6077,Z2145,Z2145⟩,⟨(R u121 Z2934 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4472,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5389,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6494,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,Z4678,Z1107,Z1107⟩,⟨(R u68 Z1854 68),Z5675,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2694 124),(R Z7018 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R Z1230 u96 96),(R Z5148 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2013,(R Z5782 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2819 53),(R Z7398 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4252,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R (R Z5270 u106 106) u112 112),Z1447,Z1447⟩,⟨Z2217,(R Z6220 u46 46),Z2217,Z2217⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7520,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z908,Z4518,Z908,Z908⟩,⟨Z1594,Z5417,Z1594,Z1594⟩,⟨Z2415,Z6666,Z2415,Z2415⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1126,Z4732,Z1126,Z1126⟩,⟨(R u117 Z1907 117),(R Z5709 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R (R Z7078 u16 16) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R Z5173 u112 112),Z1288,Z1288⟩,⟨Z2038,(R Z5818 u112 112),Z2038,Z2038⟩,⟨Z2878,(R (R Z7430 u16 16) u46 46),Z2878,Z2878⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4296,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1496,Z5299,Z1496,Z1496⟩,⟨Z2253,(R Z6326 u16 16),Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7649,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z961 91),Z4552,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1694 65),Z5540,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6782 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z4604,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,(R Z5567 u112 112),Z1787,Z1787⟩,⟨Z2606,Z6893,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z219 65),Z3775,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1166,Z5087,Z1166,Z1166⟩,⟨Z1965,Z5739,Z1965,Z1965⟩,⟨(R u53 Z2754 53),(R Z7191 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z464,Z4170,Z464,Z464⟩,⟨Z1335,Z5206,Z1335,Z1335⟩,⟨(R Z2082 u112 112),Z5856,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2916 57),(R Z7456 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4401,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5359,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2334,Z6442,Z2334,Z2334⟩,⟨Z3209,(R Z7819 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3618,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4650 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),Z5662,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u123 123),Z6947,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u15 Z289 15),Z3823,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u32 Z1197 32),(R Z5131 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1995,(R Z5766 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2786 117),(R Z7296 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4222,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5251 u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2160,Z6122,Z2160,Z2160⟩,⟨(R u121 Z2942 121),(R Z7480 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,Z4480,Z859,Z859⟩,⟨(R u32 Z1555 32),(R Z5397 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2403,Z6562,Z2403,Z2403⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨(R u68 Z1862 68),(R Z5680 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,(R Z7038 u16 16),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z346 4),Z3874,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R Z5153 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2021,(R Z5789 u112 112),Z2021,Z2021⟩,⟨(R u117 Z2833 117),(R Z7402 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z595,Z4270,Z595,Z595⟩,⟨Z1471,(R Z5276 u106 106),Z1471,Z1471⟩,⟨Z2224,Z6246,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z7546,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z915,(R Z4526 u112 112),Z915,Z915⟩,⟨(R u32 Z1608 32),Z5524,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u15 Z2419 15),(R Z6690 u46 46),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3726,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1130,Z5062,Z1130,Z1130⟩,⟨(R u117 Z1914 117),(R Z5716 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z7087,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4126,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z5178,Z1305,Z1305⟩,⟨Z2050,Z5827,Z2050,Z2050⟩,⟨(R u128 Z2890 128),(R Z7435 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u14 Z658 14),Z4310,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨(R u124 Z2276 124),(R Z6338 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7706,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4562 u106 106) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,(R Z5546 u106 106),Z1706,Z1706⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6787 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z4616,Z1023,Z1023⟩,⟨Z1793,Z5576,Z1793,Z1793⟩,⟨Z2610,(R Z6932 u16 16),Z2610,Z2610⟩⟩,⟨⟨(R u14 Z248 14),Z3784,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1175,Z5106,Z1175,Z1175⟩,⟨Z1970,Z5748,Z1970,Z1970⟩,⟨(R u53 Z2758 53),(R Z7195 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4182,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,(R Z5225 u106 106),Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z5865,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z7461 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4408,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u14 Z1520 14),Z5372,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2344,Z6466,Z2344,Z2344⟩,⟨(R Z3234 u64 64),Z7835,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z4658 u112 112),Z1090,Z1090⟩,⟨(R u4 Z1833 4),(R Z5666 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2665 u123 123),Z6965,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z310,Z3829,Z310,Z310⟩,⟨Z1209,Z5136,Z1209,Z1209⟩,⟨Z2003,(R (R Z5770 u106 106) u112 112),Z2003,Z2003⟩,⟨Z2805,(R Z7300 u16 16),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z561 4),Z4234,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z5259,Z1394,Z1394⟩,⟨Z2194,Z6162,Z2194,Z2194⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨Z887,Z4496,Z887,Z887⟩,⟨(R u32 Z1562 32),(R Z5402 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2407,Z6630,Z2407,Z2407⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3696,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,Z4708,Z1118,Z1118⟩,⟨Z1871,(R Z5688 u112 112),Z1871,Z1871⟩,⟨(R u124 Z2710 124),(R Z7069 u16 16),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5159,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2025,(R Z5800 u112 112),Z2025,Z2025⟩,⟨(R u117 Z2843 117),(R Z7413 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4278,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1475,Z5283,Z1475,Z1475⟩,⟨Z2233,(R Z6302 u16 16),Z2233,Z2233⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7586,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z930,Z4536,Z930,Z930⟩,⟨(R (R u32 Z1628 32) u64 64),Z5530,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2439,(R Z6733 u16 16),Z2439,Z2439⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R Z5066 u112 112),Z1137,Z1137⟩,⟨Z1937,Z5721,Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z7128,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4141,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,Z5183,Z1313,Z1313⟩,⟨Z2056,Z5834,Z2056,Z2056⟩,⟨Z2895,(R Z7441 u16 16),Z2895,Z2895⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u46 46),Z4378,(R (R (R u14 Z675 14) u16 16) u46 46),(R (R (R u14 Z675 14) u16 16) u46 46)⟩,⟨(R u32 Z1504 32),Z5312,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2316 u46 46),Z6354,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3158,Z7735,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z984 4),(R Z4572 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,Z5551,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6791 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R Z4624 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1808,Z5582,Z1808,Z1808⟩,⟨Z2623,(R Z6936 u16 16),Z2623,Z2623⟩⟩,⟨⟨Z264,Z3791,Z264,Z264⟩,⟨Z1179,Z5110,Z1179,Z1179⟩,⟨Z1974,(R (R Z5754 u106 106) u112 112),Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z7199 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z500 15),Z4190,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1370 91),Z5229,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2125 121),(R Z6042 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z7468 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4418,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1544,(R Z5378 u106 106),Z1544,Z1544⟩,⟨Z2382,Z6474,Z2382,Z2382⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z1101,(R Z4670 u112 112),Z1101,Z1101⟩,⟨(R u4 Z1838 4),(R Z5671 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,Z7003,Z2670,Z2670⟩⟩,⟨⟨(R Z329 u79 79),Z3837,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1218,(R Z5141 u112 112),Z1218,Z1218⟩,⟨Z2009,(R Z5775 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2809 53),(R Z7304 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4239,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5266,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2210,Z6186,Z2210,Z2210⟩,⟨(R u57 Z2954 57),Z7506,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z899,Z4510,Z899,Z899⟩,⟨(R u15 Z1569 15),Z5408,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2411 15),Z6654,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3712,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1122,Z4720,Z1122,Z1122⟩,⟨(R u53 Z1891 53),Z5703,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),(R Z7073 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5166,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2029,Z5807,Z2029,Z2029⟩,⟨(R u117 Z2847 117),(R Z7424 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z645,(R Z4288 u112 112),Z645,Z645⟩,⟨Z1481,Z5291,Z1481,Z1481⟩,⟨(R Z2240 u123 123),(R Z6314 u16 16),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7637,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4540,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5534,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6764 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3741,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z5074,Z1155,Z1155⟩,⟨Z1952,Z5728,Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z7142,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4146,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,Z5192,Z1320,Z1320⟩,⟨Z2066,(R Z5841 u112 112),Z2066,Z2066⟩,⟨(R u128 Z2900 128),(R Z7447 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4386,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u14 Z1508 14),Z5335,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2321,Z6377,Z2321,Z2321⟩,⟨(R (R Z3182 u46 46) u64 64),Z7785,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4584 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,Z5557,Z1761,Z1761⟩,⟨Z2576,Z6812,Z2576,Z2576⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R Z4596 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1773,Z5564,Z1773,Z1773⟩,⟨Z2600,Z6850,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z213 65),Z3761,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,Z5082,Z1163,Z1163⟩,⟨Z1961,(R Z5734 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R Z7188 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4164 u112 112),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1329,Z5199,Z1329,Z1329⟩,⟨Z2079,(R Z5848 u112 112),Z2079,Z2079⟩,⟨(R u128 Z2905 128),(R Z7453 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4396 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1513 32),(R Z5353 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2328,Z6425,Z2328,Z2328⟩,⟨(R u128 Z3199 128),Z7805,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z4636,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1817,Z5655,Z1817,Z1817⟩,⟨Z2646,(R (R Z6942 u16 16) u46 46),Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3801,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1186,(R Z5128 u106 106),Z1186,Z1186⟩,⟨Z1984,(R Z5762 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z7280,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4212,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1379 91),Z5247,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨(R u121 Z2939 121),(R Z7476 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4474 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1551 u78 78),(R Z5390 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6509,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3680,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z4686,Z1108,Z1108⟩,⟨(R u68 Z1857 68),Z5676,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2697 124),(R Z7023 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1231,(R Z5149 u106 106),Z1231,Z1231⟩,⟨Z2014,(R Z5784 u106 106),Z2014,Z2014⟩,⟨(R u53 Z2820 53),(R Z7399 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4258,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1464,(R Z5271 u106 106),Z1464,Z1464⟩,⟨Z2219,Z6222,Z2219,Z2219⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7522,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z911,Z4520,Z911,Z911⟩,⟨(R u91 Z1597 91),Z5521,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u15 Z2416 15),(R Z6676 u46 46),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1127,Z5057,Z1127,Z1127⟩,⟨(R u117 Z1909 117),(R (R Z5710 u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),(R Z7079 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,Z3970,Z384,Z384⟩,⟨Z1299,(R Z5174 u112 112),Z1299,Z1299⟩,⟨Z2039,(R Z5819 u112 112),Z2039,Z2039⟩,⟨(R Z2880 u64 64),(R Z7431 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4298,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1497,Z5301,Z1497,Z1497⟩,⟨Z2255,(R Z6330 u16 16),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7661,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z966,(R Z4554 u106 106),Z966,Z966⟩,⟨(R u65 Z1698 65),Z5541,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6783 u16 16),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z4606,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,(R Z5568 u112 112),Z1788,Z1788⟩,⟨Z2607,Z6895,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3776,Z225,Z225⟩,⟨Z1169,Z5103,Z1169,Z1169⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z7192 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z469,Z4174,Z469,Z469⟩,⟨Z1336,Z5207,Z1336,Z1336⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R (R Z7457 u16 16) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4402,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R u14 Z1517 14),Z5362,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2336,Z6450,Z2336,Z2336⟩,⟨Z3211,Z7820,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3619,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R Z4652 u112 112),Z1070,Z1070⟩,⟨(R u4 Z1827 4),(R Z5663 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u123 123),Z6953,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u15 Z295 15),Z3826,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u32 Z1200 32),Z5132,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1998,(R Z5767 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2787 117),(R Z7297 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4226 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5254,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2161 u46 46),Z6126,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z7483 u16 16) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,(R Z4486 u112 112),Z864,Z864⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5398 u112 112),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2404,Z6577,Z2404,Z2404⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3690,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1115,Z4696,Z1115,Z1115⟩,⟨(R u68 Z1863 68),Z5683,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2706 124),(R Z7053 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R Z5156 u106 106),Z1235,Z1235⟩,⟨Z2022,Z5792,Z2022,Z2022⟩,⟨(R u117 Z2834 117),(R (R Z7407 u16 16) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z599,Z4272,Z599,Z599⟩,⟨Z1472,(R Z5278 u112 112),Z1472,Z1472⟩,⟨Z2226,(R Z6280 u46 46),Z2226,Z2226⟩,⟨(R u57 Z3010 57),Z7554,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z916,(R Z4528 u112 112),Z916,Z916⟩,⟨(R u32 Z1611 32),(R Z5525 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2420 15),(R Z6694 u46 46),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1131,(R Z5063 u106 106),Z1131,Z1131⟩,⟨(R u117 Z1917 117),(R Z5718 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),(R Z7091 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4128,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1308,Z5179,Z1308,Z1308⟩,⟨Z2052,Z5828,Z2052,Z2052⟩,⟨Z2891,(R Z7438 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z660 14),Z4312,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1501 32),Z5306,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2278 124),(R Z6340 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7721,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4564 u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,(R Z5547 u106 106),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6788 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z4618,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1796,Z5577,Z1796,Z1796⟩,⟨Z2611,(R Z6933 u16 16),Z2611,Z2611⟩⟩,⟨⟨Z251,Z3786,Z251,Z251⟩,⟨Z1176,Z5107,Z1176,Z1176⟩,⟨Z1971,Z5749,Z1971,Z1971⟩,⟨(R u53 Z2759 53),(R Z7196 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4184,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1340,Z5226,Z1340,Z1340⟩,⟨(R u57 Z2102 57),Z5868,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),(R Z7462 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4414,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1531,(R Z5374 u106 106),Z1531,Z1531⟩,⟨Z2345,Z6469,Z2345,Z2345⟩,⟨(R Z3235 u64 64),(R Z7837 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R Z4660 u112 112),Z1093,Z1093⟩,⟨(R u4 Z1834 4),(R Z5667 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R Z6967 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z317,Z3830,Z317,Z317⟩,⟨Z1211,Z5137,Z1211,Z1211⟩,⟨Z2005,(R (R Z5772 u106 106) u112 112),Z2005,Z2005⟩,⟨Z2806,(R Z7301 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z566 4),Z4236,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),Z5260,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2196,(R Z6174 u16 16),Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z7501,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z890,Z4498,Z890,Z890⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5403,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u15 Z2408 15),Z6634,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,Z4714,Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R Z5691 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2715,(R Z7070 u16 16),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z5161,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2026,(R Z5801 u112 112),Z2026,Z2026⟩,⟨(R u117 Z2844 117),(R Z7417 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4282,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1476,(R Z5285 u112 112),Z1476,Z1476⟩,⟨(R Z2236 u123 123),(R Z6306 u16 16),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7606,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z938 u27 27),Z4537,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5531,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2441,Z6734,Z2441,Z2441⟩,Z3451⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3737,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1141,Z5067,Z1141,Z1141⟩,⟨(R Z1945 u46 46),Z5723,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2742 117),Z7134,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4142,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1314,Z5186,Z1314,Z1314⟩,⟨Z2059,Z5837,Z2059,Z2059⟩,⟨(R u128 Z2896 128),(R Z7442 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u46 46),Z4380,(R (R (R u14 Z676 14) u16 16) u46 46),(R (R (R u14 Z676 14) u16 16) u46 46)⟩,⟨Z1505,Z5328,Z1505,Z1505⟩,⟨(R Z2318 u46 46),Z6358,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7739,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4574 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,(R Z5552 u112 112),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6794,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3594,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z4626,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1813,Z5583,Z1813,Z1813⟩,⟨Z2634,(R Z6937 u16 16),Z2634,Z2634⟩⟩,⟨⟨Z270,Z3793,Z270,Z270⟩,⟨Z1180,Z5111,Z1180,Z1180⟩,⟨Z1975,(R Z5755 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z7200 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z506 15),Z4192,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1372 91),Z5230,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2126 121),(R Z6044 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R (R Z7470 u16 16) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4419,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5381 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6478 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z4671 u112 112),Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z5672,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2691 u60 60),Z7009,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z330,Z3840,Z330,Z330⟩,⟨Z1221,Z5142,Z1221,Z1221⟩,⟨Z2010,(R Z5778 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2810 53),(R Z7305 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4240,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5267,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨(R u57 Z2955 57),(R Z7508 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z901,Z4512,Z901,Z901⟩,⟨(R u15 Z1573 15),Z5411,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2412,(R Z6658 u46 46),Z2412,Z2412⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1123,Z4729,Z1123,Z1123⟩,⟨(R u117 Z1900 117),Z5704,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R Z7074 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5168,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨(R u117 Z2848 117),(R Z7425 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4290,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1485,(R Z5294 u112 112),Z1485,Z1485⟩,⟨(R Z2241 u123 123),(R Z6316 u16 16),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7641,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u91 Z954 91),Z4546,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1663 1),(R Z5535 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6779 u16 16),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3756,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,Z5076,Z1157,Z1157⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z7146,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4148,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5194,Z1322,Z1322⟩,⟨Z2068,(R Z5842 u112 112),Z2068,Z2068⟩,⟨Z2901,(R Z7448 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z718 15),Z4388,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1509,Z5336,Z1509,Z1509⟩,⟨Z2322,Z6382,Z2322,Z2322⟩,⟨(R Z3183 u46 46),(R Z7791 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4586 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),Z5558,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6819,Z2581,Z2581⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z4598,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1779,Z5565,Z1779,Z1779⟩,⟨Z2601,(R Z6886 u16 16),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z214 65),Z3762,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,Z5084,Z1164,Z1164⟩,⟨Z1963,(R Z5736 u112 112),Z1963,Z1963⟩,⟨(R u117 Z2752 117),(R Z7189 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z453 14),Z4166,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1330,(R Z5201 u112 112),Z1330,Z1330⟩,⟨(R Z2080 u112 112),(R Z5849 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2908,(R Z7454 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u15 Z723 15),Z4398,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5354,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2330,Z6426,Z2330,Z2330⟩,⟨(R u128 Z3200 128),Z7806,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z4646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1818,(R Z5656 u112 112),Z1818,Z1818⟩,⟨Z2649,(R Z6943 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R Z280 u78 78),Z3803,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1191 32),Z5129,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1986,(R Z5763 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2784 117),(R Z7294 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4214 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1384 91),(R Z5248 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2157 u46 46),(R Z6110 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),(R Z7477 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4476 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5393,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2401,Z6534,Z2401,Z2401⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨(R u68 Z1859 68),Z5678,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R Z7031 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),(R (R Z5150 u106 106) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2016,(R Z5785 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2821 53),(R Z7400 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4266,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,(R Z5272 u106 106),Z1469,Z1469⟩,⟨Z2220,(R Z6234 u16 16),Z2220,Z2220⟩,⟨(R u121 Z2977 121),(R Z7527 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z913,Z4522,Z913,Z913⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5522 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u15 Z2417 15),Z6678,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1128,Z5059,Z1128,Z1128⟩,⟨(R u117 Z1911 117),(R Z5713 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z7080 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,⟨Z1300,(R Z5176 u112 112),Z1300,Z1300⟩,⟨Z2044,(R Z5821 u112 112),Z2044,Z2044⟩,⟨(R Z2881 u64 64),(R Z7432 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4300,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1498,Z5302,Z1498,Z1498⟩,⟨(R Z2266 u60 60),(R (R Z6334 u16 16) u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7676,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z970,(R Z4556 u106 106),Z970,Z970⟩,⟨(R u65 Z1700 65),(R Z5543 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6784 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z4608,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R Z5570 u112 112),Z1789,Z1789⟩,⟨Z2608,(R Z6902 u16 16),Z2608,Z2608⟩⟩,⟨⟨Z228,Z3778,Z228,Z228⟩,⟨Z1172,Z5104,Z1172,Z1172⟩,⟨Z1968,Z5743,Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R Z7193 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4175,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,Z5223,Z1337,Z1337⟩,⟨(R u57 Z2086 57),Z5862,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R Z7458 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4403,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1518,(R Z5366 u112 112),Z1518,Z1518⟩,⟨Z2339,Z6453,Z2339,Z2339⟩,⟨(R Z3232 u64 64),Z7825,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R Z4654 u112 112),Z1076,Z1076⟩,⟨(R u4 Z1828 4),(R Z5664 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,Z6961,Z2662,Z2662⟩⟩,⟨⟨(R u15 Z301 15),Z3827,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1202 32),Z5133,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2000,(R (R Z5768 u106 106) u112 112),Z2000,Z2000⟩,⟨(R u117 Z2788 117),(R Z7298 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4228 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5257,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R (R Z7484 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z882,(R Z4488 u112 112),Z882,Z882⟩,⟨(R u32 Z1557 32),(R Z5399 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u15 Z2405 15),Z6606,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3333⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨(R u68 Z1864 68),Z5686,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2707 124),(R Z7064 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z5157,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2023,Z5795,Z2023,Z2023⟩,⟨(R u117 Z2835 117),(R Z7408 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R Z4274 u106 106),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1473,Z5280,Z1473,Z1473⟩,⟨Z2228,(R Z6294 u16 16),Z2228,Z2228⟩,⟨(R u57 Z3011 57),Z7567,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z917,Z4530,Z917,Z917⟩,⟨(R u32 Z1617 32),Z5527,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u15 Z2421 15),(R Z6716 u16 16),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3730,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1132,Z5064,Z1132,Z1132⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z7108,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,Z5181,Z1310,Z1310⟩,⟨Z2053,Z5830,Z2053,Z2053⟩,⟨(R u128 Z2893 128),(R Z7439 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4374,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1502 32),Z5308,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6342 u16 16),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7727 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4566 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R Z5549 u106 106),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6789 u16 16) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z4620,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,Z5579,Z1802,Z1802⟩,⟨Z2613,(R Z6934 u16 16),Z2613,Z2613⟩⟩,⟨⟨Z257,Z3787,Z257,Z257⟩,⟨Z1177,(R Z5108 u112 112),Z1177,Z1177⟩,⟨Z1972,Z5752,Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R Z7197 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4186,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),Z5227,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2121 121),Z5871,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R (R Z7464 u16 16) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4416,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1533,(R (R Z5375 u106 106) u112 112),Z1533,Z1533⟩,⟨Z2346,Z6470,Z2346,Z2346⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R Z4666 u112 112),Z1098,Z1098⟩,⟨(R u4 Z1836 4),(R Z5668 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z6976,Z2667,Z2667⟩⟩,⟨⟨Z323,Z3832,Z323,Z323⟩,⟨Z1212,Z5139,Z1212,Z1212⟩,⟨Z2007,(R (R Z5773 u106 106) u112 112),Z2007,Z2007⟩,⟨(R u53 Z2807 53),(R Z7302 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4237,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5261 u112 112),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2198,(R Z6176 u16 16),Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z7502,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z895,Z4500,Z895,Z895⟩,⟨(R u15 Z1567 15),Z5404,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2409,(R Z6640 u46 46),Z2409,Z2409⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3708,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1120,Z4716,Z1120,Z1120⟩,⟨(R u53 Z1879 53),(R Z5692 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),(R Z7071 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z5164,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2027,Z5802,Z2027,Z2027⟩,⟨(R u117 Z2845 117),(R (R Z7419 u16 16) u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4286 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1478,Z5288,Z1478,Z1478⟩,⟨(R Z2238 u123 123),(R Z6310 u16 16),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7619 u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z940,Z4538,Z940,Z940⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5532 u106 106),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2444,Z6742,Z2444,Z2444⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3738,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,Z5071,Z1151,Z1151⟩,⟨(R Z1948 u46 46),Z5724,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),Z7135,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4143,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z5188,Z1316,Z1316⟩,⟨Z2060,(R Z5838 u112 112),Z2060,Z2060⟩,⟨Z2897,(R Z7444 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u46 46),(R Z4382 u106 106),(R (R (R u14 Z678 14) u16 16) u46 46),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨(R u14 Z1506 14),(R Z5333 u112 112),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2319 u46 46),Z6362,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3180 u64 64),(R Z7744 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4576 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,Z5554,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6796,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z4628,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨Z2635,(R Z6939 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R Z275 u78 78),Z3794,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,Z5113,Z1181,Z1181⟩,⟨Z1976,(R Z5757 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2780 117),Z7209,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4198,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1373 91),Z5231,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2128 121),Z6050,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z7471 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4420,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1548 u96 96),(R Z5383 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6480 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R Z4672 u112 112),Z1104,Z1104⟩,⟨(R u68 Z1851 68),(R Z5673 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2692 u60 60),Z7010,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z332 u79 79),Z3841,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1224,Z5144,Z1224,Z1224⟩,⟨Z2011,(R Z5779 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2817 53),Z7353,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4246,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1435 124),(R Z5268 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2215,Z6210,Z2215,Z2215⟩,⟨(R u57 Z2956 57),Z7510,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z903,(R Z4514 u106 106),Z903,Z903⟩,⟨(R u91 Z1590 91),Z5413,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2413,(R Z6660 u46 46),Z2413,Z2413⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1124,Z4730,Z1124,Z1124⟩,⟨(R u117 Z1903 117),Z5707,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z7076 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z5171,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2032,Z5813,Z2032,Z2032⟩,⟨Z2857,(R Z7428 u16 16),Z2857,Z2857⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4291,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1487,(R Z5296 u112 112),Z1487,Z1487⟩,⟨Z2242,(R Z6318 u16 16),Z2242,Z2242⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7643,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z956,Z4548,Z956,Z956⟩,⟨(R u65 Z1689 65),Z5537,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6780 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3758,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,Z5077,Z1158,Z1158⟩,⟨Z1955,Z5731,Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z7152,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4150 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,Z5196,Z1325,Z1325⟩,⟨Z2072,(R Z5843 u112 112),Z2072,Z2072⟩,⟨(R u128 Z2902 128),(R (R Z7449 u16 16) u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4390,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u14 Z1510 14),Z5338,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2323,(R Z6388 u46 46),Z2323,Z2323⟩,⟨(R u128 Z3196 128),Z7797,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4588 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1763 u106 106),(R Z5559 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6823,Z2582,Z2582⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40185 ok40185)
