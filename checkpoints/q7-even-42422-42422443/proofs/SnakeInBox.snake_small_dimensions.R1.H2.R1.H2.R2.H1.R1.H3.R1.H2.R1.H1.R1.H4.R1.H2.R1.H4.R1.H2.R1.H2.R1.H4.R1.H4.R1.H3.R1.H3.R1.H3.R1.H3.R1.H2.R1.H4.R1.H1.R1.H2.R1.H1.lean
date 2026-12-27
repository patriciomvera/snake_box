import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s26804 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 124805308432416) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 720660612841209878) (lf 2056431) (lf 2056431))) (node (node (lf 1384581) (lf 94564040146949) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 8486466144289054965814) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966672) (lf 846777891659677752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 120958091477040) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 1035940073541779532) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 9371909873022863589454) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15034196172) (lf 693636815382560780) (lf 15034196172) (lf 15034196172)) (node (lf 1007675) (lf 999920074293493792) (lf 1007675) (lf 1007675))) (node (node (lf 6375858191) (lf 1135033558861054054) (lf 6375858191) (lf 6375858191)) (node (lf 1026930679425286276) (lf 1022395190134030348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 7010483402019495477262) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 1044956073788506192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 131955220676686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 16846127258) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 8560009908611962896406) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 13691297868) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 102260621869114) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 972880880249536572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 972881983452151870) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 117656804573268) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 1008923970718318676) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 7231844329804901122060) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 990906278371524646) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 693636815919431700) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 139652339056726) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 1022435873407041568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 990896381692985366) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 17046683655) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 9372080998813587701818) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 1022431477776384068) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 1044957169676255326) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 117656804606038) (lf 5973155865) (lf 5973155865)) (node (lf 12819341497) (lf 1008923970718351446) (lf 12819341497) (lf 12819341497)) (node (lf 139653010940110) (lf 8560145011103226118156) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195139) (lf 8191210153817619808312) (lf 3195139) (lf 3195139))) (node (node (lf 10846928731713944436742) (lf 918828887621337132) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270279) (lf 1022431474152505358) (lf 14564270279) (lf 14564270279)) (node (lf 15638257893) (lf 999883789604470804) (lf 15638257893) (lf 15638257893)) (lf 3342661))) (node (node (node (lf 335877) (lf 3441023) (lf 335877) (lf 335877)) (node (lf 11476983951) (lf 139653412798566) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 1022420480646676518) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 120957017735200) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956877) (lf 1026922978682372154) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 9371954907919625748556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 138003475005528) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798329) (lf 8191201133424225517600) (lf 16577798329) (lf 16577798329))) (node (node (lf 102264984453258) (lf 138546787336197) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 1135032458745249882) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 6936651389728249266190) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162391) (lf 8191237178713918963774) (lf 3162391) (lf 3162391))) (node (node (lf 3288670245) (lf 102266795671606) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1022439171136667668) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 8191183112428646236180) (lf 893027) (lf 893027)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 113263388508236) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 124806382174256) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 855768601662570518) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 1026915279751708679) (lf 1646737) (lf 1646737)) (node (lf 16174686381) (lf 9298167919530025418806) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 124809335210040) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 855785094605422648) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1144026463994478597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 1135020364117262414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 8191029985643268849676) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 990893084097576996) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1135039056553410672) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 1022405085738827788) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 6936768483318561112078) (lf 1892579) (lf 1892579)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3260777) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 737364) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 1022407286104293408) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 8191102048734865047574) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 1089626) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 8855401027962940342330) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587159) (lf 124809335242812) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 120959433654340) (lf 1859763) (lf 1859763))) (node (node (lf 963870386017198214) (lf 123154362794068) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 69823216705591) (lf 123151745499220) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 990883186882166796) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443678910) (lf 990896383437815856) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773096719422698307588) (lf 139649520484396) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528773) (lf 1022398488803180558) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 6936651393026784149524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 16107044954) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 1130525562998865952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 990906277297782806) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 100061195714565) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 1026932871938080844) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1022439174357893188) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 990883188224344096) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 8412724221582542372950) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018385) (lf 990906276626694156) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 990906279579484216) (lf 3514795) (lf 3514795))) (node (node (lf 12282306727) (lf 9371873825534146887724) (lf 12282306727) (lf 12282306727)) (node (lf 15638012101) (lf 1022439170734014478) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 990879888884105236) (lf 132506789404841) (lf 132506789404841)) (lf 3260743))) (node (node (node (lf 598033) (lf 3244417) (lf 598033) (lf 598033)) (node (lf 16040583311) (lf 837769591886659638) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 124809335062566) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 846766900234387492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 927853682350473292) (lf 10805715085) (lf 10805715085)) (node (lf 1405154423445192728) (lf 9372081008709192351820) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709622509721) (lf 127558584336488) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443449529) (lf 7674701306558673305632) (lf 16443449529) (lf 16443449529))) (node (node (lf 4093812749) (lf 1026943869403299936) (lf 4093812749) (lf 4093812749)) (node (lf 13624729795) (lf 1144046255204073562) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8559964868217642598414) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375389) (lf 990910678028714046) (lf 3375389) (lf 3375389))) (node (node (lf 7046832169) (lf 123157516910646) (lf 7046832169) (lf 7046832169)) (node (lf 12248998395249496195084) (lf 1022408384944848918) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909387) (lf 8191201126827155750932) (lf 909387) (lf 909387)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 123158993305676) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 138001327013948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 972862191974416406) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7379454317793767374980) (lf 1135001673158066220) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 9298194941127789690934) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 855787291548303420) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 855787293628678204) (lf 2023669) (lf 2023669))) (node (node (lf 83572884127876) (lf 963883579015348302) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 9371954909019137376334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 846761401736724492) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 990906278237306916) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6509830161) (lf 1144052852877934716) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1022418279878557708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 990895281644470286) (lf 57731139018789) (lf 57731139018789)) (lf 3260721))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 16107044948) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606508239) (lf 846764697520144416) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484325) (lf 7010591492808599076886) (lf 16980484325) (lf 16980484325))) (node (node (lf 5167751181) (lf 15435874309) (lf 5167751181) (lf 5167751181)) (node (lf 34638441930791) (lf 8412724206189379584058) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 1044938474623098940) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 972891879056801872) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 126452897726548) (lf 2214797335) (lf 2214797335)) (node (lf 1564859) (lf 1026943867054456916) (lf 1564859) (lf 1564859)) (node (lf 8523604047) (lf 990893082486964236) (lf 8523604047) (lf 8523604047)) (node (lf 8523849841) (lf 990906279042613296) (lf 8523849841) (lf 8523849841))) (node (node (lf 125905692598437) (lf 7896026213243641315372) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 1022405085873045518) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 720660612706992148) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 11879669903) (lf 131956428636256) (lf 11879669903) (lf 11879669903)) (node (lf 62127843434573) (lf 846766896543399972) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 747685509408800800) (lf 1974511) (lf 1974511))) (node (node (lf 3288473615) (lf 1080963975187660854) (lf 3288473615) (lf 3288473615)) (node (lf 100617327796375) (lf 1144026463994544204) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 124809335324742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 7010591498306157215776) (lf 2023607) (lf 2023607))) (node (node (lf 12416458905) (lf 1144031962157006934) (lf 12416458905) (lf 12416458905)) (node (lf 12685025441) (lf 9298239994716249522262) (lf 12685025441) (lf 12685025441)) (node (lf 53332689952801) (lf 1044956069225103372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 999920075904106552) (lf 3227913) (lf 3227913))) (node (node (lf 15503515811) (lf 1135001672419541036) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 1022413882368851988) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 7010510426915794632724) (lf 132506789388489) (lf 132506789388489)) (lf 3440973))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071961176731369614) (lf 918834385179476022) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353741) (lf 1022424879364341808) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 846767999746015270) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027071633) (lf 963882479503720524) (lf 14027071633) (lf 14027071633)) (node (lf 12416639129) (lf 1080977167783460942) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 8190993956846249820172) (lf 15101272217) (lf 15101272217)) (node (lf 135256306548920) (lf 8560145022098342395936) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 4228128791) (lf 1135030260460388448) (lf 4228128791) (lf 4228128791)) (node (lf 55531042086981) (lf 9298240000213807661152) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 855768601125699598) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408159) (lf 999920076709412932) (lf 3408159) (lf 3408159))) (node (node (lf 12416524455) (lf 139650191573046) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 1022420479572934678) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 990899680093700116) (lf 614443) (lf 614443)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 138552156323916) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784583) (lf 124807858569286) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 6936696430122569564182) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 12482723845) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 8855355991966666555450) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 891816086956720188) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 972880883940524092) (lf 2007219) (lf 2007219))) (node (node (lf 5838921751) (lf 1080977169327194190) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 9298194954321929224270) (lf 8389107771) (lf 8389107771)) (node (lf 6510338135) (lf 120956614967308) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 990893084231794726) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 11543412780) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1022424876948422668) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 990900779202691086) (lf 130307766132933) (lf 130307766132933)) (lf 3506487))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491847) (lf 1022424878290599968) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484269) (lf 7674692293861860409366) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 16912523388) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508503) (lf 8855464078357723643962) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1022435875420307518) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 120960775831640) (lf 2007269) (lf 2007269))) (node (node (lf 3825410069) (lf 139646433132549) (lf 3825410069) (lf 3825410069)) (node (lf 2089151) (lf 1144039658134208596) (lf 2089151) (lf 2089151)) (node (lf 140202699579599) (lf 990895281510252556) (lf 140202699579599) (lf 140202699579599)) (node (lf 1729451534465237088) (lf 1044956071641022512) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 1026915284114751620) (lf 9297978762848117375020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094345) (lf 1022418280012775438) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 855768601528352788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205))) (node (node (node (lf 335879) (lf 3539325) (lf 335879) (lf 335879)) (node (lf 12819243151) (lf 138553766936676) (lf 12819243151) (lf 12819243151)) (node (lf 101553310987325458780586000) (lf 1022431475628900388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 882793498230161440) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 102263507550266) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 9298122895628379537484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 138003474939984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7010609512704666730528) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 125353386082394) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222547104) (lf 1080987063388209242) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510288929) (lf 8191020979543525720078) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 8191237177614407335996) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 8855446056262632734764) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1130506870495608852) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 6936804515414115024916) (lf 16175145161) (lf 16175145161)) (lf 3408207))) (node (node (node (lf 1384583) (lf 927836090164428844) (lf 1384583) (lf 1384583)) (node (lf 1369121227708629008) (lf 9298086854736732602422) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 132506252353681) (lf 124809335144496) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 855780696558911536) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 1008918475643289676) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 8412679181188222074958) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547588464714) (lf 7010429357724455305228) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 2056315) (lf 990906277968871456) (lf 2056315) (lf 2056315))) (node (node (lf 6375858209) (lf 1135032459349426276) (lf 6375858209) (lf 6375858209)) (node (lf 125907840311491) (lf 9298240003512342544486) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 120956614983694) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227941) (lf 999920076843630662) (lf 3227941) (lf 3227941))) (node (node (lf 15637749925) (lf 117660227125306) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 1022435872735952918) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 990910675210141716) (lf 2056429) (lf 2056429)) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 3959791659) (lf 131953878499386) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629957) (lf 137999447965728) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958091) (lf 792718206879268886) (lf 1958091) (lf 1958091))) (node (node (lf 1646725) (lf 94566926204972) (lf 1646725) (lf 1646725)) (node (lf 11879686313) (lf 9298122883533751631926) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906933904) (lf 1022420481854636088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 999895884635029552) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 1080976068271767557) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 1008919572671840334) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913268957) (lf 6936651388628737638412) (lf 16913268957) (lf 16913268957)) (node (lf 2072827) (lf 1044956070567280672) (lf 2072827) (lf 2072827))) (node (node (lf 1288081172622131214) (lf 1135033558995271782) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1026932878448541828) (lf 1022398488668962828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811075) (lf 990879888481452046) (lf 811075) (lf 811075)) (node (lf 3326247) (lf 8560289163674697580624) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3506535) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 138552290541646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 124809469182046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 8191093041535610290198) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 688133) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 1008908577555513402) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 1022435875286089788) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056419) (lf 120959031001150) (lf 2056419) (lf 2056419))) (node (node (lf 819738705199775878) (lf 6040485893) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 138551150198956) (lf 1080981565829988436) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376087639) (lf 990879888347234316) (lf 6376087639) (lf 6376087639)) (node (lf 140204310257855) (lf 990893084902883376) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 124809334849548) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 5903633724897170210836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309881))) (node (node (node (lf 122887) (lf 3506547) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 15033172058) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 124809335013408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751535) (lf 8191210135125922136086) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301723147) (lf 17046757502) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730988573316399126) (lf 7896134317226884448332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 1022435875822960708) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 7010501426313609642016) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 1008923973335646294) (lf 10268893333) (lf 10268893333)) (node (lf 12819341489) (lf 1080981565830021206) (lf 12819341489) (lf 12819341489)) (node (lf 1144037465621446862) (lf 7674728317161321299980) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326211) (lf 990899682509619256) (lf 3326211) (lf 3326211))) (node (node (lf 10847144904496058220550) (lf 8855355984270085161004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 1022435872199081998) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659657) (lf 6789122476433113088020) (lf 128108608659657) (lf 128108608659657)) (lf 3162439))) (node (node (node (lf 598021) (lf 3473791) (lf 598021) (lf 598021)) (node (lf 12819193999) (lf 138554572243056) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 1022424878693253158) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 999887088542007328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 8486529206778466173004) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1022439175700070488) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577667257) (lf 8560136014899087638560) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214764557) (lf 138547391594586) (lf 2214764557) (lf 2214764557)) (node (lf 13356277955) (lf 1144039658134208602) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7010438366023221690382) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211543) (lf 8191246185913173721150) (lf 3211543) (lf 3211543))) (node (node (lf 3825541157) (lf 112162400469046) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 7010609506107596963860) (lf 893003) (lf 893003)) (lf 3293521)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 13690896460) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 138000521707568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 882790199426842646) (lf 2056395) (lf 2056395))) (node (node (lf 1384601) (lf 1080958477495304236) (lf 1384601) (lf 1384601)) (node (lf 1450153) (lf 9371954895824997842998) (lf 1450153) (lf 1450153)) (node (lf 6107603027) (lf 138003474743352) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 936849887898239032) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 1144027563506221134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 720660612170121228) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 8191183121224739258404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 270361) (lf 1144046255204073479) (lf 270361) (lf 270361)) (node (lf 98530627489893313900199942) (lf 1022407284762116108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 990888684574605326) (lf 1859779) (lf 1859779)) (lf 3522861))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 15033172052) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 1022408385615937568) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980517101) (lf 990888685111476246) (lf 16980517101) (lf 16980517101))) (node (node (lf 5167489035) (lf 15033475168) (lf 5167489035) (lf 5167489035)) (node (lf 1499191) (lf 9298122885732774887482) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 138003474776124) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 999906879751307332) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 125351037140997) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341883) (lf 125351037190228) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418639) (lf 6936768482219049484300) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443547838) (lf 7674728336952530599984) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274378863047984037892) (lf 7527091331768779194412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1022399588314824718) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 7010438369321756573716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 16912449626) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092016033906830) (lf 1044959918857977888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 8191291199919214952470) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1035940071327039564) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 1044959921273897028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 7010555469509138186272) (lf 2089207) (lf 2089207))) (node (node (lf 10805780629) (lf 1080981565829988357) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 9298167937122211463254) (lf 12819243169) (lf 12819243169)) (node (lf 6510338137) (lf 8191291194421656813580) (lf 6510338137) (lf 6510338137)) (node (lf 3383707) (lf 8191291218610912624696) (lf 3383707) (lf 3383707))) (node (node (lf 15503532199) (lf 94564040474668) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 1044959917650018318) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 8191075026037589147668) (lf 15638257865) (lf 15638257865)) (lf 3293511))) (node (node (node (lf 335897) (lf 3277185) (lf 335897) (lf 335897)) (node (lf 855780697633505422) (lf 8264979114614571089974) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595473) (lf 1022418282294476848) (lf 132505178595473) (lf 132505178595473)) (node (lf 7583965233) (lf 120957286170660) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879456909) (lf 927853682484691020) (lf 11879456909) (lf 11879456909)) (node (lf 171527639466008) (lf 963883575726997582) (lf 171527639466008) (lf 171527639466008)) (node (lf 14564384969) (lf 693632417335984140) (lf 14564384969) (lf 14564384969)) (node (lf 15638143161) (lf 7969849211738563002400) (lf 15638143161) (lf 15638143161))) (node (node (lf 156134677938188) (lf 1035951068658057312) (lf 156134677938188) (lf 156134677938188)) (node (lf 14161600707) (lf 1144052852273938522) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 720660612304338958) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 8191327250706466537534) (lf 3490077) (lf 3490077))) (node (node (lf 7046897705) (lf 125356540198966) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386380) (lf 1022413882503069718) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909355) (lf 990896381558767636) (lf 909355) (lf 909355)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 125358016593996) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 124807321698366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 120956615049238) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 1144008871808172039) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 9372080996614564446262) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 882808887701962812) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 882808891392950332) (lf 2056437) (lf 2056437))) (node (node (lf 10000416900) (lf 113258758094926) (lf 10000416900) (lf 10000416900)) (node (lf 1548349) (lf 8486529207877977800782) (lf 1548349) (lf 1548349)) (node (lf 6510338139) (lf 855768600991481868) (lf 6510338139) (lf 6510338139)) (node (lf 1139548161054703804) (lf 999920074561929252) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100813465) (lf 100067101294636) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 846753702403866636) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 8191201123528620867598) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 16912449620) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 1022420480244023328) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 990893083158052886) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 16107044869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 8855446063959214129210) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 1044959920737026108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 120960238960720) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 131948912214021) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 1135030259721961556) (lf 17114325179) (lf 17114325179)) (node (lf 123710025162959) (lf 8191183108030599725068) (lf 123710025162959) (lf 123710025162959)) (node (lf 8523849825) (lf 8191291214212866113584) (lf 8523849825) (lf 8523849825))) (node (node (lf 774711505958748292) (lf 8264961094718503436332) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 1022407284896333838) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 792718206745051156) (lf 135805189808295) (lf 135805189808295)) (lf 3350935))) (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 12819243175) (lf 138553498501216) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192783) (lf 1022424878559035428) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 792721505682587680) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 1135007170716205110) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 8265105227498765598796) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1022439174492110918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 7969822190140798730272) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 123154362794074) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 9372026971011221946454) (lf 12416589985) (lf 12416589985)) (node (lf 6510338081) (lf 693635716005134350) (lf 6510338081) (lf 6510338081)) (node (lf 3260681) (lf 7969849227131725791292) (lf 3260681) (lf 3260681))) (node (node (lf 15503646887) (lf 1144008871808499756) (lf 15503646887) (lf 15503646887)) (node (lf 6107537483) (lf 1022418280415428628) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388457) (lf 990883187419037716) (lf 132506789388457) (lf 132506789388457)) (lf 3457357))) (node (node (node (lf 1106053) (lf 819749693805658119) (lf 1106053) (lf 1106053)) (node (lf 1071961176731336846) (lf 7896125297933001785398) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085556881) (lf 1022425978875985968) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 120957420388390) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 112156226453509) (lf 14027202705) (lf 14027202705)) (node (lf 1515689) (lf 1135020364117213262) (lf 1515689) (lf 1515689)) (node (lf 1008925627905540248) (lf 693635715870916620) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1108019664322756792) (lf 990899680899006496) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6375612439) (lf 1144037459715145824) (lf 6375612439) (lf 6375612439)) (node (lf 97926090784102505085681668) (lf 9372026976508780085344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 882790198889971726) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522847) (lf 1044956072983199812) (lf 3522847) (lf 3522847))) (node (node (lf 15637749927) (lf 112162668904506) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 1022424877619511318) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 990900779605344276) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 124808529657936) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 7010483406417541988374) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 12483338298) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 927843783457488954) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610133) (lf 1022425979681292348) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056439) (lf 120958896783420) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 1135020364721520718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107757) (lf 9372026966613175435342) (lf 8389107757) (lf 8389107757)) (node (lf 69825498701903) (lf 999883789067599884) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523800687) (lf 7010609516003201613862) (lf 8523800687) (lf 8523800687))) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 1130511268005314572) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705812644005) (lf 990906276760911886) (lf 134705812644005) (lf 134705812644005)) (lf 3178809))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 125358687682646) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 1022425977802244128) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 990895282181341206) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 16912539772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 9298185936127558189114) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 124809335259198) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 999917874867585112) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 139646903238740) (lf 5972893717) (lf 5972893717)) (node (lf 12819325111) (lf 1135033558256894036) (lf 12819325111) (lf 12819325111)) (node (lf 1144037465621446862) (lf 8191201122429109239820) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 211114689265776) (lf 8560289146082511536176) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 1026915284316102788) (lf 9371765739143089799212) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047159881) (lf 846754801915494414) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 936833394821169172) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 598023) (lf 3359103) (lf 598023) (lf 598023)) (node (lf 16040583345) (lf 139653278580836) (lf 16040583345) (lf 16040583345)) (node (lf 101553901350691461298487312) (lf 124809335046180) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2089199) (lf 891800697484918816) (lf 2089199) (lf 2089199))) (node (node (lf 3288604689) (lf 963872583899070522) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 9371909871923351961676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1022439175163199568) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7231970441589584003104) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403070090) (lf 126452897726554) (lf 10403070090) (lf 10403070090)) (node (lf 104465954111648) (lf 1135030259721961562) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510223393) (lf 693636815516778510) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 990910677894496316) (lf 3244301) (lf 3244301))) (node (node (lf 3288670247) (lf 8855464070661142249516) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1022421578950361108) (lf 13758980291) (lf 13758980291)) (node (lf 16175145129) (lf 7010591491709087449108) (lf 16175145129) (lf 16175145129)) (lf 3440975))) (node (node (node (lf 1646727) (lf 94563637493765) (lf 1646727) (lf 1646727)) (node (lf 1369155862660481064) (lf 1135007169977679926) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 8855446076609906966728) (lf 138003474677808) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919390896) (lf 882802294323183664) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 1008918475777507404) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751533025091634) (lf 8486466157483194499150) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1558312547387064394) (lf 7231790286609372577804) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1024123) (lf 8191291205416773091360) (lf 1024123) (lf 1024123))) (node (node (lf 4228046863) (lf 1135032459483644004) (lf 4228046863) (lf 4228046863)) (node (lf 125907840344261) (lf 9372081028500401651824) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976446263456) (lf 999883789201817614) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309861) (lf 990910679236673616) (lf 3309861) (lf 3309861))) (node (node (lf 12416589993) (lf 12482986042) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 124809334931478) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 8191327227616722354196) (lf 1941707) (lf 1941707)) (lf 3293529))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 90119) (lf 90119)) (node (lf 3959775267) (lf 138550948364346) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 124805576867876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 828747003898298390) (lf 1958059) (lf 1958059))) (node (node (lf 1253521) (lf 1008900883457245228) (lf 1253521) (lf 1253521)) (node (lf 1450157) (lf 1135007169977729078) (lf 1450157) (lf 1450157)) (node (lf 8855446076609772716176) (lf 1022424879901212728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 1044931880908816432) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 1135019265209892940) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1035941170838716494) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 7010438364923710062604) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089211) (lf 8560289137286418513952) (lf 2089211) (lf 2089211))) (node (node (lf 1288081174635479062) (lf 1144040758250029158) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 1026932878649892996) (lf 1022399588180606988) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811043) (lf 8191075022739054264334) (lf 811043) (lf 811043)) (node (lf 3375405) (lf 999920078051590232) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 139651802185806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300615) (lf 138003608715358) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389500973) (lf 6936723451720333836310) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 1089620) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 1080966172667183162) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1130522266342981692) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 999903581216423998) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 8926216276) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 1135024762163740756) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 8191075021639542636556) (lf 69825364451407) (lf 69825364451407)) (node (lf 140203773386943) (lf 8191183127821809025072) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013854883) (lf 131952938975276) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1022439170599796748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 6124994653782087483412) (lf 1892455) (lf 1892455)) (lf 3326265))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 15301640282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 138003474546720) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 8191237156723686408214) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892722831) (lf 918834384642424837) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 8855365009061525962828) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 124809335308356) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 990882088712699936) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1026938371710943318) (lf 10805780631) (lf 10805780631)) (node (lf 12819341473) (lf 1135024762163773526) (lf 12819341473) (lf 12819341473)) (node (lf 139652943757518) (lf 990899679556829196) (lf 139652943757518) (lf 139652943757518)) (node (lf 3416479) (lf 8191237175415384080440) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 9371864818334892130348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 124809334865934) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 7010483405318030360596) (lf 16175145191) (lf 16175145191)) (lf 3211591))) (node (node (node (lf 204817) (lf 3506559) (lf 204817) (lf 204817)) (node (lf 12819161231) (lf 139654083887216) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573321) (lf 1022425978204897318) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161873) (lf 1044923084815794208) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 11879456911) (lf 11879456911)) (node (lf 1405154423445192728) (lf 9371972922318135263308) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12691792317210304249880) (lf 124809469722718) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443580633) (lf 7231979448788838760480) (lf 16443580633) (lf 16443580633))) (node (node (lf 4093911061) (lf 139647037456474) (lf 4093911061) (lf 4093911061)) (node (lf 13624713411) (lf 1080990361923141722) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 990874390923231246) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 7969930293024530235454) (lf 3277079) (lf 3277079))) (node (node (lf 7046766629) (lf 12214501430) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 124804905746454) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 7969840197942238478356) (lf 892971) (lf 892971)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 1532075) (lf 117661435084876) (lf 1532075) (lf 1532075)) (node (lf 8117504253868195217548) (lf 103364428587068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 891797398681600022) (lf 2056363) (lf 2056363))) (node (node (lf 1646745) (lf 1080958476085460999) (lf 1646745) (lf 1646745)) (node (lf 1450129) (lf 8486529194683838267446) (lf 1450129) (lf 1450129)) (node (lf 6107619411) (lf 855787289937690684) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 120958628347960) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 1144026464598868044) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 8412724217184495861838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 792718206208180236) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664395965) (lf 7010609514903689986084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270353) (lf 1144046255808168048) (lf 270353) (lf 270353)) (node (lf 98531217785703672605851654) (lf 1022408384273760268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 8191147080333092323342) (lf 1859747) (lf 1859747)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3342697) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 15301640276) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 1022413883174158368) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 8191147084731138834454) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217674763) (lf 15301640197) (lf 42334217674763) (lf 42334217674763)) (node (lf 34638441930803) (lf 1080966172667232314) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775720983) (lf 999902478013808700) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 120959567872070) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 125353251864660) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 138546787336276) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 7010555458514021908492) (lf 6376054863) (lf 6376054863)) (node (lf 1148555359906676926) (lf 990899681972748336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10773348921001831055364) (lf 7600878308063751618604) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 124804905680910) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 990874391325884436) (lf 131407277777095) (lf 131407277777095)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 17046683738) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 999920073622405142) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1008906381149601846) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 1080976068271833164) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 1022431477910601798) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023655) (lf 990888685782564896) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 1080981567373705302) (lf 12416393365) (lf 12416393365)) (node (lf 12685090993) (lf 9371954913417183887446) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018337) (lf 990910674673270796) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 990910677626060856) (lf 3178761) (lf 3178761))) (node (node (lf 127005875314855) (lf 1008900880974118956) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 124804905730068) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 990882087907393556) (lf 15638257833) (lf 15638257833)) (lf 3342663))) (node (node (node (lf 598041) (lf 3342721) (lf 598041) (lf 598041)) (node (lf 1071961176731369638) (lf 9297996782744185028662) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085556937) (lf 846773493613166640) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 999889287565262884) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940557) (lf 112159112200268) (lf 14026940557) (lf 14026940557)) (node (lf 1515703) (lf 1008919572671791182) (lf 1515703) (lf 1515703)) (node (lf 14564384921) (lf 6936615359831718608908) (lf 14564384921) (lf 14564384921)) (node (lf 135256306680024) (lf 990896382364074016) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 156134677839884) (lf 1080987064931844192) (lf 156134677839884) (lf 156134677839884)) (node (lf 8338874188302428700867) (lf 9298185957018279116896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 792718206342397966) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522845) (lf 999920076306759742) (lf 3522845) (lf 3522845))) (node (node (lf 11342766245) (lf 131953610063926) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 1022418280549646358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811083) (lf 8191210134026410508308) (lf 811083) (lf 811083)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 138001461231678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 999883789738688534) (lf 7584194661) (lf 7584194661))) (node (node (lf 1006739467) (lf 1144008872412823596) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 918836584202731578) (lf 16174686381) (lf 16174686381)) (node (lf 117661905731730) (lf 1022424880169648188) (lf 117661905731730) (lf 117661905731730)) (node (lf 2007267) (lf 891816090647707708) (lf 2007267) (lf 2007267))) (node (node (lf 10201768068) (lf 1008919575289135182) (lf 10201768068) (lf 10201768068)) (node (lf 4094124077) (lf 8855464089352839921742) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 936833394284298252) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054572732) (lf 990888686185218086) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15100813457) (lf 102266124582956) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151171) (lf 1022420478901846028) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598382910851810972958756) (lf 990896381156114446) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326257))) (node (node (node (lf 303109) (lf 3506539) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 17046683732) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 1130506871300915232) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 8191183113528157863958) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 16107217008) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170178103) (lf 9298167921729048674362) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038939215151126) (lf 1022424880303865918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564565) (lf 999913476821074000) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 138546787287045) (lf 5972893719) (lf 5972893719)) (node (lf 1564855) (lf 1144037459110920276) (lf 1564855) (lf 1564855)) (node (lf 140202833862871) (lf 7010609501709550452748) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523751521) (lf 990910677089189936) (lf 8523751521) (lf 8523751521))) (node (node (lf 8412490009117514285188) (lf 8486322023603420708908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1022408384407977998) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 828747003764080660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 139271) (lf 3473789) (lf 139271) (lf 139271)) (node (lf 11879637135) (lf 139653010145376) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192781) (lf 1130511269615927332) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 846764701211131936) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 1144014369970962486) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 8486466156383682871372) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1022435876628267088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 990893083829141536) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 125351037190149) (lf 14564139161) (lf 14564139161)) (node (lf 104466222612656) (lf 9372081014206750490710) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510288977) (lf 5903624714399380570126) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 8191210156016643063868) (lf 3293449) (lf 3293449))) (node (node (lf 8486322021408760414342) (lf 9371909854331165917228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 846758100450377748) (lf 6107553867) (lf 6107553867)) (node (lf 15638241481) (lf 7010555462912068419604) (lf 15638241481) (lf 15638241481)) (lf 3490125))) (node (node (node (lf 1187975) (lf 918828887084204037) (lf 1187975) (lf 1187975)) (node (lf 1071961176328683662) (lf 8486421108292781178934) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178579089) (lf 1022431476434206768) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 999890387076890662) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 112159112249420) (lf 1543675923) (lf 1543675923)) (node (lf 1515673) (lf 963883575995449422) (lf 1515673) (lf 1515673)) (node (lf 12765696389844703002698) (lf 6051198665889813790732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 135255501242552) (lf 990900780410650656) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 4228128783) (lf 1035953267547095140) (lf 4228128783) (lf 4228128783)) (node (lf 97926681079912863791333380) (lf 9372026978707803340900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 891797398144729102) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178789) (lf 990906280519008326) (lf 3178789) (lf 3178789))) (node (node (lf 11879653541) (lf 113262180548666) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 990906277163565076) (lf 1958125) (lf 1958125)) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 13825114190) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784527) (lf 138002669191248) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 990879889018322966) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 12483354682) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8855364999165921312826) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 936852083230507068) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023651) (lf 999902481704796220) (lf 2023651) (lf 2023651))) (node (node (lf 118207768879251) (lf 1135020364855738446) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 9372081009808703979598) (lf 12685107373) (lf 12685107373)) (node (lf 8523620447) (lf 6936696424625011425292) (lf 8523620447) (lf 8523620447)) (node (lf 8523800639) (lf 8560136018197622521894) (lf 8523800639) (lf 8523800639))) (node (node (lf 11208532131) (lf 11543461932) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022425976460066828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 999920073085534222) (lf 128108474179749) (lf 128108474179749)) (lf 3211577))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 131955757547606) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 1022431475360464928) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007367613317292) (lf 8191201127926667378710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 17046683653) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 9298239979323086733370) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 1044959920871243838) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 122060555894878) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 139646433132551) (lf 3825475609) (lf 3825475609)) (node (lf 17114325179) (lf 1135039055815114836) (lf 17114325179) (lf 17114325179)) (node (lf 123160269340878) (lf 990896381021896716) (lf 123160269340878) (lf 123160269340878)) (node (lf 211114554949728) (lf 7010609525898806263864) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 1368103) (lf 837764094328520748) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1022424877082640398) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 972862191840198676) (lf 62129454243941) (lf 62129454243941)) (lf 3260741))) (node (node (node (lf 139269) (lf 3383707) (lf 139269) (lf 139269)) (node (lf 16040468623) (lf 131956831289446) (lf 16040468623) (lf 16040468623)) (node (lf 101553901350691461298454544) (lf 1022413883576811558) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958095) (lf 936836693758705696) (lf 1958095) (lf 1958095))) (node (node (lf 5436088337) (lf 1008908580172857402) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 8412724216084984234060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1044959922079203408) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 7674692299359418548256) (lf 16577650871) (lf 16577650871))) (node (node (lf 12483518610) (lf 131948912263173) (lf 12483518610) (lf 12483518610)) (node (lf 103366442483872) (lf 1144037459110920282) (lf 103366442483872) (lf 103366442483872)) (node (lf 12986944728738332016672) (lf 5903633721598635327502) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195157) (lf 999920076172542012) (lf 3195157) (lf 3195157))) (node (node (lf 3825541159) (lf 8855473077860397006892) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 7969822183543728963604) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457359))) (node (node (node (lf 1187973) (lf 94566926155820) (lf 1187973) (lf 1187973)) (node (lf 1369155862660481040) (lf 1144014369366638646) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8265082710607389065360) (lf 1022439173015715888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367650955440) (lf 936845489851727920) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 1026932874152804428) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091626) (lf 8855401038958056620110) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 139103322218701) (lf 990873291277369356) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040507) (lf 990910676015448096) (lf 1040507) (lf 1040507))) (node (node (lf 6375530511) (lf 1144039658604183652) (lf 6375530511) (lf 6375530511)) (node (lf 918844288368394372) (lf 138001326563388) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 6493974567954688507918) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 8191327260602071187536) (lf 3162407) (lf 3162407))) (node (node (lf 15637815465) (lf 123157785346106) (lf 15637815465) (lf 15637815465)) (node (lf 130306960662733) (lf 1022439171270885398) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 999920073488187412) (lf 1941675) (lf 1941675)) (lf 3342681))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 286727) (lf 286727)) (node (lf 1417387) (lf 139650460008506) (lf 1417387) (lf 1417387)) (node (lf 130305886822541) (lf 124805711085606) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859787) (lf 846761402407813142) (lf 1859787) (lf 1859787))) (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 11879686289) (lf 1144014369366687798) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 846777895350665272) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1135019265344110668) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1080977167783510094) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913244364) (lf 990874390789013516) (lf 16913244364) (lf 16913244364)) (node (lf 2056379) (lf 990888686051000356) (lf 2056379) (lf 2056379))) (node (node (lf 1288081174635397134) (lf 1135039056419192944) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1630279) (lf 124804905664524) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 8560009904213916385294) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 1044957174105440350) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 14362001492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945547) (lf 127558583795816) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315497005) (lf 990883187553255446) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 737285) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 1144016568389894202) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 120958896332860) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 936856484968005700) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 9060434004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341815) (lf 1144031961552699476) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 990882087370522636) (lf 6376087631) (lf 6376087631)) (node (lf 1148555360443678942) (lf 990895283926171696) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1044959917515800588) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 6789077440436839301140) (lf 57731273252903) (lf 57731273252903)) (lf 3359035))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 15435874394) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 1022439171941974048) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 8191246163922941165590) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706443) (lf 918834388602028086) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091751) (lf 963882476215369804) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 138003474841668) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 7010510433512864399392) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 1026938371845161046) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 1144031961552732246) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 990900779068473356) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 990900782021263416) (lf 3449251) (lf 3449251))) (node (node (lf 10847144912192639614982) (lf 8855364991469339918380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270277) (lf 138003474399246) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 7969714097152671875092) (lf 132506789404873) (lf 132506789404873)) (lf 3227975))) (node (node (node (lf 335889) (lf 3539327) (lf 335889) (lf 335889)) (node (lf 16040386703) (lf 139654889193596) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 1022431475763118118) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161841) (lf 828752501724872740) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940559) (lf 1144016568994218042) (lf 14026940559) (lf 14026940559)) (node (lf 1405154423445192728) (lf 8855473095452583051340) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272279) (lf 138003609256030) (lf 15101272279) (lf 15101272279)) (node (lf 16443580601) (lf 7305766425083811184672) (lf 16443580601) (lf 16443580601))) (node (node (lf 4093911053) (lf 1026943869269082208) (lf 4093911053) (lf 4093911053)) (node (lf 14161584323) (lf 1135039055815114842) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 8191029986742780477454) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 8191291221909447508030) (lf 3326231) (lf 3326231))) (node (node (lf 3825606697) (lf 12214550582) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 1022405086409916438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 990895282047123476) (lf 909411) (lf 909411)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 1400971) (lf 13690945612) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 124807187480636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 936833394955386902) (lf 1663147) (lf 1663147))) (node (node (lf 1646761) (lf 1135001673023848492) (lf 1646761) (lf 1646761)) (node (lf 1974449) (lf 9298185933928534933558) (lf 1974449) (lf 1974449)) (node (lf 6107586627) (lf 1022421581634715708) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 999900282681540664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83572884127876) (lf 963883575726948357) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 9298167932724164952142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 828747003227209740) (lf 53332690034767) (lf 53332690034767)) (node (lf 139104127525053) (lf 990896382632509476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 794657) (lf 1144052852743716988) (lf 794657) (lf 794657)) (node (lf 98531217821732469624815622) (lf 1022413881831981068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 8191183109130111352846) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 15435874388) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1022418281220735008) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 6936804516513626652694) (lf 16175177901) (lf 16175177901))) (node (node (lf 5167521805) (lf 15301910628) (lf 5167521805) (lf 5167521805)) (node (lf 31339772796951) (lf 1144016568389943354) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1130525564877914172) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 999907979262935110) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 126452763508820) (lf 1677910037) (lf 1677910037)) (node (lf 12819325111) (lf 139646433181780) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 990888684440387596) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 990900781484392496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923201055662084) (lf 819749695819005996) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7047028807) (lf 137999045214222) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 8191029990041315360788) (lf 128108608413863) (lf 128108608413863)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 11879669927) (lf 125359358771296) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 1022413883442593828) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 8560289131788860375062) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 1080963973643681797) (lf 2214731791) (lf 2214731791)) (node (lf 105015642841239) (lf 1135019264605585484) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1022435875957178438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 8191147090228696973344) (lf 2023639) (lf 2023639))) (node (node (lf 14563877013) (lf 1135024762902249558) (lf 14563877013) (lf 14563877013)) (node (lf 12685090977) (lf 8486529212276024311894) (lf 12685090977) (lf 12685090977)) (node (lf 6510338129) (lf 999920072951316492) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 8191327247407931654200) (lf 3211529) (lf 3211529))) (node (node (lf 12282290339) (lf 1080958476085788716) (lf 12282290339) (lf 12282290339)) (node (lf 15638143177) (lf 1022405086275698708) (lf 15638143177) (lf 15638143177)) (node (lf 16175145189) (lf 6789149498030877360148) (lf 16175145189) (lf 16175145189)) (lf 3375437))) (node (node (node (lf 598057) (lf 139647037456389) (lf 598057) (lf 598057)) (node (lf 1071953479747289230) (lf 9371783759039157452854) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178579145) (lf 1022420481317765168) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 828753601236500518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879587985) (lf 112159246417996) (lf 11879587985) (lf 11879587985)) (node (lf 12416639145) (lf 1026933971449708622) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 990869992742436876) (lf 15101272265) (lf 15101272265)) (node (lf 135256306679992) (lf 8191210140623480274976) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2214780943) (lf 1135030260326170720) (lf 2214780943) (lf 2214780943)) (node (lf 1613893) (lf 9371972933313251541088) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 846761401870942222) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359007) (lf 990906280384790596) (lf 3359007) (lf 3359007))) (node (node (lf 11879653543) (lf 138550679928886) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531337228) (lf 846759199962005526) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811051) (lf 8560145015501272629268) (lf 811051) (lf 811051)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 131955086458956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 124807724351556) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 12214902838) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833297) (lf 7896125300132025040954) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369429) (lf 1130511271226540092) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 936852086921494588) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1080977167783411717) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 9371972923417646891086) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 972862191303327756) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548160517701820) (lf 6936804525309719674918) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123156108083344) (lf 112161729380396) (lf 123156108083344) (lf 123156108083344)) (node (lf 127007486173379) (lf 1022421578413490188) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076771388835266596) (lf 8191210130727875624974) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408183))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 14362034262) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439694991) (lf 1022421579755667488) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 7010609507207108591638) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 16912449541) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 9371954898024021098554) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 1022431477373730878) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 1044949473094860880) (lf 2072821) (lf 2072821))) (node (node (lf 2214797333) (lf 138547391594580) (lf 2214797333) (lf 2214797333)) (node (lf 17114325175) (lf 1035953265466703956) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862863) (lf 7231970430594467725324) (lf 140202833862863) (lf 140202833862863)) (node (lf 8389533793) (lf 999920075367235632) (lf 8389533793) (lf 8389533793))) (node (node (lf 1026913085091496068) (lf 8855256905078282829868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 1022413881966198798) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 846761402273595412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178821))) (node (node (node (lf 204807) (lf 3506557) (lf 204807) (lf 204807)) (node (lf 16040468647) (lf 131956697071716) (lf 16040468647) (lf 16040468647)) (node (lf 101553901350691461298487368) (lf 1022425978070679588) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1958119) (lf 855771900465889312) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 918836587491065914) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8855401037858544992332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 124809335406672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 8191183119025716002848) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161576596) (lf 125353251864666) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466222612640) (lf 1026943867054456922) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332287299617) (lf 990873291411587086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 990899682778054716) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 1144008871808548908) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 1022420479438716948) (lf 6107521091) (lf 6107521091)) (node (lf 15638241449) (lf 990888684977258516) (lf 15638241449) (lf 15638241449)) (lf 3539277))) (node (node (node (lf 1253511) (lf 918828890909671468) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 9298077847537477845046) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 1022435874480783408) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 846773497304154160) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 112159246467148) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8265105228598277226574) (lf 1531963) (lf 1531963)) (node (lf 1558312547588464722) (lf 6936642381429482881036) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 134155989614776) (lf 7969930276531855818784) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 6375612431) (lf 1035953267681312868) (lf 6375612431) (lf 6375612431)) (node (lf 97926681115941660810297348) (lf 9372081021903331885156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764448) (lf 936833394418515982) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195173) (lf 990910678565584966) (lf 3195173) (lf 3195173))) (node (node (lf 12416524453) (lf 12482936890) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 1022431474689376278) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 8191291198819703324692) (lf 1941731) (lf 1941731)) (lf 3227993)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 13825163342) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 15235514522) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 8191075027137100775446) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 13690830853) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 963872580610719802) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 1022431477239513148) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023635) (lf 936853186433122366) (lf 2023635) (lf 2023635))) (node (node (lf 118209782161559) (lf 1144027564110495822) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 117653784674388) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 7010483400919983849484) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523604031) (lf 8191210143922015158310) (lf 8523604031) (lf 8523604031))) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022431474018287628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 8560289127390813863950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227961))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 138552827412566) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491791) (lf 1130517866417356832) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 7674701301061115166742) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 17046741118) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307581975) (lf 9372026955618059157562) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 1022425980218163268) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 127558114033768) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 139647037456468) (lf 5972959257) (lf 5972959257)) (node (lf 17114325175) (lf 1144046255204073556) (lf 17114325175) (lf 17114325175)) (node (lf 139653010940118) (lf 8191210129628363997196) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162371) (lf 990896383974686776) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 9371783753541599313964) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 1022425976594284558) (lf 14027399367) (lf 14027399367)) (node (lf 13282128667113555558440) (lf 120956615032852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509))) (node (node (node (lf 204805) (lf 3408255) (lf 204805) (lf 204805)) (node (lf 12819194023) (lf 138553901154406) (lf 12819194023) (lf 12819194023)) (node (lf 101553901350691461164236816) (lf 846767996055027750) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 972865490777735200) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1026922978548154426) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 9298167931624653324364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 124809335472216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798361) (lf 990895282852429856) (lf 16577798361) (lf 16577798361))) (node (node (lf 12483518602) (lf 131950455947354) (lf 12483518602) (lf 12483518602)) (node (lf 1597507) (lf 1035953265466703962) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 6493929531958414721038) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326229) (lf 1044956072446328892) (lf 3326229) (lf 3326229))) (node (node (lf 7046766631) (lf 9372026947921477763116) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 124809334915092) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 990893083023835156) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 1253509) (lf 963864887317676076) (lf 1253509) (lf 1253509)) (node (lf 1369155862660448272) (lf 8265105215404137693238) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8855378520966094717072) (lf 1044959919931719728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085497268139327664) (lf 972874286870757424) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 1035940073407561804) (lf 10403111059) (lf 10403111059)) (node (lf 11585104750433446281258) (lf 9298122896727891165262) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 138553499295948) (lf 8191020978444014092300) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 8191327234213792120864) (lf 1007707) (lf 1007707))) (node (node (lf 6375858199) (lf 1144039658738401380) (lf 6375858199) (lf 6375858199)) (node (lf 8412634141899923931268) (lf 124807858315334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 6936696425724523053070) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 999920077514719312) (lf 3211559) (lf 3211559))) (node (node (lf 15637881001) (lf 125356808634426) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 1130525562327777302) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 1044956069761974292) (lf 1958115) (lf 1958115)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p26804 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1804383867b0cee17143758a59125a2d844ff492d8c1a180465282ed128a0064496804b04dd24b66528fbb1fd600fc5ec8c97093224b24a2c70501e211e41ac8c35156215645b748e181e2024246fc8df161a2d5c349869b0dde176c2ec86f111c225144bc897b20c92516382829b20e225f4399907509ce32ac2af8caf0a42251c4a2809091c32c345ab86930d361bbc2ed85d90c0219ec4708add03120d72470c97912f6312404848df961a2d5c349869b0dde176c2ec8b610c021c1c47088df20da024433d8c4981e20d725b0c31914b12d5e5b085cf16ad2d8634d86930dda05543774b5794b20bd434d86930de213c43828a5b0e66293a586c7050d361a4c8348b611f921bc4586907709e213b40a9907920f61ccc5ab8b490a423124622853b08c613fa83bcb0d1f9241a45b0860120ee2b76349869b0dde17642ed86f115ba03c423c847509fe3112558c73315612b76382897d12ae1ccc83a84e70ae21594624846715b941f61b7849e961b3f248348b61161a41ee3828a5aa0f3180483bc28f0cf52c360c486930d361bbc2ec85db0de20c4c3008733051e19ec1ad832520ee2ac4273856508ce15ac23c895715ba339a4abc95912ae024256ec5210a4a2be2558c3250e0e2ac44b3896916ae02442358475161a2b7429283d50c463f1283bc6f90e0e13c42768ab116ae057c5a4507592ce25a4048507192b2255c832506d91c2237c8324fc9a0da17642e282f50c020d041a682ed0cf641d47e49070a0eb183430080e704e141ce3bb874ea0e31804306826c8f2f3e6c3cb44e589ca1d4e03887530ff141be83787508fef1fdc837c8470fbd41b6300906b869a19da3bcc8470ef125f64be897f012141a634d86010d26173c33b834d0ddd3056073809096ef05540484b6d851e0d6a5b0c8070e0e2aec3828b7716c20cac60a4b6196c2201c833870516ee18042948c2520d22db42b083430cf541a60c783451805201e383815c82bf1b04290848d09ee201c40787af10ca0bf42f5872082bb05740af50678e0e3084833815d8046057257fc52515fd419e383815ea0cb0a6c14c8090a0c70a24830c65104e1407e382865b203d417e37f829f060213dc82ec7b10f6a202282dc7050da6194c3944205840608140d45035a06a1ca23f7c8490fdd416607980909f7f1c047df50578f6a1ec2410c83b1041402e380832920154156380829f064e0be2829c39b0b6941463a2884ea0971c1c825504f81ca0322826c3890b51412e18486990e2541263158712a08f02c41b883eca08b132c17050438e0e0a841978310a083118c222483187920242344c80110621a2281fc75300e140f6423879ea0771fec3d1c80b0f4540e624684b4a06f18b433a50358d420c22819c6510cf540c641985f2a05f1934393502d8ca209b280cc707041a4062815c20d0c2140a61ed8610a047408c3f747ff90ba1ffa813c089011a065a812c0ff0255135e38383330e59134626b869f09a1408e424886087c30f841ef802ea0431b543934f559a7e05a47aa501f867a1ca2417c7ff105e1a2627a86890be5407638585f3109e2174417501b851e19da80cc33106193e3e4038f8f1f6d405e14a86768e931d2440343dd90a220021edc3dd07b600ba240c48110014056015815aa02716f42d550118b16163401747d390761f4a38bc4fd0e2d3f7631d8fdca01f161c35d86310b413ffe106827090b73ffc42d481f9092207a806c5f3100a20ec419500b853e0be2804c1490245401e24484b2a00b13d4801c3eb0ffe21743e74f3b8cd6199479d50018ffe3ffe42e884e9ffb195c0ea4ffb8cae3f2a7fcc9a513521cc44d34ff785d201c43d0875390721d4a151c2a30d5a040c16d4ff586c60e7a7f9c03d03da06740db40b7807208dc05b4ff181fa03ec356409d813a083c3084115807604527c5c6db1f153fbe35086ab099d3fb62aa866b08b93fae01d814d012116c62c485b10c213fa60ce81b29fcf06740da4fe580a20da41ec839c9fc73b9c1d78ef09fc307bc0f682449fbf18cc31685dc9fbb1c1c10486109fb7013c0f88090821f03e40a6810e9fb30efc21584829faf01441e180909fab08ec7e74fd381f2043a7e8cfcf017218ec1224fcf807202da7e6c78d0eef21343bb4019809e00627e5c1ed009e06740ea4fc9809e07c400cc1d5003202423e1c84b0f853f1e38286cb1f811ea62368090830f0c040c387a910a21dc27e2c6fb1f8613e417d87ff0d061d2e3a5884f0e153f0e37d87a70f5e1d2c3a4884f100e13dc27c86810bc61c2a7e0c65b06721ca27dfc2ff0d1a13ea7dec7030c621aec3894fbb85e60bd40484fb985da0cd41ab4fb78dfa1b0c19687209f6b0f340484fb3908221243d54fb181ee044a7d7c6fd06563e847ce87208e8f0dc435a80b10afe165c40987470f0f1e1c3e882250be20fb27d6c08509e520d63ea85f30e9220d23a2c85d0f4d12063a2885e88f711ec04484809f571c1c104831d0619089631382249f5318dc2804fa78ffe122c1b8874b0fce127a7d2c5870b3d3e8e36e86ac8e2f18dc38b4fa18dfa0cac18a820305f93e7e1e386ec830b04640c24f9d90be3e6e42887a8844b02c41124f998dfe3e5e24584f49f2b0d8c1de86b907013e4e37f82fc9f23217442d4f8f8e9221927c6c0b102d53e2e2c4865703a616e27c4c6d70e5d) (q (ReplayFast.packedGroup 6 0x13480449378e0a24da417c705105d413e025904e8fb316243ec4b9b88c62e6a235c62d08d5007e381801ea0c7081c83150498e064122817c705205d135e32d84d6a0431c148104ffd809e3ff205bc0eb016d3fd60288ff4a04b013481247178e061c5a7f3c1ed1fcd043e01d810e9fa700ec7e9507781323f527e0c7051f81075602781d4874301441d043a580a20e921cfc051073d0e76028839c874701441d1472b8e0a1caa394c7050e511cb6382872c8e4f1c14393472f8e0a1cba7c4c7051f1106d601e81b486231c1c18847158e061c5205ec039017902e601c80b886db162c1b641138076044a2dcc5890b713ec601d8fb0824b01340924127809a049a095c04d025504a602681288193012c06440bb807202ea05fc039017d044601d81108247013409145a18b0e16822dbc5890b6d16d62c485b4836700f40d941bb807a06ea0dbc03d036d06e601e81b886ff00fc1bf437d807e0df21c1c03f07050e0601f8380870b00fc1c243098e0e0c22185c70706150c36383830c861f1c1c18745a38b0e168a389c7030e251c463818710a0a7012c8294f978df63e5a28dc6290a353e5601f8f94a0eb0c5c7e18f928e7f1cfc009507381be41c61d58b288147028c308436b8742162c1b586aca0df182410982110d5a41b62488493005d41a6213856108f916ae32285aaa0a7039c214901ca07b081c07380ed04de3f2c123436986d20e7a80fc6950d3a1bb280ec0a30191246e2c481d312353f2635c85cf0dd93ece28e852916b53e5e37f86fd16d53e1e367864f0b12171482946f78dee0bc602884d085df0bc41774f139f0e3c4c2c88f708b3f1ae47cf859e9bdf1b3c26986970de11bde36784d109a60dac1cf46f58dea1a4437b4deb907e15f26a0cd3d1bd6058c776483f89de20fa670c1631a31331e0a481470de1315627684d4978f13c42bd4b9b8c9e0f6422342ef85de02424c7cdfd02c6353a471c6d10bb60bbc37748df809a013c17047a7803600740ad446b8c9e118c33d40738c9e11ac33d401981060204039801500fa01fc45c86510df20a3c33d85c50032237c45c8bc711c601f4040807f0df217140418073002a0a3c328867b0032226c101889720aa1e9c42e884f1735238e041808100e6005403e807f051e194433d86f90b8a0064471898e978f238c438498f85da0cd44c74019851e1944106833104e209b400c82ed06b6065c23380c8973700fc28d8963115d263e191835491bf00e401e8313131e237c44d498f852a09324c0c1391fed25be34b84bb0de1258e358861d0e171bec385493b8b12246a49bc6cb105d24be365901e8f1320ec3c4492d87aa3e62492c64f08ce112248dc5c50d9a1f62485c64f08ce19ea482c5c50c9619da47fc48d0a4213da3eec83b0fb923e66f78d4102c63bc247ace5511db058c68844b989721ab2474c571032d238e01c803d0512081c12348d98c0a19ea46bcfb30d1d22ae299857a90fb193c233867490670bb419782d8905f193439447d98c9616da3a5c6cf09ce1bb237cc65120351a2617686d10ddd146e2c386b90b9e167a00fc51b007200f449685c50b76007c38286f90c1a18043839079089a19cc123874b08e2118c417857f12c6263c4718981111e25bc48d82030d7e1914310851107aa1a2442887d9103a108c2d580c1037a09ba3a5c5c50afe1c1437c87070e96187c43e8963131e238c4c0888f07a6080c32285f3106620ec40288ab08ce246c49b85251f2d22ae1e9896f0a223e5c49b487d8c3e16ec2bf87050df21c1c3588b9b10f920be38288aa902b20ec40a474b921623fc46b890510ee23d432282030c3a1ac418b873311f2119c474852507aa1d2c41748ab917e1ccc455487d91b221f4476893b125e249418b82030c8a0f4c80e4b9b8d62187401c803d007e15fc37c83710b262e6c62a88131092214c385821f10e11d46423875100e12ca622e906f00e12bb6038907303512ac6409884910a525ee0a380908a37146c83c453b95ba14ec378476190961d8241fc4f1012114ee0a88ab0857b191c363904d103a0af4428883f0d1d146e496897b0ce6146c576853b0d361a4c7dd86f08ebb21343ae4aed92f6007c496851b0b1e03c423c846b08ea0e1427f8ce1198e31142ac8aed06e22842576c70516522bb459a85250a82339a28dc51b01e211e4073846b08ea13fc7e48ce7178e05dc6224fc98e0a150228dc6eb0ce6176c30686010a362d8461a4c8b930a1ccc4b5451b8cbe146c27f853b012204b40a98c7b1916311406d81e704fe1e3c3cfc8470f3e0baa29dc60d0c022d8228dc60d0c02118c5b0809109da146c382853b0a06339a28dc7050a3632be657850d0a1e14445804caf995e2c4428f8b4c995f14842928af68a371c1428d8b5d19572c0c2958b408a371c1428b8515968e145458545178a2e146c57a4ca584fe325e1748c49a07a1e3a61ac4f117b311e40484b618096013c1374b579fe609b2586ca67149614945114841909221043474aff961a2bfc5a24b0d8a4214ac5844759909a1d6256ec153156303bc048492d8c02406a46fc31710e1007e4bd86a30d3618043498b5711be173c33b86750b3e1bbc2d081fb01e600fc048801f03f60a540d948df92f6180446f892d03f6176c33b497b8d36180434985d90cea25161e586ec925b0a3c46f8b57161a) (ReplayFast.packedGroup 6 0x140c2af856314c60a8419791430da20bb4378835722621ae41899134a2134424385861d157221445ba5135a26a1c2a8a1c31d21e545060e98832a20b0bb41ab484386660c7c88288430e253f0636b8fc0a27f0bb435b86f0a27b081c124513b840e09c289cc2070c2144d630e862513b544a624584f6a24b0dc42cb50ed89ee13e424583d515e12cfe18286ac8bbf298c52485df13da43b41968719167e4494894815d0a06141c89a846107b2151c1f18eb50cba111c12c82651d0639d406f81db08b609fc89bc7930fc544ce3998a508bbf177c3a490e789ee122c51845df93da2cfc876850310ca44747db864514ba288487385dea21f0c6488750e988c20f6432a90e8a1db44cc53250e7a1ce43b22f6c5ed09e944d60ae8ea4a2672cfc845512f812e00ba59fca6314923f1c59f854513da44bc53251318d6628c2897c5df22123f0c7eec8511405177e2838b2307b213dc3a4885710ca3edc2ef863f0c8a297451885890d663f74880870a967f2cfc524512d86620a141ac512b8d721bc2894d12516362a74893c3191f862142892c3d509f220243a4905710ca447488a8abea24308241ab835906120bd4148869921a12cfe28185331f8e27b4890848b167e1d24578912387aa13e259fc865223e2cfa890c9ed09ee1d244328a65223f288488ec6491f6d446e14f8a02a233188c8504f8f8286048a425c84b09ee17ac7c751178d86200c3a4884110ca179c7db5115864e0a7c18c82faa0ab080c18b9054a227417427c51118c1e0922591c48d09162c8a81cc1190d9240e2887cfc305f544360a48128a217298c884c3191405441e043808b032d210e2fa85fd1085441634886990e52181418451038cb60834421510194c60c6c4d24c4998920a0287fc085090943f6181815ca1f7051409150f9892e210287bc20305f943d632e8610a1e7082418450f181363f3a877c1510121436636690d8a1db1b34273839b0de20bd481850eb8ed605aa874c39b0881439e32a86970d220e6c2da86e5099d439635690e386ce0df2811c6d30ca61c9a3efc331215912d681184b48f6b1ed43ef507da0fa103a870c5bb0dd943662e090d8a1bf1d2427b50dd8e16436e42787ff09ed436632b85b4a1af06840d950d586c60e72869c4fd2135434627785cb0dd9433e1988308a19b417442850cb8c621aec38850c987820f0c376459f8baa167a1bdc63306f63e92863c6cf0a7d43163a48756a0e30dc483850c38d6e41d4860c3cf0de142fe07f90bd828e048a85dc4690af542e6015839ea16f06547dd481d83fe1772400c3d5091a200440e50b587ba3e62859c27104e6082c0ea50b18f261d3a857c14d022142b610683088f630cac3d88850a1573f1c2a050a99fe20442853c74f0f2609fa7f4c61f1fd141c68388c54a14b03e408950a390be0f7462a50a1a0021c2a84fc6250e154276367808b09da1bd47f686f0a13718dc3885099813e032284bc46107b2110284ac70b200220a2849c6cb0e4d4246390885f07ba20a2847c28d05160242846c65b2041422e19c90898cb61cb27c6c18f1f19421e2c9849f0fd6205a842c6d51f81420e31b8712a1031964810507f891a41ee1e984f4a0f3079c7fb50758d6e1bba839c1fd0bb90a4e1ea84f485230a4c1488090a0e3127c834c7e91005417e1cf802b0245413607f8122a07b0f4c27c50358e9e1e4c140503189a2133c2498122a00b07f47f6c6b90bb93fa61b885928fdf03bc0cb47db8d96196439344b38fb61fbc25944438c06110a7e8c36307413efe09e8ff698ab0f4c7cc42bd8b020af261ac04920e525be024907091ff1bfc80241878e02061a476c20320e921b6143903c90bb11dc61a484d87a63efa425c32720bd057e380815e909300f47f4484780723f422cfc5870b3d2116362904c90871c1481a483d876e3fb23a3c6270e8d20ee1f890688b5716042d548398d3e25ba41bc16511d920ce150883290531bf447f481b8d9e3152102c03504090bf638082fc8b2715fc2c945a98b0216a20d5c035035506b601a81ac835300d40d44375806e0dd21b9c03706e50dde01b8376816700c4059411b808a046a086c0330219070e02381c2838b011c0e241c1808e07020e3c047038d06be01a81ae871b01241c6438f80920e3a1c5c04907150e4602483908eab21743aa480f90ba206a3b7c85d0edd1ef641c87bc8fc320e4414479190721e423e4c8390fc11f1e41c87c88f77211c3dd47b5908e1f1a3c5c7b50f151dce3da87728edb1ed43b647f1901e1fc23f5c80f0fd51f5640787d48ed7203c3b54813907640c23f4c8490fd11f0642488128f671ecc3e0482d8f6620b23fec7b30ff91f963d987e490571ecc43647cd8f661f32405c80b10551e4e40587928f03202c3c0477b90161dea3a0c84d0e811ee642687b88e7f212c39f477d90961df2347c8450d1d1d5e421868e8eab20f434745f3906e17ca038c75700e11d3e3aa80708e9b1d3c03847438e9a01c2009c74300251d063a080128f631ec43da88670e41404e320858120252146294832b05f61a3437e82fd0be21a1c2f5872110be2006428880109e90be638082f886031c0418042fb8e020bea17fc70105fd1c8637e872089f31bfc27c44f58dfe13d227bc6ff09ed13ee37f84fa8b2b15fc2ca45978afe165a1b4c05106d14076025901ca013))) (q (q (ReplayFast.packedGroup 6 0xf247cf41bb83f206ea8cac3c90709464e2e086f2834f069c2d14185865a06128c8c5bd0b25463e0a784f2859f462c0a48125201212ec1679186a31b176c00c8090a3170404081918691d303c447451878dca1b7c356411d8052008c08e9160a30b040c08086aca303025c0708fcf017245c43b0c3d90cba1d827f8c029028a073c091441582923fc2086c0f5021910362fa8603081d102620a85fb08190fde20483f70c2145e61528211061d45de0a58110a2eb169c0e151738efa07028b3c03101b21d0a89cc66f0cda18427f2c3c90c5a45d27efc56b0cf511263e687668887110c2244e47809201147234ef18ca61cba775c0f309093b9e07684829dcb0f0c1d147618c7644e2216c6db0cae074c2db44258bf6183c12242df87e6100430842d785be1a8416b4397827603d4257811a80130e9c1cb8ecb084a03cc77483ab07623b9c772836306fa0e5c765842501e63ba40728d8107563b9c3b08eeb00123bc42af842c9de30e9c3b08eeb072e3b2c21280f31dd20ec477283b91de20eac7738363001245cc07584111fca12f42bc4009872e3b2c21280f31dd20eac77387611dd600241d38fdf097a13ca7efc3971d9610940798ee901ca36041d58ee70ec23bac216ceef085a45e48c5442d9dde0e5c765842501e63ba41d88ee501ca36041dc8ef107563b9c3b08eeb07b2111c2d691791fa110961cb8ecb0ec23bac00483a723023b941da83a907623bc47738ee903fa19cc7eb8039230a459c2418fd9085a10bc2129177082617f47ef85af04e9459e8c091671dc946168c08ee5076a3bc41cb8ecb07623ba433987611dd60e9c8c68484a3030e5c7658009007e460477483ab07723b9c77881fd1fad460677687611dd600241d3856b07f20e14279848508fa173c8c0518387f603b401380b8a2eb16641bf4fe38efa070a1cbc3a722ea3bc47f183b9076a3ba47728363072d45d613b876122ea3baa8bfc1050d5945ee2cd81b6a2cf1d8477583b1231a3ba27f8c4c302493f3635c85a0859b0b3416286ac9d8f16741c04ec387f20df23b0c3b31dca0eb47738363076e3ba41d38397a30a0df20d7c099017100260048eeb07663b941d68ee706c60e9c0d7837c86bf3fc408941af80123bac1d98ee5076e461a004c06f074e05240aa8e1b1da213b47e680091dd20eac1d883b91dce3b947788fd1072e16bc2d28ec7056e0e042c7859d1d8606640d681c50efa1dd2004d18d0012052470d8fcd231e055404283a722fe45ec776400b856e06640e24009829e052470d8fcd231e105c6e280f502aa3b44042808b074e460c77383a91dca46441be838522ce00b42c78ec306be06bc00484b11dde15942e7848480131f0c004800b0b4a0e420d7cd1f00de0e9c3ba81af1dda086c2b58ecb0ce61212005c06d00c6016c3b0873f023606641559192801301b40378009001606b43ba87c30ec20e4408d85a505560adc8c9c1d51d8d46468c18ee707524614772518f9fc6460e21591829f9b13b41d3918b1dd23f3477283b507523bc477383a3010a1714241918d8ad63bb27e6c4ed23163ba404283a721aa3f8c8c6847f0cbe19cc8b38ecb1f9a3b0a8c6c4ed230e462e1d383ab07623b9c86a8ee4a3130d8c1be51879dd246161fc8eeca30710bc777817d1b0146061d38ef11fc60ed41ca837d1dc945fe242917d8ce60d6a7e6c3a7070a0df42c780271f9a085410d80bb1a3d3f36034806f035e3f34140517b87fe101477483b11dc945de777856b07f23b941d48ee7085e36048bd814922ed45ee6c08eef074e13cc8bcc4c322ef05f470d51758dd60d6a8b9c599070145c604b80e1019145be354869d05b945b604d80ed017145ae0fa81b6a2d31b4416c4831807e20c2007d03f00e21d943e6811b001e0e2a8b3c59d0709116e24a86ac88af115c034845aa2cb0b240945163891a12245975161a0da134a7e8c3bd1fa1457e0cc81a8846708cc0da4fa38e0e0a847d1515d829e04528adc209061945660a984f30112065a837c31f20de082434c830ea2af0a9c187515581d202fa8a9c1450251410e1069042a2a302640ad514f813e056a8a6c0e1017d084e1098a48a2831b348a0514b86220a9c09551498636427e359909ea24b187c8925147841a0c4289ac3d307d944c63ff8768a207041c24a802702b50cf619e9102a23f074c17050e181fe0492867c60506212dee15086ac953315541f345df89b64382185c1a706de168a109cfc70bbe084c185856309fa2dec404905714ca2a641898fdc9533202482b88030fd220143e9815d1f7a2a6486790e78d6e41ba54ccaa515322ae424583d30d6a187c1b884a107da02a40b488f4a19f3e844d2506f8c72179e19087128617439c109880920ae3ea41898fdd14c9084e89a8b7b063e3ef4401874910ca29941098b2321da0c7c2fe830b13da3edc2f390cf0d861bfc14e8841226228c2185c2a1065e0c22109c31f14ca1d24432853304261a643ef4213863e1c0c109911f13d9084e150832f0dba237c1858309042641bc00b815a8737195436c839b0b694516150832f215944d618f8fa99f5243b2898c6b514ad43b635b87128bbf177c87651098be20c02876c50316f743b42998b2309ed177e7e391310a06157c2ef880920ae1d2442b86d105da1bc435786b922122af45bd910b10a144c62ef874910ae) (ReplayFast.packedGroup 6 0x4bce29284f8a5e3417417f52ef8b9e1be2822cf8b03a641125bbc1fb16ed4bb61db80df0e854bae07680bea5d319748b851d18cba4262007c4ab0a92003c8e884de801f12ac20c838a80030124257800f000600043b2811aa5cf011409a8750835706640d540a3841e099c05152e581ce10cc84c52e389ce1342970c59d036d4b7e07592a8a5bb1814307844aa5b703c40cb52d981da0ffc0d752d782a6065a474c15311d14b561318610a5a717d430282449ac305dc6b0529b81da4a6a761c1fd1d85029e05380a50c21082e105802ea5a303c4242526381da498a967c14f21514b36073847ca597193c1ec92c98c5a1842470c62307a60f9a3cbc14511c10b0e14f82c30f2e0be28e4d1c906e54b1e31683d9044e2e6a962c3d107cd4b0e35b90d2a5831a5c34f86f0899f13443678839099d4afe2c585890d4e1a742678b01877e0e7a139c2731602149c5a342738a5a148c585426b84e6181413552bd8d6e1c5295dc33505b51dce0c2877310ce3eda95cc65d08894ade2e286f4a5474a8c20552b585420cbc8a152a585420cbc95251918c2a4642959c08d07014ac60719098a55f0a3c83052ad8d320b6a955c0e9255302647e752a78c5a07f4339883108154a9617682daa54718ec7e78408a4c30ec41b0841924c14a860a382c902454a7e81f87f909c54a76047808b09e54a6e1fd80baa5330b9c8b9879aa2ff041c8bf4d2b819a34aa94bc22d0c214a5620c926aa52706640e0529185be02e2947c037076240fa946c3c101214a2e1c69289882e45c2943c56f032d4a163e68070a507097c30852819cee041493fc7df02b949f62b1815d066614fa90ec0ed243949ee21980e70191093621780c88487090c2fe824c8893046c224838ea39701bc03591caa393472426f4ffd83aa3ff42da52798b5e075293bc3c9070149d61e183a0a4e703a420280b8a4e303a405c526f8f860e3c2528128a4db0d8c1de837ca4d70eac1c5526983fe0242933c5cf0c5219da932c09701c202e2931c3fb01714986258838aa4bf03dc092525d83f23f5a92dc099108d496600a801b01210d961b2837ea4af0f2c21584bd073949561e58149098213ca763c3c91d8d21260f68848a4a7021c04780bb24a3009c1be524f86c2169c1c6524d812a0f9405942978c5e0a5a925c14921c142060708fce90fb00e407480908a730ea41b0838b06e61ee43e2443d8a72420221ac36707050976314887c84a310d421e8610844f094412e8610844308842f28226a4930f0c2d78368a48f158c0cb459b8b363fca922c14909820492921c781038949060448087070200b40db523f898e040c092523d81fe402291dc43b07393eb60448faca47307640cc81aca46f07fc0fb85a08f8f10ec84c40038f8e40fc001838a9f6b0ef421d90d49d8703cc7da4cf3878a3b0a41bc83719e5179e31c86950bcd48d6122824b01d602e2912c6090b0e163491680b9010e03ac9125233813e4042916c609245948c6026804f22dd48be0678bc0a45b092c8b58248a433486466583b119b948ae6418167172148a601e80390495489e30485870b1a48960db8244a2d7161c2c6916aa447037c0688bc0a4430f1c1c0521f856e279290ec3ff0171486e01b803518a548661dc83b519812bb60cc8aeca42f303c0b28bcca42b035406e8b9ea3e700cc01b8bdc972b47cc5ca816317ad47ce0b291f2a3f3006c03a80b895d71a7435384cf0bfe181c2208bcf187a30ec62091f915d6311a909d207048947ce0b38b8299ab0f048f94b15962a3104623854918792c5658a8cd50a9a336a58ac5570aa2338a562cb15158a0dc457852118cbe2072575c41909562baa907c49917c148362b7871097b72f6c24c8cb4a417052c08a52098ed61eba4b7c41912dd481e2c3858d23c1481601180b8a407164461c5201809201145fa51ff804604428fac69d0d4e16242c584d509a610ac1cf51f1a3e247d28fec2ff0be213ea8fdc5870b1a07e40db50878c3e0dc484351f9987212646204297852e19ea8fbc5870b160e028facc3d0aaa31028f9c5890b1612f41d051f18ab2156c66a51ef878a0dfa8eec03b23b947b60a68114a3d7217c7cd82faa3d3161c2c4807b00f217728f3cba302c62f7a8f2c1d504d942c6858827898ff33743358c7ea3c703b423e49458d3a1a541e68944a1931a7434a90c8a3c307dc0db4cab8e3232bc65551df99a6338c2578bfc986b106c61a51dd81f2026480851db8b0e16248ecc08d011617728ebc80920ae0bea81dc0f309051d4e3a984de89c30ba481d84e0a3ab1ed422c51d38bea17f413851d18f8e1fe28e7c6351f4947361b18380a397137c1bb91c98f7a1fe28e3c1f103a916ce2d785b30dd947160758fcea3870a941088308a383168c0fc8fa4a37f053c7e951a58d9646928dec0f101e60d628ddc0eb01e6103a8dccd851c3e05ec77751b7891a13d28dac67d23670d4c37a51b19f7602442ed86f4a35f192c2e28674a2331b4416d507fa23241fa8d6c29d108146ae8d586f509de13c433fd0650cfb19fc2fa867ca35711e42b284771f761bd2422c581108946a635b9048a34f051409251a586661ca28d1c6d50e5546860a3812896f71b445bd519f8c6a09225bdc70716f5467636c85b4a3371934810513f8da244fa3edc5370fb5466640a8804a32f1f5440b4f9f870a)) (q (ReplayFast.packedGroup 6 0x4c5a97fc1eb25fd047603b811ca73b1b049ce51258d6a44929b1c62d26c53fa635a8fe8a76f06848f05121863a44829dac62d0ced263e4c78f00a7631c2c9d8884ea21315fc46b9108a7670c544d44f998cd6088a0e1c1d7038521061e5847c8bc3122c2f6870b0bc2178c42088031f314ec63a29108a75f11c433d52a78c5a19d4953867aa0a31894828427784ee088a9afc50d2251466e318935e906b0f4441a5109853e0c9c17d4b718a6a466a5b3cb710a222d9a1bfc36306fd428e7cd83dd2145405e3178651202d38663248e18a147442427a430b8c06104a112c30b04491496851872085274e7c2928292a75b14cc2b953a98c5e4ea29d5c31513494ea614a824325a609148b6930ea74f197489d4b458a5e2d129d2d05710ce1ebc3a4848d0a421c842f484f4846b11c411a53a38c1e09ba81bc64f206d4e8631586f8a73f19242928720a73b19242958720a737081c13750eba1d61eba9ccc6d90cae16da11ac62d206508a611482350c214e5e238867ca72b0a3c1ae50e98a6643a28cfc209233d4e4e0588d36a33b195c8ce5391853e0c029c5c01d27154e3e080812aa0ab18bc33b5051862e4154828870aa71b45249b6884ea71701dc08851178a52445c27b4395872a0db29c4c151032d4e1e18a92f8a70b00a40ac47d98a4a1f622f6c853109e21043ff85eca70718a437c503788c640da9c0c26b03e642ca9bfcfcb04d938661e88e188fb31924390885f07ba1f629bec52909ed4dee14a846aa6f3052c0cb484d88c62132345c3150406186c3455271813249c29bbd1ed24160d5a8f5c649065614c48f58720a6eb0a3c235530d81620dc431088150fa61e247f483ef044616ec226930ca0670a3c81952099f4248240b653738c8a3eba9b8c28f04d54dbe3028248a6db1ffc894482f81c6032236bc6d7066e20ba5a0c52f16811f66292892c89031b6c3ec429389020a4a581d36d0a6214a4581536d96ba149c588536b8ca240aa982c65126094b1e1e184d08d4b4b1c235420b89a6134435286a709261244028820aa6d31a5438953678a1644a2105c20b0c214d966ca8e4102de3bb29b1c46307b2103a99ec0a726794d860b48d0aa58b0f1c1c24835906a4b129afc03f007a168a838c48b20e13b6e68e8edd07ca3b6a9aec7e9093d4d6e42793598ffe4cca9abc3bb253d1a2e34582fea6ab16441ba51c18d72470265cc65d088d2f6e5ed8cb8a6a70ecc94f5351870e16f436385a8a69f1b342da44fb8e8a1ffc24584faa69b013c02885b8a6970f4c1f54edf806600dc250420f8b023b7a105c20f04154d2622892c48cc30dc435a857f07a6186440a87d310263fa433083e6a68f126477e45938c42164a8cbd19722694d162c0864710254d0e82e82fca68313a40ab4379805a0de48e044fb89f64cd62f882fca5ef074c16c51fd8ffe1d148fe4f05a66644c40b64edf8d8a21022f7c7011006202442090570bde0c02400c801108938861e98ede9b0f3c146c3817d1c414b561ec92d526693e2601e803904850cfe32d833f1f113e4e24583d325ee3e4a0b0c02702c14cfe1b383c906f905860158160a67b45fc0b0468b8d16204a99dcf4907ca34c299ccecd1b1605bc71542238162189c111500d87a20fb276fd00d266534e66f38d3902c63b7a70cc627102535fe6bf8e1902fa3b82950c0ff2541368e0b48ede9b27360c70e817d1e0135866c98d611c79364e0b9816f1b2535566d18dcb02fa355299bc48b0a4e0a4a6afc1771abd4cd62308446880f083418643f587ea101c308532f8d6a0dc4997933389164cc61e984faa46b027405c424ba46a0264125532fa332165a996c0eb017d4cae2fa860308154ca636685b6a64f364476f816f1c7516868e085a106f940560139014a64b00ac089532380e21f9422c439980a20e64017532181da4aa28e8c26d23a209aa98fc1490249447e36d911e9e9b3d346ef84991e854c76124926504d54c6e24584fa9fdf3fbc80484d8a633009c0645317854a4c0c18845a1a382023c1e481b30b414c5630d8222a383168c8e081b2a6273cd46eb84991e592136316864f07b22e6c2209081239a103a2f9c3d30be6204c82b88051099444e98386cb064a1c9c17e850b22254c4604c80bca61f0a54317867a94fb0c9c53e508d8a6a4232986c2770cf91ea623987a8a61718bc984c209048945e69819178a60f1b2c3945305840e18bc3085303804a00a40ad530194520f4c5054bd988ee2f62270c14109c146362ec918c80030eb400051c987664722913c5f7244d000e02480029003149c40051178dfa445a1b5c05106d523fe1e988fea5ff050417447738a5e1dca912c5f7244906162978184823b01fc08e484b8a52212a3d8c5290f6141c635a9070a13b023484e52f9853e4be23cbc04d0f2d493e1da924ea49b034c926515f83b2457a8bac1df22e94b860f181a88427142c10950d18d9a4342896c31d225920f606f883ca4bf07e4970517b83f245ea0a1c14324bd49562b29254a4f307cc93c522d8bee48b2422c647108908ce0fa8232a2cb051c8b2511d8a6244722d5c6bf0b5520ce3688832a103025c84052fd82963f4a8e6c3bd23994bee1e391f69de31b4c77850d5877a435200fc5f9003d3fd61de8ff49fcf00f47f352f984060ca417c52f78f5e1d2427d513d851244f297ac6cb205d) (ReplayFast.packedGroup 6 0x6fc5f282bd19661a542fb87130c121aa490382450fbe51025f2cc2717ca299262bc1bf203d0af625389850bfe18241a682bc97cb06fc80d4bd18b7a32ca5bfcb7f19992bb65768c3a96ff33742d38c6695db30ac2d38c4a95630ed41dd8cc2930b16242c691c690df2e645d08499170521a69018c4a8e731ad455844a9a1a602fa107cbd118ed06fe2c484a70b1a07fc0ea85ff0c1206fc10782bd868209b2107c1bf23f6161c2c482bd103a0f348f4942b03fe476c4188ca30dd618242fb86950e260914107944118de327c3358a64841f1a542fb87130c0e18243548309061e0d242be925b285906fe15e91e9285607fc8ed883123f6486c2c38589103a43241e683a719461bac253858d03aa182435485f70d2a0d1c1a9834d06121c4c53281bf18c20a14a2041bf894e27c42c38a5b0d2a17dc38981bf0d62299a0dfc615057606fc10742bb8b122982107c0470d2a17dc38986a90c120c24533820f199a333c62b8c3b193604fc06e8be515d9083e35486090612083c142943e841f011c64782bb041d0af665185470dd61624253858d03fe07542dd85f70d2a197c9e591f1057a0bd414d944321810af6253869d0bfe181c35385870b120134025805110de23544bf8985088a135448f895107122dfc6668c65177e333c5fa83b7037e034c25492e7057a21a43588738a797328c2ff85f70cf611e42c484a70b1a07fc0ea86090d2a2d8413682f506824302651cca314a947c62c385892795328e3758589094e16340ff81d50bfe18242c385f70d2a0bd4651834706820d245b0826f0e2647c407383cd231a2072651c589094e16340ff81d50bfe18242c3826d19464f2e14793caa1831c4c8c6453b83fe1a742c385890d2a207429d9434994747ec37586090d5217dc34a91f1069e0d4c3898309048a51046518555193d129e17690c1286e1a542fb87110d3a17fc253828f0cf644fc6638fdf066a4b6c1ad501b8bfe17dc80d544598022f360b18bcca86f0bb4a1b54438bfe17dc1a6867aa0d717fc2fb906aa883299ca1fc9a917cb0c5c5034ab18c3a2ac25d6cbe5175a05bc600543d980a302410d8b86a46348c4a1e5437a1820a3c19a943724624304a1ec69d0d520b6c0a285ff0bee19ec33b943b81e24632a1cc5531605313e0f181e7189d50dea1990c0a86b17fc2fb867aa8670cd45b643ef87aa0fbaa18c5890b16130c1d0542f8bfe17dc33b516f8d3a1aa416d825322dd480e9018c28a6d317dc9b44c278b0e162452d85bd14c12f8e0b28c27237e2f8a253c69d0d524aea107cc9f19461bec2a38c3301ba04fc385929f10a6129c107542d881e141a5e8cbd1093231c2a15c5870b1250a604480870bb9509e34e8695283d08c62c3858d046207d40da54258b12161c34e869506ba507e37883cf20e5430619a941f05da1a7435490c105b148ce07f9232a847038c13850c18d3a161c2c4869503e64302a10c3cf0bb9430686085dca83f0bb4a0ec69d0d2a1bbaa0dc33506b550661e58482a82f17f43028676982b0f2c60a5405a80a217aa0ac5d90bb602427bccf7f1b3a106c7bc509b8a8e1402820c65907b2112a369c64f00a2012c1ec90408ca7194c369934ca1131adc84d45378a6e4222a09c5c5269d50460aa84f2a4bb00f492e540f809a014426c4fed9fda1bd299ac52f0a622bf27f7c6a11fdd13d6142824687af0f5c27a528d817202fc317809ca23f0adc0e24f8f81ee3e3a87bc051251943ae18a80b121d63d6a652c1e71949061e08c829f064e061a286c50d09ed3d6e18a90f69eaf0a840e99043223e411416c814721c1379e7ab8de709323d6a7e2d3351f8950361ec84610889502e312831b0e1550261ad82850645501e29a872aa80b0f749794d3582c634d29d2d15306b5428e290848d274a428c180885f280717ac3904cb987b232e29f6d3ed10c550061df83a08bc71afc39043ef8a4e13e21f4c3ef0bc60fa29ffc6c10a5e1c82108c2a504220c42979c3d525e5455e08990a522ad4ff604c802ea7cb0cac9f24515995e145241ac57f10694fee0f082790f1e1de43a8800703514fe67f49359102115760c7855ca27b18bc89e53f787e219d29fac6750cee03cc23e53f381623486690816519f54fc630f80b127752c7e294852f163d4fbe3278440a7db20547f453eb9eda05d46ce53e98c5a1be29f3c52727c54f962988720842f17c410b535b86e2187489a935b0e1605a4999906927254f8e850892c906b0dc430f8834a727122c1b884a0a6f70dc49c9484da6f6213241ac44f1069465e1b8919722494f8637e829f11ae402a558cfe915621c2a97bc3350d321a4497b44a3806600dc25153df8c5a4daa848c52121214f76046808b0bba1bd29edc62925dd4f6627386cf1f914f5e3e08fe8842f085c1f64a9998aa20143e983d306e2187c54c9070a7ab144c89453d388824f461e083a0a79f027c0ac53cda04e4b42934c3cd24d14f2e1e6881c95db076457653c9846221229e3c12902461b3c8c253c58c564f0e35b8710a7831ba425d86aca77f08dc96f53bd854e0c429ddcfe906e2465a3c3c0b10c4e1e1a9dcc3d908c6102a007c3ad001d43d610690f4a2470f4c9a584f90aa205aa287c50f22454ebe31693ae90270f4c409500fa01e21242db536b8e0e4daa9aac3b526a9368e0b18da286f318cc1bc53178422)))) (q (q (q (ReplayFast.packedGroup 6 0x2fce0a592da97bb0d043944bbd81ee40425ccc29521012ac609982b71946320a3b1c3ff25d51d460119176802300445ee82c78d3a1a548f6915d0de108c60258c0e838316242c5940082ab0ffc2804011838200440aa835b038230e40b28c9521fa305a0e0c1c100221a7434a821f198907060e08b9901d2004434e8695032e054c37841c182c605a461c8c95068a00440aa8163187208c416391070bfe18242c4858d03aa070419a9422846333140b18c3900221a7434a821f8ada1bc20e0c69d0d52065c0a292ba82ab05545cc816302d2327c61c4155802232142c4858d01d61d440e08c6304a607bc0ea8155196a45bc11881451982087c0cb47519872305c0b293bf192905560aa8011190a1d4409c80330b12163402781ef03aa0aac8b78ff701d600e434e8695074e331c0484155808e010c0aa4751802232140f381e318e245ac62943978b1a162c01c93fc8463004464280df01a608c20aac155177908c66388bbd0382055612a8c62802300440aa8c38802300440788349196a4e2410fc69d0bfe15a46378cc882ab305c008816317324b64662401180221ddc019815518c6011c118821f18e2076c1cb8c39026e330433591f1214d0e5e10f815506920b1e2ff860904d9087e659821f177a05d4906421f86a630e410f80b719b9087e0aa8c6300221ddc9038c531732087c1a68c94843f087c8af42319982161c2c680df01a603646388bbd173208cc64d8c53042a457a0aad1f11982055406f80d318e209545de415582aa26141658bf3025e41d401987510f1e47749018c7082ab26141638cb505962fcc0aa8c7104aa43020aac1e1240e314a008c0330bfe18243b18011130a0b2c16391dd055641d45f98c8f196a31c4138812f02fe05c46648c39182e038c97287c7198232fc06f83970e9a330c0f486eb199500466318ab117e604bc1188033008e323c3a68155002233020aac0df01ba32cc63840119562323c5f98c630efe1f140aa83cb077e0f346618cbf199612bc8ba85a700220e3a0aacc6315622fcc09782310066011c3b18c8f0e9a1a7435486a30b121a540aa8cc323ea0dac65f91f3072d05566318ab117e604bc1188033008e1d8c647874d02aa484425291e919921594279521181ea04bc08d91f3857e32d41a391f318e1323e5f985890b160e9c8f88c8f0dd6332c1d78cbf073e10ac2178cc902fa2ef2647c3a70d3a1aa435185890d2a330c1d691f5191d47c69088cc0956347c465a8ab1068e31c2558d1f1196a2ac48f9c0db24352ac663181db23e232d4023878d00662ac4915874c9563161c2c483a7156247cc665522b826e486e1a48c38a4230edc90c86eb198548361a38cb4a407037c335827ea3e347c42ff8609064a09b28f9d21104fd47c61a9834d187233760b28c948463161c2c681d903b6314c6388231046633745cc51e9894a16242c584ad0962330c9e88cbea3bb07ec2c4858d03aa094c1658255196a2fcc860c17b177941d6023804518c60b2c5f94cdd82d23252659c35318710b9e07785870bee162434a9073231a0d4438941c183820b9c15582b71f1e2fca173c2e30d3a161c2c4869522d60b9c15b8bf319660e9c5588ccb20e61bc4339943119820eac65f4cb3a2d60b9c1588cb5196630e466e8bdd027247cc0ee8047207e406e3d082ea99bb033c12c8bbc95630e9c55883af286232fa659d16b05ce0ac41a58cb485cf2f7409c8cb2838307748b58c53033207043be879b05ce2f74172c13905c90b9e8b58c5303ba06640e0877d0f363ec45f9813305cd32ce629819903ba4a62651c77d0f360ba264fc3511929326e04b91c4816f025c05b4c6f864a31ba647c36b197d320e0ee82b7038131be3978c658e3e06e2630c0cf01b62eda3cfc28f0d3a17fc30486a90bee1a5462e86ef20661e7c19a82db04e20d6c66380e7246248340cb4c5d85da261262bc04b009e09d25f8c5ff0c12161c2c4879f04da0a3ca1344a7863e1c4a0dfc69d0d2a1bbc378814f282906e65f881bf03720c94253869d0bfe182434a826d0f3e1bba625c7371515309e2ff85f7287619ea0dcc1b9094e27c20dcc1b917e306fc1478be38d3a161c2c48695283e1bba5ebc5890b1a07bc0ea42bb97ae31720dcc4a717c60aec19881b90626161c5038a5b0c3a1ac49d841b98372299a5f1cbe317e1303e01d858d0b16027c07c802e97e317fc304826d0f3e32f25f1c1bf0d3a1a542dd86ee97af0adc5f54bd1a82a50ba0dcc1b9037e129c34e85ff0c12161c2c490c320ea1e7c136828f20e506e615d831f03711e7e2c4858d095307cc0ea41b98576179c18984a70bfe18242c4858d0d2a281c4d4829f04060d0c17c87af0ed606e4054908102d609bc0c781d514aa021c25441b98bce26a42c6858703720574a1e42bb8d2a17dc15d8c0f191e1c4c6138bf1094e2f44637879f01b630cc0a28be302451e7e0df8c83184e2fc45e88c6f03ce299c2c38a5b0d3a1a543cf878f04fe197c2de8cb30cd61cdca128c9f0de215c452a479f837e320c5e88c6f03ce129c7c78bd702721e7a5e8c58714b606fc1a5828f284a2f445324c27837e320c253869d0b12163434a82b718c207540f986ee981f1aa49b487df17cb299c18c8a0697c703fc6074bd3990630bc0b2922b23ba2f4a0dfc2bd037e2f946598c57184e0d4c5f18c4a984f) (ReplayFast.packedGroup 6 0x1a7434a838b0782064406c803d01ae31d40668bc1009602dc61e815305ce1bba1c5c191019a036401e8bc1009602dc61e815301ae31d41a9838b079e0b9a1c5c19101ae036463a80cd178209545bf819101b2035c63a80cd178209546338bf700220dbc30385f7081e1624643916f056e02bc53a403d837e032c96b83cb0322035c06680b7019600441b785870b122ec4616804b180e325412a8aed283a2ddc01e886912e906fe0c880b7037e0e2c2b8856b18850e2e06b80d9016e1a742ff8c3d18ea159c66d872703721c7c1a58cb6837f1a7435385890b1606fc26a84d30a6643241cf41bf8322035c05b81bf0716104c397876717ce15bc5fd472f988215bc66f441380220dbc30385f7082615bc3978c2c8ecf151c06b80cd016e019403480110b0e16243b38bb1185a30ec64a825506c212bc576838f15aa2d3c3e183710fe6137a3b3c69d0bfe15a42b78727037233945e28011163e307c24c823117bd0e2e0df8191019a036405b85ff0c0e30f45e08cd70ac611040659099183506fe2c4858b074906460c88b9d037e0e2c2c4858b0ece0f0427383a08ecf1a7435385890b16134c1d2d275203d0e2e05b8b89019615a45cf80d317021f1c5c34387877e47d20dfc191173a16242c581bf174a0e2c0e0838707490e2e0c88b9d037e2e9466a80b7171216242c59027073e47d41c3c43b173e034c5c041bf83222e7405b8b8901961a74353850b037e4b5c26941bf8d3a1aa435185890d2a409c1b54191970a06445c180f5037e2e1c1c3817d17010e1e258801106c202dc5c4806500d2032c84c8417071605fc3e68b970ece099408d8b8d056e0d245c841bf832202dc5c48ba5037e2e041c38b9f01be2e3c12a8b8d10de1dd42b18ba290df2e14008836f02a2054c5c8916f10de487a3bac0b71712032c0cb4387974a06fc5c092e5170d06fe5d280b71712034c0688b9f171e0e1c0df8ba2870f325434e869502a2054c37941bf816e2e24065924683232e1405b8b890296064425284b1095e2e945d08567037e2e040698c17173d06fe25280b717122a345cf80df171e328c29f419183222e7c06987751701064605b8b8901961dd45c080d1171e064464a8ba7170200ec1c380110d3a17fc30386a70b0e1624285841f09b2112c57c891115f616442de8ccb15fa0b8c0df477584622e1a0c8cbf3174902de06a80cf016e48545c08191170a1dd45c34a8d980e2e7425284b1095e2e945d085650796463a3bad2e502e62e920c8c0d5016e318490a8c95174e033c5c08255171a301c5ce85a70eea012c91981908eeb00442c38589007a25d42c88b8a832303545c380b798c203740c88cc304aa319c05b8c1b0b1a161c1198c5922be085496f40b781ba06442c68c610b0e08cc62c8cc304aa319c0cc8097016e019c3ba8b1317ee45cc54682b7196e0d1c6434b1380720e5c5de9216951b019c15f917283230644630872f992a407a0c8c0cf0e5e31945df801118c232545e5858d0b0e08cc5d985910072032c2c483cb03222eac65e8bb50b4e25dc5bb916f17720adc54641918796064400880cf0e5e31945df836118c232545e5858d0b0e08cc5d98591007201a4065869d0b1201340a4809103de2ed42d38b1316921efc9aa83e308fe495481787cb179206e4295838e969301a4033880b0b7d0646067872f18ca31842c6858704662ecc01c85ff0c0e112c0c8925500721cbc2c68c610b0e08cc0678bb318ca064420b8bbf002232545e58591169226145da924f0f8a1ddc91c4b4998c2251e64a8cd28323105c0678bbf0022318464a8bcb0b221a7435385871756251c1e584651786135425781911691251e0678bab00220d846308c951796164403480cb0b0e16246628bc323ea12bc1c58b4f128e1f142d387b9176a0ddc5eb81ef093245bc048814d175133160678bab0022164463080670196161c2c48cbd176a493c2d387cb12ee1e045bb800b177132f60278bd716ee45ba632c0cf0e5e2c042158c1918c232541df9431203d30665e481731755301e2178b008e5f1cbc630828525bd3016361829f21451cbe04b8c610e5e413a580c5890b162c02397cc61192a1a742ff84331846301412c872f18ca32f2602c58d18c2161c1198417085e09540088c07180a306492781990f961e048ba4c95879a325263ec3610715318606d8c61198a037463a90c102e645c42198c7ca1832fac1cb8c08a0eb161c2c681d703c206dc62d4cdd875640fa669c69d0d2a1bca667c475285533360ff883099972e2c9038b90977b01345de4cc9876e11643fb84de998b036c06a8b8e998703749174cc18b0e1634614d107036d0b8661b8c2904aa30ac0cc869d0d4e18243548be702120b8415f93bf22e630cc184877522be0c544f04cbf83fe3faa65ac31d0fbd32ce3328c7e95131cc45444caf828a065a651c69d0bfe0d2c3944bf38ad22fca64fc69d0b0e162434a84710ae220743784c958b0e16243399072930b0b2c4c24c8f99be12bc5fd4c8589121282465c2b71195318e0be8bfa97f332bc28bc51719552fd66318cdb0836334a255d1df17f212ac2568bf497f3333c2588bf8990705148704397809a03fc1cb4c7181e24b5a008c01125f600448fb83c9203d31be7c784d498c7107420f8ccc98a7013402884d49873012c8974c17879613ca607c3ff0a11)) (q (ReplayFast.packedGroup 6 0x34040b78cea80b7183c207405982c6343202bc6ff0be5014e6ea8d2d02c63b2a01fc63b081d00e69fb93f4802f192ca0940158072005c00a823d0e6222d201cc053114a005401c88a9114200fc189805910e1014e4528015007222a4450831b007f1acc31190a118a900e611e85291151005e00a8709002d0066147833500b5005e3168018802b22e401c831f2032005c00a815a8073226c45c8039007e197c44b86b700ae005c0408083227e0cd434485dd1f161054051403f916a01fc0418651051e18ac9e18897227e00fc7ef84f2807f0a3c03f807d066a0bb402a819706b500e6274803911721adc82488b4807313a41898039007e0e8402b88ae807f0c4c29c403989d208f419480530d86229401c803f111e164444593a10b7610b44088fe910ee4d8c43c87d9110513a6274805310e222e435b87130c6e015c10186330f5a229411e86fd115e228433088a88c674e1c11e44e9847a0ca402984e90b22080c39a83230626229403f807d0102020c02b8967258623f47c989568b23223c02b888689d30c4c11e84e9114214e444792c30e6a221229cc8a50d6a15fc11e86c304064f8424588a889d30c4c452842d10221e147f48871040611263338222885b229435a857f053e08f436186fd0e8a1d5497c848b1105014e02988b88827189c82343a1807e25e428d8986871718ac819437f8b8a4e821b4c6c327c10c86198904a85cf12647b842e186620d6a133c52120fd09860e9907284a3157c393423d9f8e22fa119d1d709ed08c677993471b91087e3599050843304f46ee420f9cbe12646d841bfa3a640ca059c6b5210d028e21681d30dd60b5a02dc2ed06b501661428f8880af1aec8cd405589ce44fa029c321040e18e49144027809a014401389650a46144c4a892e312e501062978531122100ee29485311225009e013850b00a20134294851d25c6254a013c52f0a522502003c1f3078616bc2ee40058086359c0028d0901c2001a002c005042a010c6b380471c520954716821b1092388a003c005042a010c6b380971f9d001602b80a30086359c0028d0901c2025c120805b0175001602b80431ace011c71482551c5a028c003800500aa016413c878f0f1a1de43ac80b3004e36bc0b18e1f069e38d49708e23047a2122013ce47037e0f8c0238e2900a607240e981cf0086359c020803b041e392c073842f012211f41cf83a309d2009c36e9160841f06fc1f183e5231239120dfc3bf077a392c1f28e4480af014c0218d671c7a451402b8d0902d236bc70a80f9279d015e0238e290086359c12a8e2d00ae499402dc0471c52010c6b382551c5a028c2fe85f517fe2ff416f863b0c5a392c335888c80af028c0218d67008e38a410a8219043a388c6848fe70c664532029c20f042a011c71481bf1f96388c0218d6704aa38b4029805500ae016c9fd420f808e38a40df8fcb1c46010c6b382551c5a083c10d90811a11083e0218d67008e38a41328e43014617d4439832d0e5a224a0dfc0471c52010c6b382551c5a028c2fd8e4717fe2ff42d78e4f037e4c1431686291fce45347118d09043622242c88e4503830ef41bf41bf9c8e011c71485af1c9e010c6b382651de2390c12a8e2d0cce0702051c0431ace011c7148e4717fe2ff4051808901ca039c725826104ca099c0628e430c2249241b48e4f0cf210b477881bf038327b4196898a837f06fc3348e2c8147010c6b380471c52391c5ff8bfd04c2028c12880c8837f010c6b3804704aa38a205bc6690772429a057c0d3251d01a611590f080cb0cdca03403d8e3e09ca006c065007a02bc006857105cd0036006803d016e4bac1ff908100d200f406580af00ca325496b8cd2816f019406592d7015e00f434e8695016e325437940b780ca02dc2fb86091982091205bc03d070e070405b801100ca003411b8c7919be33440688c8f178a49941f181bf0932482c5ef41bf80224a2429c40b78bce00f4607800c815f019405786090bee0d4c1a79212815f003401e92eb07fe4204032835300d331e40688bc4807b019400680af037e02dc03486a70c121aa401e810904170d241a7830902b906fe008836f0c0e17dc205926519ae034c5e240b780ca1a7434a821f016d064634e85ff0e4e06e4008836f17b61c7c9078ce2816f02dc8b78bd7001a01942ff86090322326c1a582748323179c28140b7815e019400680390d4e1aa4033803d210204242f391710a061a742ff86070bee16242c5856d0ac6057410584410742023c18e9226815f482c032406986a6019e9118bb701a631d2032c00d016e019c2c3858d00ca01a461e80d301be2ec4616803d046208cc12c82e080d3003403280b725b2310a032c0b7180100f601c858d0b1630e2006c19101ae06fc01e838b070e07040068c7317d6035c63b84af016e30b4065937901ae03345db80cb00220dbc10780af181214e420b9098801b064406680b7082600341558bd706a62f9c5d88c2b057e096461b400d8826064406680b7001a09541a98bb0801b104c1c58c95007a0e1c0e080b700ca01a403380110e5e0d4c6208c2b15da30ec1b084af071e11243e5800d24851cbe20980b706a62f9a209c38b007a251a1c3c69d0d4e0e1c26a438b807a064406b80d9016e30f463a835305cf1a7434a86f0807b064406b80d9016e00f461e8c7506a6) (ReplayFast.packedGroup 6 0x219428f8b3a807313fc316852b003e00e22cbc31f14050c062a385030b2e1444180831f0e6616a4432851f14021cd42a385010e1e1c0c2a38a030073195c00b85c51276020c48290370072093c2d845a990ca147c500854709fe1cd455e85c527d10c8610686370641165e2a385030a8e3ea228fc6450bc50c06288848b10ca1ebc2a384b506260c0432186450c921ccc28f8a5d235214ae27f93751631147e2a3851f09fe298c2e290371445147e2888fbd235243b431b8a571532285a180c48b0a2221943d784b50626151c39086870602080c28191a91f7a1cd428890ed0c7218dc4ed8a99138512d611982fd0d0e500a259c31f0e2d128e9a19336894305047fb44818c5619d20e6c1cd0b921202112c0b10fa61e2411283e887db1bfc4094389866624da12ec6cb0de105b615383e080cb1ad48c840638a5e046425a86c4800722c40b688b700063f1c45e405da7464ae2001c00300ba22b4031850b00ca018402f87310a5e252a030c6b909ce1b3c37686f10baa175c17682f504ba01440308aec84bb1b3c273903080cb0194297890f0d9e3f2412e406589ce14bc487406380060174456806300c90976398891680cb1cc49ed891680c7000c45680630d66017c398895d17324db43f34063800622b402f87311265018658f90ba80bf173c12e405d8006017c49586b30a6201744aa405f8e6222c402f852b07121ae435f80610b76173c42288230fe2018c46782ed0da21bc426d90071265018e422881f10c20cb49ce40618e624e0c459405f80be1cc49ed894a80bf139c3678fc90b2d01765cc90691259000e34088b10ed2019430c861f0966205c3ea87eb1022203c3588547006200dc1f683e90a3e17a4451805d00be018c03080370066128c25084e30d0a1fe43e4800308ba16f42d446198d62187c25988170fd6186446488b11f8e1ac430f84b3102e1fac30c88111f2224e432286c58a5e3eda30cc03700663212032c7690d62187c25988170faa1fac408880f006e00cc0328c851145019603282ed0a8e228c02e805f00c60184018803707da147c25185e909b6138c37a87f90b76000c2d440658d0a1afc36280651dbe24e2032c0370fb61b5c032890f0c32252a3b4c16d006200d449a88b512c11a06458816d116e22c434088f31f8e242432286bf0c3a12cc4088f910ed20c4c3c3873112051e1e7e38909051e14a47db8721118a0c9417683548d033f1c34088bc8ed3187425987c110a6258a340c2350b2f1cc4459416d914e05b43408031006622b44518fbd06263c122cad3590fcd05b687392c302da187c310887482db439c01880350d0205b444088b510f505b634080350b2a0c4c18f8747124600d401b87870f82165c0b688988b2b1a048d488a7006200d401b9135116a1f4449987c10b291a06961889e8b2b00d401b85bd0b2905b63418681006200cc0b691fd0ed12e662458ede8c8f1944987451f806200dc80644b3806a00dc358859688431b141c486470a3e0f5424684b30841005600a8bd0972f005460a453b802a14ea5c8c01528292e3e00a90f68cff005433f4399802a0e623d4c0150f512e3600a8bd88f2f00543cb4b8b802a3b0a5c2c01523612e0e00a91aa970300548b04b7f802a44825bbc01520d92d3e00a908e963f005485b4291802a0a42589c0151bd50bbe00a82ee907f005441f4add802a2b7242ec01510b92bf600a906487c300541f043db802a0f6a57dc01520212be600a8fda95db00547eb402f802a00ba048c01501212b566978f3107ca3cb2558c6a10de12a362738572836300541e59058811f023c1fd925303620e1253ac135095e106c664498b8d6a4d6a37dc6cf2781178637d85e090f3012443c498783ba2ac24bdc6ab1fdd14562a3851492f31acc9f342178bca085a4bac6c12121259e35993e28dab1c1c87a40af808602ba032c6d500c9255e2268cb2928f0f3464f48fd8c924f9245fc6b5272522e630f93ba916b187c8cb48af8a4640e2454c61f265d0936073824c914b0ea463e48a18daa501a1ebc48f07ad0e562488394800b0114002489b829a053c37a4897852a0c7498548938d6a4c32345c7010d15223e103931c911b197496a488b862a48222f6c6ff0bd9222637f8e20910f1bf470c46618dfe1982000c1350001221636d90448c3318649a445af802a0f3c0fe8adc86d716bc1b54883859642f243cc0dd19b921de398897090e70f6495c48718e6e2642437c65120660a3c2fe8b6090d30dc47b747d98d221a5c26a47c782ea05c46b3478f98aa46647f4478da06e11ac23183d90c9e162c2c4801124ea0dbc2228b9926c51de600a903708d607f4231864f07b22e6c22086a501ca3f5c34a86a70d3a13b466384d28eeb3f2c2e29017109110fe21f84370c211d9e260910c859b051c91f82cd024604a426691848eb3005415190288eab00547dd472fa0a60324241847d014219449644727802a49a2347c48b0d860ca4347905706011bce0f092928d77189c1018e208cf3005434f86ed258207fc8774633850a44ec1358ffb25a50dce1d983728be7034406b8cee8b23350c9968f2a8a731adc2dd85bd0dda1b3450044e9841a09b2237c01501222ddc0fe86ee885b18a42e78fcc87430054026897a847b1acc850931a810718b4325846f0b8e19d2040d155265a0d6203fcd0b00fb))) (q (q (ReplayFast.packedGroup 6 0x17be2fe85f518ad14564f68a6f0e6a29aa287c501219506860d085a286e71b341b943d18a021c521b9c5c1201d0c0639a832084ef1b2c49b83410de102be1b98301227e143c346863923520c4c315837f21ce02bc13b8999133a268c4c986b509164ccc14f86c70bdd09de380820304ee1eb440282f9053e279499989e684ef1e241e88893143a09dc48540af860244fc057850f0afe1a34380837f21ce265c1018a151416278c50785150d6a0a7c363848b11ad0f46310857f07a2221c9a28fc714c114568d4868d0c720c4c17e43a389ce290a1c5c51d19550dce057850127890c069e2838b0ad61404057d3750e060dfc8d493a1015e0bb41a0862b25861a1217dc02b005a0aa2057d2c3015e142c97a81bb960614742898a4c815f06ec0574205875240d20ddd2c3215502be9e2862b015e0fe481940af8a1e163c87393a1037618e48d493c50cbe1adc38482fb0d9e1bc48ae8373040a3c2c7a28f411bc20d0c1a28f251dae078405781631a6502be1ff90811e96363c2ad80af10d61cf2102c6b705f61b3c37891a90c7245741b9850f0b1e439c9d081bb23520c7c102815d1cd90816346863923520dfc189865f03c60bac3ce87a50eee20ac10282fd0f5e415c3a488670e121cf439d851f0602291a1b9c373027204f46f683451b950dce7a08de1068a04dc76b42fb85f60dcc09681150746378409d8f4e874704e40a08dfa86e71c0c1bf91a90c564f1496193a105f644fc34085d907460f8c31c8515068a482c7b08f1f1bda3d8c7a08f6b03ba0d84175849906e61ef43d04515a35218ac9e2831f0a2a3ec481983ff02ba1c866e08e6302c6346a340d0330d0a0fc43cc45158d6e0bec378869d25864e842ec862b0e0640cc23a872f0a290bee9d0868105f514568d4831f02ba1c8217dd2c3274217642798153029246a41bf92f521ce1a3431c831f062618ac381865120661a140ae85150ef20bec3a487868f3319443cf92828f0f0c4c0af9129144d1de60dc86a50e43398c28bce1502de35ea28aca4d0a2a1c8428f851716091c8642f8f9b133a080c80589e68a2f1924390939d0a3e1b0c54045158a2e14545ae471b97f209ca287c62b25de439c4d0868d0c7246a43bc8f5b0f5e1d2428792f5126e142c1a1912909f20f4c1ea8ac908d62bba287d0e713421a3431c87791eb61ebc3b587490f5a1f4c38d820323520c4c35b850f16de434c5728f931671143e2878b170f0e2b94426936716711e1e058862722451de638d8fc716c51c6e1bf86390d1a439c4d0871b16562cdc7ad905710ce46a418985810c8a147c288805715924b0c59840578406189c02b471b86fe46a418986390d1a439c4d086b70e36291424583bf149d1c6e10190d30e362d7c7c98ae28e371c042c08645148a1aec509468da742173c8d4831f13fe4e842dd868d23520c7c1bf8a010c72439c35b89951f8e281c3b4871b13f91c5e32286bf1fd20dc40588811102e3e443ea87170e411da686989f327e227ea38dc51d0a3e217c1ee93d513f51c5e2a783e8833306644c346818bb618ac340913e8d4b098c82986108d030cd4340468da3520c7c4fb46398c561adc1928639227e1a244718681879e0bb4819801901e21e5c0a982d7009e2e4231cc63906561a02342c5d90ca20a3c819938126ea11d4025875517e21cba340c68123520c7c4f04681865a18e6192893723520c7c5038325126e0c9c4f845dd8ef21e3435240a385ae028c0f985dc8c3334d46f145eb832a064c2f58b9109de15c433f45eb832a064c5c28b9108ee46d22f1c47908ee1d548be86f4896714a4893432190860c7c7de8a4d14b60c842598a1b146a0f4c2f1863913524ccc40287d30825178e18f90ec86430c7c42185e30642286a2f1c31f07c6140495e45df9b8a059c67c45bd811a43fa2d8c73714c916a62dd81bd0b5514ae1fd837c89ff027494844b58062035c81f445f8cd6037c22f44a78b0e1ae435643bf8072144486f43018a2244a451742e38f1e177c83842c1806604dc06d8742816f07a405b4083841a0cc413840398e6a1ccc0418a6300721cd439980830d6e1c5418f8a030a2200e435b84b50e29070636685c10d721bba041c0830072144438c82c105c6192c49d85c5002e151c48d828f0df21dd49da867d24ce070418091d306622aec789842b0a810c061df842f25990b8e041851110ca147c52f42c1894e192c49d85c50602020c43285110eea10b416087210d862a3c1478a7b276a2a6453b42c1894e1c6c49d81cb0c9217ac180864b0eea10b42e28017010600e4288828f276a19f40e082c114f22a3c2158f128583005c2e2867d077e24ec0de864b0d9a4d343cc87af053e0b0480582e306264adc1ae815301e20242253c30101061444432851f0f5e2a4436187210bd64e42180c51105da0a3c19a84b506a9020e9e2803980721adc18085110e6a0bec041909b0c6e129c55240838a221cd401c82fb0106439c9d540838a22020a25ac313010721943d7808285f7219428f87af23520c4c18f837f1402020e17d868d096900e618087350a5616a401c86cd0a8e1ccc2d8864b0b8a4d3427f8b2514f6020c9da82ed15fa13b495b45b18e662cf201cc3010a22219439a851f0a8e4e7439980388b530c0428888650e6a147c361939f0e66151c01cc039167914ae39983010a22) (ReplayFast.packedGroup 6 0x3f1c5038a2504060bfc1ec868320f916865248a030a4b4f5440490571f4214567e38a64894747b437841a185f616841be81a086d31b3c01c831f0626439c35b899506d2267c869805509ce265c4c986f1053e0d0445089a9065226748eb933286d3439c1b490e7015e1cd44d24497939e1cd4209cfc713a50efe7e38aa687473f1c50343018e6a27f201ed3870b761a244f640398602439c01c899d007a0da67e389a8807b02bc87389a5007a190c1b489990d7a1b3c292852113350da68738fbd13421adc4cc852905c500e601c9019015e0efc524841314523ef452283010d6e0da489f868909b616ec0598489146e1cd41d1436988260efc4fd820306023ef45228a2906e21ad42bf80390d6e420c4f380b1062a222c1b48e93092e4b1474c4413877e0f467e38a4c877f00e480c8301007a02bc87383bf1462280c10193ab1f250efe180803d1f7a439c1e883bf0406104c51687791f25104e10183d30d6e1c4c2fa857f08260c5402b91130c8628d2209c203007a19843d68f5a877f0f4c35b8fbd13fa27fc4fb848b0d6a0dc43b484130a721f4426d935c860300e435b9083015e0efc2518a110fe2285c28a830113e5145650883151d3215642aa8e55279a3a5a251c515077e44fc01c803d0d6e1c4c2fe8fbd2106439c50989971416278c2bf848b0d6a128c4f98321061e0a7488b44a38dfe080c18a829f0d1e128c50d87db1411145635b9083141d0efe35b9083077e283a27cc735142d0efe35b87130bea420c38a83bf09f2157c8498a1a89f31adc38985f521061fc450d9307066e424c285880e877f00f435b908309f228441df848b141513e601e86b7210602bc273873a807300f435b87130c2617d438a8fbd210602bc87393110a2a136c96291bf007215b4273855f212613e42f78a0f0e77285c39d8a0c8bdf17bc4ce8a4514520dc40588d211a6d17be30c85ef14761cec52b461994621cec51345ef8d6a3e9c99944f9949a28d44d48a5b14364ccc2f7937a80731adc38986131f7a420c05790e7102600e44cf8a1114a2293c30c857f0c8628ac99983711152222440287d3042d00e6409803d0d6e420c30c851100720efc3a4848b09f1204e0578a4314921cd430c473b8c8625d21e8c6b72106151c1e845158a2a1cea407c03d0d6e420c50889e31416122c89483bf10120c8482b89f304064e423f8c6b72106439c4cb46198642057228ac6b70e2a18642b190e70a2a043c8419311007a057419885de8fd705a40b38dca8c331adc38986190f3217d428a8715210617f42fd850105ea0bcc0ae87e70af6111c1a4809f06120a9c0ad47e788d2119404847998bf617d4025805108951d5e35a8a5a8dfb14a45a046198c321adc84190e726221454087803d0c563d546f6462b8662057230cc15d064214a42988a1e8bbf177c68f8ed902d237122efc61902ca177a2adc55b0ab23df228ac6b70de21a8493f44f9a60213e4514449d94060ca44f6403d8d6e1c54841803d0a01125669d8de902c63b82093c32b0c5502061968514807b0c949bb84950d6e420c38985f5260e17f42fd8fbd0e2a02041a980ef0ada15bc2b181930de21bd435086cf03fa465457683090882057401e8127093a1bf424c8dc08dfb0574755449d82ba3aea093c6b70e2617d419293070f321f9a040c3250f321adc38985f5260e1f9c09383250d6e1c4c2fa93070bfa3ef484190e70102284c35a857f064a283c37f848b132e286c18a871d0e3e1d5a040c127064a1adc9bb908321ce020438986130bfa3ef424e83710dfa0c84184871f0d423e7c17193f313391bf637e899d062a27ea37ed3330bdf0dc440288030fa61fa489a8169117d127609383250f323ef4873877913fe0c8419689ea824f0c941ab82f50f321adc9bb908321ce020438985f5260e17f47de87e70bde268452d89eb1426291437e871d0e3e0ca4058848b18aa27fc67b8b93024e200c184849d235917be35b90830e2617d419293070f321f9c2fe857f0d6a17bc50d89e3141e1bf438e871f0652122c3abc9f306120a743ab8749225117be35b871521063ef419290e701024ddc3cc835705ea02bc38985f5260e1f9c1b88127092a17dc3818681278e1fac2b0856b0bde2d3c1e284650c4200f47ac47eb8fd6199471c81711db91fae3f5817102c636a23f5cee3232a3b6a093cd1d1a6e46541c1874b0056049c0b88d028fcf27941968a348f331adc38a913f0ada44123bcc3151341125635b83250e2a0d541ac82f5092a46f49434495864a125435b87130bfa057418482a702b6027c8e944958ef20c941aa82ed05ea0bcc1ac86b70e2617d42fe85f70e2a02bc381830d278e1e642b68563032a17bc136875521a218840ea802d0052069424a86ad0dc21e1c5014799864a065c07191d28ef30c941aa82ed05ea0d6435b90e70e2617dc38a80af0e060bdc3bc856d0ade158c9e3815d0f323a743dec17f1c0d1e6617b815d0bea0c9417685f705ea4f1c17985fd275617bc1368b1f21a218840ea802d0052069424a86ad0dc21e1e3c3866b0cce3ada3c3ce7d0cca3a123bcc32506aa0d6435b871323a6038c9c4473b8d6e420c1e846c78cce3cca02bc31500ad1a3639a8aa28d0b0c8453e8aa68d0327b4196832706422afa315c62b151518e628e85190a262d1a315c327156d188636792c70dd9)) (q (ReplayFast.packedGroup 6 0x283a112c20308920892093d0e705c6104c171822105da00f401c831304063f1c59383bf165e458c09382ff15a21ebc96187490a1a2cd217dc2ff20ba20a2171c2ed044213e401e80af0c3228a2154c6b70551088601c831f044227da154c5c106e643647d2865521a9069e246852120f620143e98789034d08867e3803900ca1c3c01e831f062602bc87386b705c60bec503899513fe27e4501848905521e143e789fb034f02c430d852111fe44d4335836f034e088217dc0af00720c7c17d42e3807a00e418f8313015e439c17182fb940e27cc50192c306010b8e4ca80b10e8e281c4fc8a0309120694154c7ff13f6148483d41a586e220443c287cf1fd20fa410b86692629019622a803906821adc38885f5260e18dc176831f00ca27cc1d18a1a80cb115486586b70e22019401c83410bea4c1c18f81a5140e27dc4ff869f0e3e0b8c4fd41a5a1961adc388863700ca10d401c83410bea4c1c87391ed069e0d3405781a5146a296c1b88f2d1de637c4532866b02c63dbc9758d44834b115486586b700ca0bb419484f913d61a7c38f82e313cd019601c83410d6e1c442fa82f30bfa17dc1a682ed05ea00f438180650dc61bac35682a900721adc388831f05da1c0c2fb80650dc61ab417d82f30dd60d042fa85fd069a0bd401e84ef034a17d42db85b515f20e7406291d2855313cc1e085b5034b09b4040c1a503a90196176803906820d3435b871107061c0c2fb86e10d5a17d42fe806504da06942544065815e00e418f803d05ea0bb41a0834d069e1adc38885f5260e0e0c370870321960fac04085cb269a1d542fb86ad0bfa17d48e9826d03a20314154854322fe1c6c03240818e061adc38885f70d5a17f42fa826d034a0aa48bf808087d71b842fa857d079a20749a685a10e4d0e0e01c83410d6e1c442fa93070c6e0c7c37686cd07060fac22a849713e6286c17683a2892f115435b803906821c442fa9307069e0d34176831f015e439c24b8a3513ee13e619489e4892f432c24b84f906e2296c19489ea89f33cb47b98667093b127453244978d6e1c4431b90cb140e12744fe899513fe15f4058853925d6354222ac6b700720d04388863723da0d3c1a690e71a8245348e943eb80720d3c1a083eb1dda15647b443eb85da1adc38885f500720d341a08547260e0faa1c1c03921961adc3888637070617f42fa834d06820bcc176802d23c9113e730816f1af10fae01e80550a7e00e418f815d015e1a0476086671d050efe14f89f087470ca44f1439b8b02190402b408180aa020452a4127a5e24cc2040c53f1d4a049c040436981ca024205ec53f0a7a196498340659d76156473140558c721bf45a6852316b900f603283e3007a00e418f86b706d202f402a8aa7260e228428085f50e21015601e8039063e02f40578aa50d1a019401e8039063e439c05e89bd01620154534832d077d02f61cd8065007a02f41d1832b1f8e28d205ec065073602c41b4803d07d602f402a88a10d0a0efa1f5c39b00ca02c401e832b14560efe1b4806507c61b3c01c831f21ce1adc381805509ce1bc417a834f02ba344c72b8c13229a4f1c6b8816f1c110e6e1b4803d00720c4c05790e7139e125c4e68055114226bc4e986c30c861ec44e54369807a439c1b4841300720c7c01e806506d20efc192839b0747063c875439b807200f436786b706821bc42738a2a86d31b3c35b803906821bc4273803d015e28c439a8a2a83433f1c56840bd9f8e2cd2032c0651f8e00f40578a310e6a28d2032c03d00ca4b0c5154065941600f61d1803d00ca3f1c50d4065834202bc1d184f9007b06841d183690d9e00e405790e70d6e189c1f58f9f0a1e1ad41b880bd087a01942cb8a65016200f489a8a48807b1f443e787c10e8a00f42c94065a1ce02bc01c83690746068436786b707d63e7c28780bd087a0dc435a845501620fa43e887c10b2601942dd839b0e6a298205ec54708f602f422a80b106e20fa42c887d10cce4f5a05ec54708f60dc400887030b2e288405887010406113c41a8d4310d218fc05e870f0139143e1b48039063e0c4c0578a5713fe088c52243eb8342151c1d1850e834300e418f83eb13fa0e8c1b486cf00720c7c87386b70e0601543a584e70b761bc41a0834d114227ec44e89e1140e27cc24586c3016222e44ff86310b3e0684253875521c647042d1819d04d603144fa832d05250186299806087d70e8c1b486cf00721adc2ae80550e96139c2dd86f1068222841f545a181ce474a1f5c20300720c7c18980af0d6e0fac1128a65149212747c943eb9436283c2f789e2844b080c2d0822313ce293452293870c621eb43c48f990449088e058861b04060f4c999880510121f4c3c4905707d6088c331868a8bdf122c42545a186e23fa440b88190faa1e2c10180b1044619ac1f4455d86d2080c1d1855d1422140452190cb2666293c33088048abb02bc52843a3815e4b0c1d18a51074600e4961831f13fa0e8c9618a4307464b0c01c831309163f1c52a864306561ec4294868704650f4602781f301210e8e01c8369063e02bc1e885a1069e0d04176818f02ba0e8c72b8735064e3f1c4f843a38e6a0e8a1e8c6b7007218dc1b4831f062602bc2d0873507a21cd436786f109b6122c0c7851327aa200c40487ff0fd21db482b880d02d61574054844d08a6) (ReplayFast.packedGroup 6 0x162334cdbb0cd23972320c6411ca51c5634a91db0ddd0a96152802e8b43416c7e085a08e270ce4154405780ae0d1c154405980b2394a388c5030cc9178635985e08213012c8c0809702111c3e31d8248861717d4185470183ba3c7237fce0f1aee05ec74f46b59d0219ac75946318c62398234fc0eb08dd1a3e1a68be28ccb199434f459398f219ac66b44358b26396202bc0570d6a10d434746fd846e4cb2332c66b0cc91aee01c85088d6b19ac02b46658cca3ce234fcf310cce3e02347c66b1cb90b8e1718e608d1b1734048468b98fe255c3338c748d0b350432c8d4102e2186a32cce1d02f6360a210c4210cb235a205dc0990175016e2fe805a8d074bec20546318c623a6a340cdff02c63542331c6631d9919a60b18d148b47168c6ab46639a5e058c6eb440b8bee181c20541098d521a9c0844425884a111a32cc1731b3d113e2278e128c83380c0b98e8285c733846df42d785c60b5c9b08db080b301646d94639a88a2e245e68b8686d307f41b4463182ce346230dcd0702c636b20d2ccd5034908e60b18d46845708ac11c86108c334a8c05c46139e063d7c0b28dfe8bc717ec88845b78bea4dba2dac5b70b6a37222dbcd3902ce059467e45b59b46348a2d1c16319dd028601280a123c9168632d90b28b3f38bc79e82bf1e2d08fe11f92968b3300cc01b803119f5165e0198035006233d22adc2b3057e3c62154c2a90ab504260848afa8b2735cc0b78e0a8b2305dc6ad455d9d6a05cc707455b9cae35ac0bd8e008ab305c40b98ea48aa71ddc0d64539809e07bc048452580863592290ce7902f6380a287c5530ab508660d382188a1b1cd443b436980960da2154c2a902ea05c46ad44f98e5214fa26ec16f02e6363224bc04b01c202421f5c3c507d5116e6be8e1702fa3b3a1f5c0ed07d511562cc863c88a7354c6d8816f1b41112602883bd012110d66bb816f1c1d10860bb816f1c9d104e0bb816f1b5d10160b78d0887d7496494d412b899604aa1edc62d27710e8e31a86b91f490e7638387030e661cd400f8abc87071c1429f43798bee181c207437386ca3c8c0f08f0886cb078c0f38f0685d7078c17543018ac20ff42de40638d82018a17dc2a712f50b8e16b8167106d05b619887df0daa470c0b642d791ea36da154ce091cae05bc6b842a39ad638040be8e62845b178c23b847910ba1d5414c835a8453139c455422582a203c43934223840e161c31a8610844344a4800909e8383012c5cb419f845a067c0d941a7827604fc0a08dc2834b181c2ff8444814b027c0528270830f038c91d843b2631057e20281ae824f03cc33983cd08fd02ce0ce8257009e0f242ce8fe704520f6c1b240afa30a469a032c15309e500e67e3803880af35b4729816f1c0500f6146835a80731adc05990d3024e439c01c8313063e00f40e08057015e01944f189f3132e4be419487ad0f120892032c12721ce00e4189831f007a070415181c121ce00e4189831f007a049c02b80af0d6e01944ca815f0c62069c4fd415f8072439c18f8065132a02c402b89e10382049c189803d015e190c4ff8747034a3e443624065a1ce00e4189831f007a049c0e08057015e057c032899282bf070409390e700720c4c18f803d00ae061c05740b3824e439c01c8313063e00f40e08057015e190c1808735133e057c51c40af8d6e26a45038a4104060efc0598a55149a4bc49af40578382049c01c831f0626439c35b8057015e26a45038a550167434c50d8223149902be02b8127007a00e418f90e70d6e190c05780b30442434c4f9815f132d02ce51c90d3141902be0e08127007a00e418f831321ce0a8c01c80af0e1e049c89f81c1063e0c4c87386b709b61a242dd848901660aa44ca89fb034e27fa154c6c10c86061c3d8899c844300e418f90e7133e057c4fe40af8d6e1c4431b81270c8600f401c831f21ce02bc8738039063e00f40e0812706260884151c99b13f2088c51b42218072070489f84db0d6e1a242dd90cb21ce0c7c0938643091202cc4ff815f134102be4f9899702be283202bc54700ad028e24480b280af44fc02b86d1218600f4279814902a61adc34480af23b601dc381833501460d6c16b86312196093c0e782570eb214020e0c127007a00e418f90e713ee28d45138999030f190c0afc6c10a5e3eba093c0af1462061c093803d015e439c35b89ed14ca269451e913f0d12122426d85bb02be02cc50b92c314a21494524415f8d6e00e401e80af147a439c4d282030da21c0402b83130e06295c2c381c114ba16043228a4902be1aec17d8325142e0a74151837908b5061e01c80af0b2d049e01c80af0b2e00e4057803d0626049a02bc03d00720c4c05782ed0442015c7e389ed024f299451e832902be292202bc057044200e4176803d0626439c4c9899b1f8e26a4032c32902be267202bcfc70442049c01c82ed0626015c4f889e70446278c39a92c313d1015e11081270e0200e4032870f007a0c4c873829f05c6015c15487571482296c24486c92211015e1718221024e00e41a6834105da0bcc01e86b70406290453085810c82061c52a90d31436015c526418794c213741b98a250cba42cc0608519030d0dce229842114990b8e110812700720bb401e83130d6e190c1948735270e1eb482b878910ce08943628a38844b434c1128a0d02be))))) (q (q (q (ReplayFast.packedGroup 6 0xaa2262c04b00a2110a162c25b058a25b426280b4858b00e428182c5016a13b4275851b09820d4457e804b0f4e113a28dc0b5058a140c27684eb06a22bf421ec04d009610f2162c0391f8e0b1225bc35106862bf4026804b003600740ac82a8858b02d427684eb04b60b145a74475809a0aa2228c61d12f110b62fd86030cf51046375867c848f0fc433d407380e62e4205acfc7048e10b405a82e18e6628aa123c42d05c213ac36784b7048e0c7420880b5062611d433e844d0e660fa442a87d3149e11445084475885a0b8427586cf096e091c18e8411016a0c4c2dd8733149e1ce4508442d85c213ac36784b7048e0c742088039016a0c4c23a867d089a10b45678b3313a22cb431380b126961f5c3b68f8c885b00e4529803909b610b223ac0391466091c37285b909d61b3c25b831d05c210442e285bb007202d45298a19134e297c52c89ef065a1c5a1f4d14912c62682170c4b70c5a1be425b862d048e13b42ed8651066240cc0e08ffe848f12dc01c8323202e12dc01c832309da18bc4828651040e2d8412340b58d9e12dc01c84eb062602d418e8a6705c211d433e844d082228d44d4914910aa1f4c52d8a1b06e202c41f44411803e1ae43148411246e175a23aca350b9e16ec37e42e1896e18b437c84b7016a1bac34292d705c1058630e89a0816b18dc01c84b722ba13b42758313064618bc48280b50a12058423a893f048f18145c841618c5e19f4a0b867725b6193c42091e3010e0b8c123816106fa146c0db8715804a4e1223ac62f120a181423a46fd94361ce452d46058c5e194481992db003221b223ac5cf0bb616ec5c8897d0e72243205ac4b700720c8c31786f9096e13b4461862f0b9e2e4423a80b5261e10343029241048d1a163168475206518de01c8a668b731b3c95284bb1f45144601c8a62896f096c25b9133097f00e412d8a62896f096c532445186e22384521442d9432292c52c851120e1104621686b90a36435c872431f92da0b164c687331311096e162825b0cbe1a3a12dc039063d094e12d82530b710c7e162845106860d4418f84110dfa12fc28484ed0c6e130425b86848c6f110c261843c898b13ac38a4451858a0d4420890850a120b1437e831f22ba114225bcfd30551114625b84c508a21e12208c2c5082212fe275804b0e29104627582c506860d4418f8637098212fc39587290552180c2fa93bf0a06104231bc2c5068618da395c72b058918de8d1872a898b131439b8735163913165888731161d10f66c9881f1c9a05bc6ce431f898a10f418f815c898b197c16283cb20760d0c1a88eeb07b2131421e87030c6e1cea21ec43d058913161fa82c50cbe0f2c7759089058a052402684c507960a441fa834306a23ec419180f3079611bc17186990f111cee11382a8887b197c1e5903b087a1cae286871589da2d3a290c5211ad91c462fc860b081d16461b083a9071d145e72d8d7502de3832151c2a30a2e05cc2c846fb87b24072162c0390a060b12315cc2502ee2eba1fac0390a050b161fa82c50b2514ae07492d6897303fc8a844b78faa1cd439b8ae887eb1b3c16280390a5618ac375835b09da065c07187d10d6a1b940ae8817060a12dc39584b907ea200c581462b858a00e4388452b858a43f435a44f5863a4aa2249cd611afd11ee34e8714843304dc10c444b8652301217dc2a105f50bae09c82ea86770efc50342e583c60b920ecc33b1ead002e0ec800a821b04bc086444781d21cea0d2c1a5088d0f7e1e2852a835707640d5439587be0e52210c6cd16fd0c2e10384f4816f037c05b42c589da13ac16292db0cbe161c2c48c790cce33a440e835b21fa307a162c4ed09d6108402682c501ce1d547d892db06b618ac23d42c58842130c260830b09da112c16292db06b60b3c87e8e810cce3afa210c30b0d9e13b496d8421086610bc26c84930df5108627692db0d9e113c210815d0dd21f3e181835a8843113c0ae8817060612dc21046fba29e1d6223dc2e318424602210c6fb1b2605e40b98e40866f0cdc39a8a88866f312c549430b8cbe11ec3f884eb1dce1f3c36784ed08421c1440990210e560c2c19b83331032204240fc17302ee359240cd3c720121ae4015922090271b3c25b84c110261ba422788178f820572409c4c106b60ccc408c15d089d108632f87f1084215046739439188910862a0865f0f9e1fc440886eb058a1082408d15d0cbe1fc42758ee706b643f417146fba7d63c02162c6e909da1bec16293c6901f05dc6bc480d82fe383a401c7350e6e299a3ffc049008636623e8c7d119b1112e300860b0895175e35c85d70ddd1fc61e587e981e2120a3eacadf0e622b823e8c66b18f51f3e07394188973110c25c84478c0e17fc22347c18e0e2cfa3d8c2b30562389a286c50d10e225ca363cf3b0d8e3e0a1facf370cd63dfa11dcf7f1a9e0f947b84239847237ca0dac23b1faa021c0da426986de0044134826307e91ebe2c585890c0e17fc9e947ad8bea17f4136478b9b7e3a6c0b28e608f133eac87883108f0b3be46fa81631a911de60198980834700940d188468ed33eac878830c8eb3398475e81731c251cee90291768d031cec7ba445b8d023c0a210c45b0cce10846c347478e561cb435090ce89bb122c119407d82c601f222dc45b09ba357c716473b883e366a38dc6690cd6) (q (ReplayFast.packedGroup 6 0x47e4932869f034a19ec66b8cd1178a164c20d8ac489eb13d415ec609057a1aa418786950d3a1bc41a0831089eb1a5434e86f1057a182435484f506120d1c47088fb09ea026490e869d0d2a1bb4471d1fb120913d647088fb0132487434a869d0dda0af42ff85f7277e19eca1584f4857b1a54471869d0abe1bc48f682bc920b17fc30485f70cf650ac42342bd82ba238415e8903a42e300205fd2c30bce02fa15ec69511c61a742af82bd0de123fe0f081db189923ee34e85ff0b0e162434a86ed0afa1bc41e68c950cee4ebc40e44a38d2a1a7425148f5919223ce34e8695237e043c37848e18ace1a5434e86f111c2158c471c15d183d238630486a9069e0d24184405d8cba0172242c07b00ea121246cc8c9277e307a21bc437185e04cc5f34437826204f45f64227886e193c21982270cf5091e31682470c2118a6314862d1fca47bc33e48d780220dbc9889321081522d633588b4858b1934162445588061152213c64f0c22109c33d48cf972a2e246198169179d23268f38c428f6b03c47ec445d8f6a117245dce9111763952462c699239e4eda461ce0702de35ba45dc1711c0d06fe07181be9173050465248b78c8e0c8a45ace771ca605946d946ff83ce078473344b7a6c60f647e884b68a43148433586fe91671e1c24e48ad8a060b8a44cc085022921de07493888f63008c089467991323a1a131c263087d188636784d110ee134c02886210cf11ade6f681631ddd167e36786b721da0054378450d8f62167c71b82b71e350c7e286831e9157133c57686f490cf219c72f48a98d9e4b0426a48a789ce37ba451cf0f1e52086c69e489f8bfa236244ec4710a0d1c060f587009133343c0b48db48f63167c15982b11c491c0e38180eb265a179c946455b8ab61ec471948939bfa05a46a744ff81da13fa08ec6cf0239222e6d38dcf057e376a444c6ab09a91b6636c81d4847f1c1c11f93088fef050409c8de4847f47ec11f440d83ce1fda1bcc3790f821032440c1631b5521ee2688051170121de348869709a50b9e6fe82e71f0921d67bd8df509323dba340c3b707563dda20cc681083210746cc48679b7a058c68b47f783b639ba10cc8671d2d069e10c81a70fed10969698424862b16e418a47f79da604e409e8dc687ef0edc22c87f707ed21c60f4935690db13b427580908d1b172c346486990d2450a435c1671a29068e0ce81a290d34edc98441b383f206ca433ce5d02ca36ea430c3b70ea5047608a811322ba04721fbc3b709c501a6075806907ed08ce246823290a737e477e81631a9916e618c85b8908b0c7444b9179036d0c5618a8a0490871ccc531484194ce0c6c4d445d58d7217541bd45b18b62299a41bcddf1daa058c69848359a1a39ec1f28e7c8db70b8c1818d4083b31b6c0ec46558cae09c218ac315134d0e4e32a83930b964d3a0e5c1cb0b9a4ca2414c89b02ad1f863f085be90470c644fd481f89521bb2366c6cd0d72464a11cc2391de9206638392ce90271cc455948118632185c359870a8dc71b8c1ad4803988e2f840b18ba48fd7352c6fb81631df5125624a87eb1a4a059467f47f1853e443a395ce5702fe38022e9c29520a90de6008836f06f1120e04680850905070675181c11af1143e28785d28447088c1038b568a1f143c39545d38a1e3bfc2a78ef68ba3174c2e880908faf01340a382ef025119c68298671044d1f563ea80d1019a34323eacd6d01ae33aa3e8c097039e00ba39dc73b1cc51e2636886f10d320b723c2c3c907a11db675281751af51cee2ac8e150e7305e4704472f8dce1b84356472b8aaa152c77d441388263562394d1fb04891a163428f5c880b34942028cf08cb3365c721816f1ddd02d605a865926c91c5e529831913f91c4685792c08dfb1d541ae46d38da24a92347ca5314aa1cc452842df81da4bac87882de8d0b3c040b28dfc8cef03b40d7462793760c9c4df461b8d661ac4516460585da1bd2301c20d06624aba0b0c62502c1175e195832d14d916e618d89948b47489404c922c8287050c24944bf8b4612fc2a685511ef5168e77e8f010a923be225fcf7f0aae3e1225ecd8502f6387a25bc64f08c616e4235440d8e22103499e446f8c3638721b2c5a31b050b1616f867a84b734a46e981631d910816073872e838305ec709407380e6398205ac0b502e205bc6ca40b59c8205d46b240739c2605c47514015807202d400886a70b0e1b3c18982c5038200544b88929281e25a4285861d06e223ec369891512ce254a00ac4b7058a13ac05a91f709da1b3c12d846f002200dc2ff85f70b12162c34a84bd15fa1e7c3778c89002a19ec63c8c69184e01cc8fd83650196478c0238c43073e316c5d1813d19a2086c10244b78a1202d416284eb23ee13b4367846f8c0e17dc34a84b7237611ba25bc5ff0bee19dc33d8ccf231907060e080b5058a0e240dc86cf0d2a12f437785f709da13ac28187331f6622ec6728afd00e615020e0c2c50d9e02d434a84bd0dde176c3cf85ff0c1217dc27684eb096e19ec0e0826e897b1bac83542c584b6294405a82c50bfe46940dc8733097d0b1612d8a510646085405a85ff04b61a3c281915d18f22f7c83a84bd19ca424c16281b8897b004401b84c1097a00345fd920119a204bc10242c58e662d9a05ac0b5051e0b122dcc2270889146e026804b0f4e) (ReplayFast.packedGroup 6 0xd348a78406874b450c51a938d1ff10cee1a386f4844f003432785fd0c1e089c222423395262b0419d8b6b17ca2d54193823284a309441a0439796d2148c5a9438b8676281c52689f1064e443a1c3c2d724ca35ba1bcd40511f90dbe42d93fe86832d542918b6a858f14bc57a41438286125215ec8210b56297a15dc453093210d214bce591cba0f94685428385062d94556851f1f3a4452141c7f1155228043228974829b00340a690a884ef104c6aa4219868e0d0445a821884a314a45a2424b81920a8a11fce5502e6381a116c73b0e56156439c420b841608b40bc81811ad508b63b68e628417082c72b81771ae1082e3b68eee83971adc69f41b98d322ac20dac04b0fa106be07e8710834b17ac11641918cae072a050c0a1216504260698a74817f1eb444740898ada4b5a00ac4e70029019e265812880232cb45798b3b10022c92006c067011200340a992db011200340a980670fde17fc2fb867b001a0224033869d0b0e162434a910725ae508407186ef0d120d24859400d81124574084800d119e240c96c8ca9188605945ef400d8112019c08483cb002a0644a0888c901da307c83b88d7042a236463c80110b12162c9e88cd1075213cc0a49201001a04b4008803708f6197c3cf80bf20690426163801106de06bc90c808900ce00dc34e86a70c1217dc2c4858b021206d400a940f09d613b44678903072e003426c839f034a03848408497050608540eb8fe124b60de40fb843717a642c415d8ff6836b042404480670bfe1ebc0da88030716424c0dc41b58212022403385ff212606d40dc41098112019c008836f0bee042400a88cf120643b4281840b0b46235a084c0670d3a17fc08488cf041618e2084c69d0d2a06bc377808900ce0424033815d125e14fa084c903069a04240d2823e821317fc30486a3021226148b2826c847f1a742ff8bdd0a8506be04480670dd60f3c0d7814f09e6019c2fb859f11e6140c60f41af811217fc0d790930372019c11f88cf100600543d7838a847f02242ff81af212606e41e780670d3a1a9c34a81b5002a503c27689030d3e026447141b58f5e45c41c58bc9188e308c1cb81b4835f0b1c04480670d3a17fc0d788cf0c720054105d0fd09f106be0448cd50dd6019c35385f7041613042cf881b035e140c34141af81120f3c34e85ff0bee1a548fc92650d3e19eca1581af0172008c9228bac841747ec044806700220dbc2ff86090b0e17dc2c4929d284219ec105840b183e23641259310841717fc105878d0a79082e381850881131a7434a80890de102fe47f820a811347b434e86950de202fc11f808900ea03c429d901e847f019c34e869527121bc205fc06700221a74353825104ee02fc4648cdf072e134c5ef8ce518862fec24c854d095a2c8205fc0390b0e1a7434a86ed0b121bc414b8945103a07fc64a823f119e0944033850908d6333c05f4297847e019c008836f0c0e17dc20786ba847f09dc12880670d3a1a9c2c4858b047e0e5c26983a50d4e1a741cb84d3162a00441b785ff0c0e2bac22084ab22e22bdc5fa8c1884ef019c1fa8c1e84a309440c888c9183e0e5c1c3867711ae1a7434a86ed128a325415e801106de161c34e86950dda1624378881d07b609dc14b42bd8c1217dc394429780ce150a128c1911192307c46b801106de026430386190d3a17fc34a86ed052e50aa11fcc0f0bce1d8a0c8c0390a06019e0c8823f237e019c008836f0c0e17dc60f856b081e164a11fc4a30321082e6278c6a8323019c15e81911192082c27385710f5e307c9588ce51906318c5e2420b80ce064446482bd0d3a17fc34a90930de206e467283490e3e32ea0c8c03900ce06442b5801106de181c2fb942c8323064401c801106de019c30385f70ade50b20c8c4f500ce233c15e869d0b0e17dc2c486950dda1bc44a28c9503fe20744858479017f4afc58083a109561a5434e86f106821d540c8892080cf02fc8ae8067017e082c60f82bd09de13c434e86950af203b43d3869f047e1d54377423f82ba235c2ff86070bee08fa105c607057a019c05f84e700220dbc0748571081618649328023178a339498f8c6280cf02fc27384ef09e20af434e85ff0c0e17dc34a856d0ad609443d781b900ce0e5c0ae87a722e21a7c7ef820b0d1650ac954823f863a08fa105d335188e2f240dac16f17f9019e34e80bf0bfe09440dc84e7057a15ac3d7856d0bee1a544818c1b00ce19d4377834d12ae4cd46114067857a02fc27385890b164f442b5869d0bfe09440dc86950a8e164c3d79171041600442b68c1b07620f8c48184ef09e2161c2fb858d0dd6238402681250d3e008c7ef8c0900ce06d4a1586ff08b23f3c3f182150f2619ac14048e1817e15b415e84e70ad61ebc354d1710545082e5fa8531179102fe05f809900220dbc34e86070d2a082c35480e924e218644a386ec8d53082c15e857684171a7405f86090d521a54470820b0de1238605f92d909eb0af42bd4379808e01145f440bf8d3a17fc30486950de202fc1a98c5d069209b205fc2bd0af6307c07683ff017e141a15ec8e109ea0af42af88f5183d0af634e86950de20de40a68fd305790de634e869509ea2384008836f0d4e17dc46788c90c7215841bc85938072141a27ac01106de1a742ff85870bee1a5427a855f19aa13c427785650816))) (q (q (ReplayFast.packedGroup 6 0x1cc456b828f0e622b5c1f888f1066217ac02c81a506b610442be44078c0640cc829840a87ff1cc456b43f187e20ff67e38ada87e300e456c873315a50e5e18c8e9a8683157c14e42c78cba425a141c1f123a109ee3848294843f087c1cb4221853a13bc278805905da2d3ca0d4059853a157c02c84f109de139c886822080c7122445780630fda17a485a422186622d3c1ac86e306b61ba4139822c843f14a42978b4280b30f5410f829d0abe13c427784e70ad62d3c0c8883f204606440ae910d0546031424b915d00b1087e14e84f109de2d3c7e383f107aa0a7427784e70ad6157c10f82150c7645740ae84e7221a13bc110827b0f0e1bac1ad8407181619ac60e427b882e0f8c2a3822d0c820a8c20380c504ca1d54206827b0f2a1f9422b855d187d08860ae86a900b1087e38485b906820c9410f8cb9018a1d54191835c843f098c10f89ed0506299210fc6170e62087c163822112ce27221f8c7090a0d016639080590cd219ac99a8b1b0a5a2d4a1a0c32306b109ce881844484c709cc1a0826287ab0a7427884ef0ad62bf433f86eb06b60cc414e84f109de2bf42b5867f0dd60d7438488b6868314a4139433b805a0752199c3330c8d087e5978a8713ae087c557433387aa414c83142c7954e23b44e94127834a119c23c8477024e1bf214ec039000908fe1998746824f049c19d4233847e3a72002c0690ac2422c1198005149509d60f38c4905d1098e29882c6846701a444e8232849703fc82690bd213908ce002827483b3039c84c40818f9e0d72002c0690ac2020428383f908c211cc236847107fe0764002815d046614a43908fb123da37ba119c15d163a149c08e8720800b057411982ab05de092c57f87211cc63aec7558d1b1d1e3ec409f8037076603540b380051d3a41e47df8e8303c6077473693c91ce9092e1a087211f620cd41164233853a0d0411941d980d2141c238846d08e61184040856107fa0fc40ec824b05de0fe41fe832f262e0d6c95a88332382098437a424b94ce2bfc1ff87550dea098c3908fb10226008c125426387fe4294812849502ae0c0c18383d117164742006c00d04c5128e0069138891b003427f4247801a091a162c00d0589109e006842688f7003440c4451801a1cba225c00d0ce108ae006822a85bf003416f4445801a205a21fc00d0f8110de006923482db00340b64423801a1a92057c00d015d02ce00680b2859b00341664421801a10fa209c00d0da9103e00693de840b0034102435f801a0d7a205c00d26d5029e00680a6880f003444643ef801a1d821eac00d26090e9600692ca813b003404e438b801a46021bcc00d23150b3e00682ce85b700348c342bd801a3e8a114c00d0c21050e00686ac810301a42b0850708c211c41ff80810286057415e91ed02ba0af47d888a704510af6294872084531cc499a838b0da21bc435c840682870204034850707fe0ff41f883f90ac211c4236847308c211340ec8731266a050c18982292201050e99a8b2309ee20143a487dd10ae21944b182bd07aa192421180c11462088488e814313da0c7419789a1262e470215ed33515e24e3489689c6810301a4283847108c202042938a2483b3076400687070eaa1bd46f784cf057a16b481542bda13a417a114c4950412455a10cc6250c462712109c62b18050766150832f05de1b741ad82d905b6047c29c40699f8e0e945258069074a0864283857b0452076428582130e922194511911d057a1a1c35f871d13de0bb40dc8fb9066a22141898a0109ba2cea15ed11d06f24e7c536832505da502488241d98af6142c11482130e92219411a81d884270fbc8948af283b3084c51192f3100a190c2858fb713de0bb441986f5037a16ec0ec82bc874b141c1d28218880f1cc48858fc310a22a74552845115710e962bd8731046a084a10cc21914cd0a5611a8506843301a42bd8a4d0a1608649ec8a3522521d2442b83a5052a2f944b18a5a874b21041f44295852a0c7442282f306b90866285808194ca28d49c691290e92215c4088a07225a3fe2034c00d0a0e15ec2a280810c5a007c235864f235e01a425b40818a0e15ec2a280810432292c533829d0da20bb43788693074a101c321864525ee2de2203c975147d0e960068325220a1d84191429d853a190c5a88abd089627b214ec5d712ea2c9455585ef150508662bd85450432084c5258a67147e190c4ba832d13dd020600685070af615141ec829d0102100c36a42198da20bb48958218853b0a7413ac27514910a76285829d221629941c586d105da1bc435786b9147a42547e1861d10a22ae21c5d10b164627b4361911b10961784552429d8a160a7436882ed0de21abc1c5873114810e2e30b848d0e622f9486e429d8e620e2a0d7c857102102062bd80810d321ae40d78275042506be2bd81af042508661768833065e1bd41ad800704aa095ca0641af8e6229042bd850b0e62123451a8cb51082436c1f440818a0e020435592c1035e440c2bd8213001a1c1c2bd82cd04323eac188805b2102015a040c5070af6084c04082758e622932040c00d0e0e15ec2a2850b0e620204593938d0ec22752040c00d0e622dec19889f1001a1cc48b1861716f615ec2a2850b0d920e9414e86a10dda020421085c11082186c2f6870a810306e417982a70102083432e826d04ea) (ReplayFast.packedGroup 6 0x157c9c582e3258647e203cc111003a006c171823b02b1014601d84a500f2013c0138051003a006c025804d02b61514227856110e6012c00d801d02b6013c0268507089d015e229886700fa12bc700403b80f21e9c025804f009a009c227823f0abe0aa4192801700a200ec29986cf115213542438057131a246416e829312bd015e3d3804b009e0134013844f0ac2015a11fc0270096013c02687a7089e157c2b080750036008403d84fd01720df49c5886708a60aec03e829711dd08ee025804d05c616d418180b4841f009c2b28079002e01d4028804d00f611fc86987d90a8901e6027801b003a056c025805d809a1c4a027c0270ace158c2b4804f003600740ad804b009a0ce40e0404f803600740ad804b009a07040138051009e012c0268349069622a402e85448077005c4a6849712a1009e01d802700f2131403b8075009601340cb82a3271610f496c820e8077006c03c8027098a0074025804d02b60a8c2b78ebc804f01e43cc84c500a2012c96e804d0076134403a801d003608ec16380b9004e194c0ad82a30ade14dc11f834b068a092413b8017129a23c44a4894111b60e6c43f423b80f20144026803b09a2005c242823b0a5e14644b9423b928614744a842019d6a19ac741407980a2013401d84d100f20804291852d122508064888527128101e6026804b003600740ad82a300a200ec268804f1d7638547578e751af612bc0bd8ea506920cd44658e8e80830c3c1a481b8807701dc03a8079032e15c42b6908b003600740ad804b00a2110c75e803b008101e6025804d0f4e0a8a020c419123d005e03a805100360084025807b002e09bc11a80b90402159c2b8856d124a10641be88eb047609bc03c81270082247c296895085133a946bd817b1c2908061378017040215bc437420184de005c100812700360074025804d02b607041a282891d3609dc18d887e84ef01440268eb91d5a12bc709426f80ee01d40cb80178f4e005a107c01d00360564025804d080a09dc24a8163060646e203fc1731b01005e03c80750036012c0268017041e02e44868289112a02c403f420f80f2005c107823512e5005e107826f002e10d446640178096013410782a9064a0a8c285820100a210d400b896b0a3e217c7cd91150c06237221ac04b009a113c025804d05461584437420f88ea10d4100826f00f212ac46a82a5031e083c2d382891cca22542e7897f0d62414419888e689571ccc1004475809611d221ac54700f208040288017191509be025804d066a0aa2107c04f1ca104262a3804b009a0a8c1528453086a15842af807d0cd20a5c72f820f1ad6042470042018096180c144826f040200e4472426f80722242100c079040200e44c8420189560cd402882010072005c267897113061b0c28e937284030a3c025804f0ca209bc2fe890b040212ac1928039096e247224bc731129d0a2610382890ca22d821eec3dd236d0b76027804d0d7a1b0c36088d1129a0bb416e84e7092d13663358e02899f00e446944b780a2005c4c18581046a049c483894f110e218c9ce44ab809e012c9b8449780a201343508888854b0144025804d0a2d01e636b864d0ca6012c03c828f067242ca082c105054a056220cc4191ef112160258051098a4104242447b8b36050a113d1cd044d0d062b1834088e73ec43ec40838cba020a238cea5068a398a236c0e326f1059e23d8c6e82cb398c74e816502ce370468d8fb107160a8a1c3c2331caa3a747d88177070d0c0607f90fa810b0f34042883b0946120c1808431045103de07b90ae88d70edc0a0874e88af00547d644398b5a10e4772405f80be1c3428144458d9e1bc47ca84ce886f005403244238d724782111c2430b6e178c1114411879a0f42206c42b21a90ff607c914e87b3056c0ae810521e50e7e0ff8aec861706540c98090853f113c1819326824f139c36781270e961a5c62986f5053e19f423b84790ea90a7e14f84e7024e1bd40fd86cf0e961a5c62982f5053a2e341fe429f89ce049c37a835309ce049c33e85690819049e01c81268457186c3854127846a141c093829f09ce08ac2f580690662069214fc4e7073e08ac2ec85db0b8a08d400f85eb00d20c8c23c86730cde19b45c681a50eaa0a7c08f843708464e6c3ba830a824f08d4283822b09ce049c2f5857c824f08d428383d909ce08ac2b4812687b3139c1cf85d90bb6171454685770f2e1bda1cfc46727590a7e4548157264a0e7a115c23527b216ec273829f0a162dc41ec804d0d9e014426a86ab090e14cc2e2822b11d6240447b86bf05260c9419688df118d08ae273823516e24f642dd829f0a160f6402686cf00a2135424385c504560c94208907b100a1d2440a88650a3e24c47f48976882325644ad892727da147a115c51b09ce0a7c02680511152158c11543d9921a24fc4b2878f12fd08ae025804d06921e9c0e0409d8c5a0f64327846b013a08ac8e2440d853e17aa034c0690af9102e5008a9f1542200454d43ff944a29344b38a3487fb1bd41a9857c87e317ac9ca43e9853a15da1d5c29d0ae90bc61d583e523aa2292002c5630abe001214fc04d05e1017e22286cb218d016602c803915b101661fe83ff07e223c42f5801907e229cc361873115ae016454b829f222a0c6482b91eb10b22b0c233864f00be4c3c1f48ac680b3)) (q (ReplayFast.packedGroup 6 0x32041688fb117aa00cc155806b0b06160425284c3193201240f68c9307520e3c3e18743019604f20f6c4bb16fa0f1c0f682db196107be0f7804a83db00cc0a480f7042e1f2c06587a3003a0b940f68c50842f130c64c804900d603dc1d7928483cb05241698c8d03ca438460641e5898205e465641d396fa07740f581e318be32c462882d105aa11ea09ed2d7026315b465340f78b06160425284c319320ebc1c7406d83b6077c636823f196101ae0358c3102622fbc09b8bd5027a03dc640406b80d630341808bef025e4bf45ea406b80d6328409d813517aa3ec45f7406b80d62fbc097915d17a901ae03580ff181901ae155806d00d616142c18581234e10542528c99071e1f2c3c081c518be0b2c6408fb102722f520e7c1cf03a605cc0bb8d050716358a0e9c659071634fa0e7ceef1c36347c0be838b1b01073601c85031d4506fe6b8817d1c1106be7e381ae837b00e445641af94aa0cac19689fd208627a20d0c1e70969066e026829d00a1015e37786f103f213c4163805706b904762b7829c80b704740cd858f0342057411a80390a06007c02d8ebd0bba06ea0d0c3210e0e04740cd858f046a016c281884d037606844208a670c3a0ffa0d0c209112e0c748ab917918521a1208eca65023a068452a41a98b62295208ec11d140e29942c78a3503364b0c00389f1035218ec198831d050a21a41aa41a994ce18544d48841271a45244bc823d0a16148c42a8a250bd22904410865d21d2425c9a88a6083431cdc31b411d807206a49d98a3505ee05742c78757033606841918a551d360c2c74e85270a4629945338a25148226a4a0590e909ce047442a8a611d3236dc40a8499232106a65328a3505ee00e45f28a670c2a163c3ab870b12f208f442a884f144a17c4410874509f6197417f8207050a0c941368687077e06f40e9901314c106869ea874914ca06bc533419b943628d49fc8a1b146a066c4029332833716ec2c78a350eae187c1b883d3117a230440a87d3224a0f9c89a81e501b20ee40d4819b0eee1d342ca81a0835328d41b8861f0fa60f4c1f3844d0afe0fb4330863f14ca12044c58a668343122c1b888bf0276127a0cdc19b042e06a202dc05b0a8105ae4498f5c82c34574905829c822f14a428e8b58820b0d940c0898e80f31a44956403b8a16015436e887a8033068400c873100722b3a00cc039159a01e401d8acb024e2b1c00c8a950712001c5688a710c8a1b144318821066206940824019834201e45668277022e0064538411780762b2c03c8acd024e2b1c297832b0a3e217c7cd9115159d01e65678a2b0e66068201dcacd034200ec54a837f159e171403c82e0814f09dc33e857d05360a64026407986620a3c0d2867c80770dfc5678733145609dc09382bb158e1b0401d8a710652029a01dc2770b8a0734176860500f200ec2bc40a784ee0dfc567864b0b8a174c4e08317040624ec0de891b03220a3c538867d0586024401d811705ea20a201ec89f044a505a003c6d310660bb4368832f05421c1c0039145007a0d6c0f781b10dea4b0403d8673094e074c8ec403d81e205142088605079615c421b400785da0cbc01e8007032a03bc1aa845705da001c38380a70da20a8437a92c1094e4504a144007814e1b4c01e8145031220cc0de82ed0da20a8495a870705563ec44248fc70fbe410c0e981c906260d449558caf190600742a3804d094a20e41d386f50de222ac25385bb000e1e14357830b0a66426420483730ffe089c0df85f304fe29943ca882b0e7a0584385885510ae20843b585ab02d627740588ae6837f10240df866b039d089e9898f2309c23cd20e7c875141506fe1b9859715aa19ac2f98f7b09423d22053c32f0da600f413b8caf053606fa01ec32f05da0d5c01e8605002a1b4c9259042807b089c176832f06ae1b4c383803d002a0de4092403d85da0cbc1ad8833256a089c13086d30da200e41508707258201a4253803d0f0a410c12b81cf01fe4aa428184090c7a029c80a8020807b0bb4197803c84c30a6c0ac422790660bb4197835b0da61b440468149198e1bd435c943304c106c60a481b0820b0a3c819867d0b521eb204ec331050a18cc1c5822280b70e94231809d044e016a00bc01702090c2e00b83408607005c1f842ef802e0eaa16ec01707d101a600b8068858f005c1854005802e001215dc01707a90a7600b829c8443005c1104225802e0892152c0170d190a5e00b886c8527005c2e8416d802e05b2148c0170fcd069600b81a484ef005c2f5426f802e33320d8c017036108fe00b85ae8477005c393420f802e32fa0acc0171721044600b92a68213005c3d44091802e2e3203ec01710f901ee00b8b8a80f3005c5c14077802e20c203ac01716ed017600b8b4e80af005c1484051802e2c4a027c01705dd013600b883e8097005c56e403b802e2172017c01707c1009e00b8fea8043005c017401d802e024200dc755002f005c03b80750042065c025804d0f4e0cc415440178042005c00d8039063d006e00e801b02b2012c03b80750042065c02e40218f4e0084028803b009e009c03b8075003a006c025804d054a01f483781111f9e015a010c051009e009c03b8075003a006c0ac807d004215f41078461017201e2010c04f00a2007400d815900ea008403d84fd01720df49c5810880fb) (ReplayFast.packedGroup 6 0x30c2059c56f25b501b600585830afe01b464e83cb019630c42b880b306ea0f8c9688ca723521422059c06d193a0f2c0658c3102a603c400e81d7076a0ea40598cb119321dfc92e877702863142065c06d006e3272036c00b0b0615fc1d8837507c60f946538b9300e201b4618407181d20222037c173195901b60168bef24ca012a01bc02d17de05bc0b98c0d17764b94656400b806e00b45f787bf0f6e1e040058c3100da0e9c03783b307620ed41d48ca1193a32c464c80cb17aa01c4073804a819700b45f780450b0a160c07a873f02de024c1268bba80e300b45f785850b02053c10783d11902447c62f406d801630c43d9803700cb00b45f7804500d605bc0b88bbb191a096463680db00e2076c1328c5e809705bc5dd400b8096002c6508499008f011c5ea400b8f7e1e0405987bb0eb61ecc01b802d17de0114035800b193a019406580ef01c603a40388c6d17762e4c03681e1249a317c6288215109101960058c9d02a61efc3c080b30f6e1f0c01b802d17de160c2c08065193249842c8838d195a129420b85671f8e150a032c7b30f7e00b45f7804500d616042bf83c1171e075c03880d301be2eec6368369169232c2005c1530f7e1e0405987b70f86202c0168bef0b0215fc07883cb0ae2007403281d7094a16fc2c88cb1193208941e8800a816700b45f7858107660ec41da83a9194232746588c9902a603c420882250017497462f8c8100163142025c0470f661d7c0168bef021a2f52023d17701f23032016c02d01ca30c4016804703563282023c04b005a3e3c5ea8047192601ac1d98499019e1ee43fa84df094a0522025c02d1f1e2f5402580eb1939012e01685570aa202cc6504047981a00b47c78bd50066012c63680f7193a037c0358301217e48f48128c3119023284252855703ce0edc09887fb0ff21dec4058879207e050c0818c99008e31446588c5f033a49e20d5d23d181903de07b8c31005a3e3c0d540f7805a03961808c0c8097012c1e2815f1902039461881450f2e01ec0eb81f51962314407b8ca10206209c3bb814281ef03dc2b88064835703ac5ea4149a04a303207bc149036201ec0eb81f5196203dc628415f83f60792098c06b09c503ae0b18b93181a4b64653404b809630c4072cfb117aa058c5c98c0d194e03ac0af404b81ca3204016813119420f1c11f804b03de32c438081f518a2443407bc0350b0215fc07b821716921f2a098c0ef028a03946408c9d0b0a16040988539003a317c0eb81fd1962040c7f1882482630edc0a2802d0b0616041e483bd19623264081926f104903960a3802d209a3032059c767195900b60598c5f005a051c1648c8d036a324c09881d703be076c6588c6d00ee03bc07281c7186104c67d88bd5006606d4649802d028e02cc62f804702623284155806b0b0a160c2c081c50f061df43c087cd035607dc0e98c6d03ca32741db91670e9e2e4c06580d308922eec9458c9883cb0f1407983a083a700b40d581f7055616142c080b318be07143be8fb117aa00cc0da8c93059232340238131194201ac9768c9d078a1e5c1d08c3101ce071e0ba8bba83570aac2c285810166317c0e2877f0eee06d4649802d028e04c4650857f18a206ac10a81c7076e0eec64e8cb100f607fc63683eb04362e4a0e3c2ab0b0a16040598c5f038a15fc0168fb10f0620b43c08bd5006606d46498147008e01ac3a780cb04de16fc65841b583ca04c465083b30166317c15585850b02033c3df8781038d00b60598c5f0262328415585850b0232040ee81c50efe1ee47d88bd5005a324c0d6c3b3019d00b61558c810166317c0ee85850b0207143bf813119421e0c416810319621ddc0a18c510792167492f802d0701050e2c2857f035904860fe8076820716042bf81eb077616fa059c2cb190204c465082ab00d616042bf80b3196207ac1dd85bf105a1e9417440cf8b0615fc24c837681670b2c64082d505a20aac5be85850afe074c08182d505a22df434b80cf044e02cc63681d303e60b2c640813119420aac0358049075a048464e80df03da324c1b38ec718a200d483c4121879a1e5c61880db03da324c99f83f9194d033e0598c6d03a607cc0988ca100d6160c2c084a50992326402483ad071e1f0c7d88bd500660b049768c31193a0f343cb40b3819e048408f807b193a050c2648491193202cc06980d9177606d45c9414383a60b2c64082d505a20aac5be85850afe040a067c1d30596320416a82d105562df42c2857f019e040e0a1859b1f6231445ea81ad0eee1e7417240cf85aa0b445be86970206033c059822799320f0c1b540cf85aa2df40678c9d01ba02bc61840cf83e60f343cb8c31019e09545dd40b3826232841d6804903a601ac5be85850afe07b464980b318a200d42a9874c83db04c465083ad009201ac2c1857f006e01c43d98377093207967d88bd483a70b2c64081d30d2e0b543788131829204c40f28c5f059632040f581e303ce32c46288c6d079e0f44143884883cb04c40ee81df19021bac65841318262492c6064131855616142c0813118be07143c187cd0b06129426084c3195a326494a8391193a105c20f8bbb027b0764606413185560b2c16882d519020794618813d16fa04c434b80ae826304c40358b7d0b0215fc03282db074e0ba465887e10f4104f60f28c310596)))) (q (q (q (ReplayFast.packedGroup 6 0x3a4c74a87f709320d8400740679d3a1ef4748404b808e08fc142835106a60c540dc87de808f0a2c077804d236500c60c882a5009a1bd2015d137240500060008c210715000668c80471f62384c015806b1ce6012c74080d703b600041a483451d1a3a6c09982b7043a325c13c4001808e00ac0a591ff00963a04023802b00d639cc7518fb11c260afc0ed8d1901ae038c9bc882f082e00040188eb2806f19ac24e40319f62384c01881351d72159c0bf8ebc806300c41db915d1d71000620b8571085e000475c403181ae151c0228031216202c4991817f006e3aca025c047005601ac73980e302964de47d88e13008a3464018834b06a6012c033813303ba45dc011882f00ba0e9c2328ff701b23aca035c25501c6052c9bc8fb11c26011468c80311d02035c036806b1d72159c02c8ebd00e604cc746834902fe3a8a035c0311f62384c071814b26f23a0406b806d1d66151c022813500e60f443c283c31d523ab425782f1082e01aa039ceb31d0202dc75f406d8a8e01142b4857108223af475c8ebf026a12b4438402b808e1ec4015400180023ab2015c0470226011c6108fb1005603f407d808f24f601b40498ea90afa01cc0468115094e4aca049c08f24f63acc730806d1d72155c0238d1901aa3ec4709809311320322049c41708763ab425782f0811f011c7d88758811b1c8c863406fa2ba15f2036d15d008d01ae3a8882e80cf156c72082b71e7d019636780150de101661e783d080970d4c7464047809636fc68c81691d3600d417180e306a20d3c7408e8d008e016475f83cf07920f3475c8ea908123acc24c83e5003101661718d191b7e00d40b48e9b06a23a041a78e8d0272035c02c40478272079c06b801d00ca39ac172821b0f361e843be87910de60a047398667008d01960fc8ebf00b3199c652404b9b7e34640b48e9b006a0b8c096814502a2384c746804501ea012c08d876500b20d440d08e8080b3016417181531d72023461083b7075a3acc756842f040901660c982e280970b8c0a98eb9028a384c04684a5095a12bc75e81871d59011e1e88ebe806b011c6bc80cd0069011e08580a902d23a6c17180e3069e0d140238e8d1d46065c15981451c25011e08580a905560b8c0258eb9008e05a474d8351069e0d147408e8d1d46035c15882b300b239cc70980491fe23ab493c86f48097151c08580a902d23a6c17180330ae2159c7598ebd06a20d3c1a280d91d023a34751866b0272079c0bf8e1322a6130c4b78eac806b0aac08580a902d23a6c1718d790096019475c85671d7a060401a4065821602a40b48e9b0556012c6bc804305c6011c02cc13b0a8e042c05481691d360b8c0198351069e0d140ca81931d023a3475181e726ae0ac49a98ebf1ce61e14754404b9af20b8c8839027068a3a8c0e0818122a61e5c75e81af09823acc2aa8eb8808f1294155811922a6384a01bc5691d7900d61a28ea2805b10cc2b49027040900a609f80dd07ed009e16686990d2248fc16581f11106019c22880291ff9004e32f85bc801b460c1ef400b994e00340058c93078a0fe4928800d0016324c1e28065006e30c41fc92d10cbe03c423e8417008e3284013802d17de00d45ea80f5002601145be85850b0616049398b93009632641c887c50f961d043c9806f177610cc22584d118da016406b80ad04f9012e006842b009632b2032c00d006e30c42b78ca6808f011c0328bbb0016324c00683c516fa00dc10285711861011e00680651776039c0238c99005a2fbc0058c93078a16142c18581082e10cc65684b107221f2c3c0817302fe30c4646815304ca00740e18c5e80cb00340168bef02fa32b42b2803718e230c2023c02d17de00340058c9306c6495c65680470016324c1b1800d24ae32b409e804b805a2fbc006842f008f05f45dd4035a2ba00340058c93194e0fe4679802b22ee0a742804027894a00340058c93005a2fbc25684af195a103464c40138016324c006803317aa00d462880311726004c07683fb0b0222c41e2808f070a009c366401381da0f140a7808f003900360068b93181a011c6188013194246fc0b18bd4801b303402580471862004c650800b192600b45f78b7d01c205c40b99171191a32b4134800d017618d4962404b808e30c4016804b17dd011e0098ca1194e15b41fa4013805a2fbc0328c31002603d4023401380ca30c40658c9d076e00b45f780450b0a160c0498c0d00262eec069855502621fcc3fc873f0f92030c04a845917260f8c938401380ca30c4606800b19264ac465380130a8e057401c816d08061412009cc9d00ca30c40498c0d00d62df41c58b932562105c06c80cb005a2fbc02285850b0601b400980ab07ed01b61db800b192600b45f787e50f9a116403683e324da3262065c033008d024e0328c31005a2fbc25284ad012632b45dd817b181a323493e8ca6812700b45f784ad019632b2037c00b1926024c04a92731725019664e83b7005a2fbc2ab80cf17aa01bc0168bef006601940b78bbb019601ac3fe84e2819f00b45f7816f181a0ff45dd40cb8016324c0168bef094a12bc7da8c9880db160c2c084af071d002e0168bef0b0615fc005806d19420ecc0d6837517aa0f8c0658c9d07ca2e4c9328447177605bc61840cb801601b465081ad17aa033c0a580ca819f329c05980cb806e) (ReplayFast.packedGroup 6 0xba422d81e322f6373469381631d89029e155811f25fe0ba422d81e303ce01ec8bd8f06804f00e4002803505c605740558533098201a40ec83650b6a43f440384cb0472012426684a5004e214c12d83ad023a16640ba80a71a4608c409d80cd023504760af826a823716d42a3875303b60d343314035813600e408d8569099613040028e8d0016000475987ff1d0234646df87d50d02079c01a8778823705740038300814f31146e4847306bd028e01c89b91f8e26ec0518731136d028e08d89b31f8e26ec0518649135a119c32289b5051e171433e40a380723f1c4dd811b136626e408e89b127b627ac051847708f2069400d832506060c4c1b7896281474f6c4f5811b136609dc0658235135604744d880a7019226bc2dd84db0145047608d81271365046e01c89b90e663f1c4dd41139eba36440be8e3a80df0584905806e81fb0d8407e411182c201ba086d33b1e85042e866937c82134e648ce81d1073100861ca802080830c740204103a04a02d2020c2dd0016010207ec45d24d503ee0b9888081ef38c476881731e8103d60bf846e81df0c0491e82dc81db0f34078801c81d73af475c85491d650396026857681c30bb485f403b813e151c0ae930302b603fc08380e1097e002c883882f01c60cc4106865d23a21cb4072805500761b6426940e59f0a15547bf40e18a8e0fd206dc09b00d902fe27382dc8173056433e4027828e009a050c513207a44c47c6409b82a20042049c0390125024632f8482810f0edc94f852d1651016e5b4805b16e9015e0df817f0302356a01ecd7902fa384a012cdb31cfe126473d401186920d3c0128011255602641ec40378ad24b6a012c01101d221dc1798039004a0894137839f006e0e2c04b926522e21bec06d80050c3100de005834904d60044074802505e601f41a7800b03460bb42e591c6804b0044179807d001600941a78349033e00dc4248ff3007a0bb4319403d87164994349837a806f09ac974826c804b002c008803705e60d241a78877004a015c0748769007200f41f1807d074e151c74b8e691cee0784015845e80af00440748349069e002c8aa926501724b4c04d8270807b1e1c885402580fa03a40058109078a4554932916d0172009401e91d3048900f61d181b6806f004443b834f001600dc33e9397012245540fb93a8806f004443b800b007a03a41a7834903fe0894149826f073e10b401b856327de45c4830403781d21864070802522aa06dc9d4401185e60bb41a780572032002c1a480e5014200442d080bf007202cc18a9033006d015e1a4800b02ba0834043801100ae09aa043c08705050046005834901c6004407591d1041a0572075c0e3032e09dc005834901ca3f1c01c9019017e0c5405980379cee3a4401b8e968023038c0cb800b069203947e380391092015c18a815d017e158c73b8d111cd23a44008821b0c4d02861a4800b0f5a474c02b80e3003a028438a92b107260752050c00b0692474c071819704ee00e407287ad00ae0c542fd85f51f8e02fc059856301da20bc05082a501d503b60cb827700ae0d24005844115da03ae4598e9081cb081c12485f9044502fe05f8207050a03ac1a4863301c6065c00e84ef01da090c2db80e504d903b604b917125d2211c1c9937e81d747b43c540bf80724064023405780160d248e181d5041a406432a92b101c60e4c00e4041817e082402b804101d2496c9388331238601b48f085d500350106020830c80e30cc403640578fbe02fc074820900ae1bac00d8349078e456c462925a80af1a8434c84d7017e03a4104870700e203ac27384ef0ae2015c1c5925b084a098c75e40eb8a5602fa038c071017f090c8cf82091fe61c3c19880be81cb3fcc0ce84231f9616cc86c40e1a656044206ec21302c9036e30586010522110206cd2fd021e020206ac15d063a4aaa067c0450a49032e01c829481930a742be40c3844215e203ac07509a902c600382ed00720cd4058801f066a0cca05dc0bb01a234aa05dcd8901ae33b205bc0b71ece152c7b240b78aaa153c7b540b1864601b2014c557005102162b08084815b21ac74b40ab8db616d204ac0011af1024e1858502811f15a43da408d8ad60472036c35500160d5a035c2971155002e147800a801f1ccc4f8400b86960d4c005905b011a1ae4036815327b9002e005800f01de0d4c1a58039011e01aa039c84314c901ae0cb81452232012e19b89ec8017002c0a5806c80170d4c04783510fbe00e4077800f032e051496b8285051e01cc025835106a60d2c7e3831500163cf4648850d1ea638dc03582b9055e3c347fc809305d6080c3ce82f90eba1eac086849b21f1024e4fe8a050e66281a046c6cb011a0972047c1b90d321a84046c23f0ddd01ce0078351051e01cc19e832d064206a2039cfc7065a0c9c503404b80960514036c00f0fdd01ae142884880970d2c1a9835100d6012c01c800f01de4b5c127835106a60d2c03681b9061101b6142831480d737646f182b31b51012e445804b1ba20adc6d5404b85660ac46d24047862a3a6a008ce910e3e3a72007c0392416012c077828b0326011c03d8121047e16ec147835106a60d2c00785371142422c82d833d061605746f38011072e102a007c00f1bce28d451987311461003e185819315da06e43ef815d1d3a3a1c74b8db71d32)) (q (ReplayFast.packedGroup 6 0x1b3c06680cf214a01cc27380c926821bd407982a50285033e12c815e819b0d1c367828f0686002c7d880cd019e139c06482dd0286132c12940cf87ea1e2a066c0cd065e0572066c0ff0d9e0a3c19c800b049601cc05f812b04a5028e14283310245028605080d30e6a033a050c7310e6e2d3204ac11700d901f67e3807280d346849d24065802a0d3c81391071fda0192025c06906560cb402580b113d101a6195839d0e660cb4034804b8e32012c00380cc80d30cb405883330262028c203862d00d2028408d4079826a01e41fa8095204e441c3cb90191d3603ac08f407980fa04d40a2819701c6409c883879700f2130c2218fc7037501f609a9027220e051403e8fb1012a0fd40b5413587ea000401e4095868a0fd404a8ebd03023a8a015c02b1f62026c1a2846d0ade038c044816502a605fc7078e051c2204d4701415388da15bc071808902a50596236856f01c6022475d8eb51d0604d474741539d3e39e475081351d1100ae0a98fb102ca019c11983491d0e15bc071808922ee008c9408e9900563a5a0b2c1531f6211b41194153a4160c4c1c5815307fa18c20a9d20b027f457414e83f4826b1d44015c1e7105e105c015883c822f037c1ad41138d320d6c0dc806500f1038634980650705037e7e3834d0686002c5b68072819b037c39a87330199037e40980e0817303fc8a740af802a01e2045c117027d01ae03589a90e66267a03cc03522b101c608f81270e6a0472037ce07056e39c201ac035017209dc2b6807109ce01bc2b385710136047403c821f1efe3d446fe8f5d01be04e41a280b51eda085424e82ab04e901e60a3833f0fb60d148a9808b022500d605c827700e2139c2b3856d0016026c79b8035043e0cfc365915300161bbc08e8f27068a051c03c849d1e5100d6005856d09ce159c79b809b1e4602e40ca827720ce00d436f86e51e2a02bc71582b713da0cfc10f40b9832a01342b6807109ce419c2b8800b0136199401a86df0dca07e405780b902ba3a0205cc66b1c923c4479081991e9101c6273800700e20d142b3856d0ae2002c04d9153026a3db47a880b90cfa1b1c4f682b31c9902e62b6856702a6002c2b8819500e202e437286df04e504d62b3856d02a6002c2b8819500e20d1405c8307125e04d41e783d123a104d633e8665043d02e64978ebd01721ad410f4071813601c2010c0c7004101ce039813482c701b404d8358818b0a34062808282c30b1c16e415f918639520a8c0e30c4101ce03987370e6a18da01ec03d1d79053e730880f1d7905260ae8e54828f196c98341438dea1bc41e69004825342fc9de90bc824b1c1c29985dc8203049409487d7020207248b4413f96d2144c5b9406f80de06547d6406fa5ae23a403740978df6102404b92a2827b30940b2413b8bf21834122407f82fa01fa01cc039161901ce01c8072808f00e4023404b8072012a09ac0390d1d04ce01c8250826300e42eb412d80721152093c03917c9048e01c8314824300e419b411f80721c5a08ec0392215046e01c8a8481fb00e45ad40e98072294a070c0391569034e01c8b4a819f00e45aa40cd80722af205ac039064502a601c89ee814f00e4525406b8072269a034c03914ed016601c863c80933a440bc8e54806b054c02c4011800a139c36780bf0326065404d90310c4201ac37a83c30246173485c400d853e02d2002c0390a660014024808b0072012400580690ad2001435a803900d2001400680cf009206540058193024e159c2b48533094a151c08a809b115200c40e080111fea0d1401a910b1bcd022e9588000809300e4002806900020122034c4e700220572024c039001a001422740278002113a008c039000a00341989317002201a405480b480230cc410686d30016065404d88a90dea06e493c91d1062100367d8803909961304002800d1d5a3ddc6f984b901fe00cc09d823921f6453c04d856905561ffc6cc8f471eea002c069868120f23cba006c039098214cc00280490116029c006857d1d663dec6fa814509720c041d680330276002c6a482ab1e62004406690791e91003601c85330982022c0538027000a15a407082e31d7236fc514800d09323aa2070c0390ad2009c26084cd098e0014403815d202a12e42da83050156129c0708a290dea49dc0ba8230814f00e400280a70ad202a46bc84b906c902a69728000814f15f475992b11b35022e01c8027011613042998005089a106c2be800b014e1ad433592b11b15029e01381271491022e01c85350a662c245858731024e2c1a013c0390996130429980050a8e009c8b884b9011615a40a280e90016029c75c8d791d5a36fc7598e810d6a00cc09d8c3503ae07a403b8ebe814f00e4045800b0ad2009c25c853322e2132c2608005094a151c75c8d791d5a3acc35a8ea9075a034c20d80fc811700e40028533004e45c426587ff097202a4260850b094a151c034844d1cc23ae47568dbf031606341d68033001a3aa424c83610ea647248e583d3207a187c80140359d7235e46df8eb31d1a3a040a080d30066079c43040278072132c26084cd098e14d47cb80050a16151c01a806904720b8c2da815d260610fc0558027106e069c35782e3094a214c1d684e30ff61fcc3d187c3014e4134045811b05620ab415a825b03aa16941c78583091e43141eb411ba5fe) (ReplayFast.packedGroup 6 0x4c833838b029d007e00f830b20ce004c2858011016a08bc1208fc70046142c00880b50316007c185850b002202d400982370d69008e2468431014d007e2858011002602d4120822f0046007c38281470e4a123200fc0130a16004405a822f046e09040398fc7003e0492011c50b002202d40c5850b002202d4009823707ea1ad2009c00300460b8c009800300460b8c39083f50a160b8c04680bf1f8e030c0994027832e00e2009c30b0025008e00180231f62009a012d15d05b9008e001813e8027000c0de4011800601c472a8047000601c40c7801105ae004c06e830b013a03a2009cc110715004600180711f6208cc0af88bb00b601ec8578c111cee008c1c5806324f602b433580cc8007002c03880250026004404d8003008605f47438e771c0e079c0688fb1028a36dc059803302723a5c20e854f0cd62ca41db803d1d31000e0388025000635ba012c01300060044016809b016a0d1400580af00ae3ec40a280b3004a35dc6b6866b0239009602181811d1239e475080b71b723a7c0f380d1028200cc33580868027000c008802d013606240388e8f1d3a35ec05a8043042a002c05784711d063aec0bd81e701a2385413c8fb1028a1e4c6e080b3006611ac75a4003800600440718089005a026c038801f0dea055c06980eb028a054400980671d323a747438e0704ca152c256878900de058453f4013816a0d140c840038022038c044802d013601c402780031d3a02d4009800b0401000e0018011005a01c403c856f00160d1401b40038022026c0718089009e01b405a80130016000c73c866b1d3d004e059808d01220fbc00940038022026c0718089009e00b4005802b00da02d41c5871f02fe01f400581470dea038c2a3856f03260a940018025088a0f2403b810109b2383a012c065004a20d400c86fb007d01963358e8b1b763ac47538d1503ce04e424c83b301ae24f4272404f8d26033a008c00100220d14023c0711d3500f6016803500f1004604d806d015e00b4023803d013606e437a802d028a01e42b9819508220f34027801122a5011e005809b00da4e9c05a402d808e02d41a2800b028e029c9d3802d06160002023c02d00e215a4005803702c900b604d8fc7005a02d41a280af01c203b402380e3195e02c421d88a90179011e10383451f8e002c9d3865500ca150a016d027220e026c038802d008e023c474816d0f2e10cc0428e911c0e05ec6b740859f8e0cd44548121014204647034047805a002c03880379cee19ac74b402d805a3f1c00f80ed01e61aec023402da20e3f1c038801f01da026c036810b204e002c0a1811f005a23a401b82df0f2e39dc0a58e9b01763a6433c80851172097c03740ed8016081c07f812480e30c4c091807101fe007c0c581530216081c24640b19f8e029e2a080050a8901c605880a70626016c17a8fc7024e01c4294813d061604543c540b181623f1c03840b19f8e02c2053c823014d02c6058812701da15bc398800b040214a405340ed81360c4c01a86f50162064c0ca800b024615cc076841103f204ec969824307164e6a058c00b061615a435a409d94863f1c04e8733013a12cc4fe409d813a1cdc52a409d940e049c52a8513013a0c9c05889f0824b05bc2a040718cbe01c2032c65f00c901f632f807c8083049402040cb819601020cecb6d008102c6058804080e7197c0394199880e01020cbc27b008106461998040831b40b4020418b8c8e0102047c65f011d061e3148040830b128c020412d8cbe04b20bac24700810186030804082e30a3c020416f884e01020b6c65f0fd105ae301804082d310b4020416787b601020b2c27700810566207804082af05640204153a27a01020a6c2350081050e8198040826b499c0204131a56e0102095cf870081007e00f8040823f1be4020411da0c6010208dc5c90081045e2e380408217194402040ff8c5e0102079c62d008103ae2ed804081a7176402040598cbe0162066c67d00810326150938e80c71b9c03140618e0a018203fc17f00fd02767e182fd0bca3f12027c6d1009e0b62045c2bd02cd017e185805e80c71b840a640618c5a0b12020ca310a2a034c045809d13da01847e38041043e299428886b31492018c26d80cd01920b742a2846108d2119400d805b0626099c50b40cd8312033204eca491f8e29940308489000e04740858a0280c328f4020ca4900c2122c9be880920ae29240308041000e04747ee406181d6299202dc35d00f601b2020ca490a2227b40758041266e149c404874920ae219488e938d222a277c55f8707013901062458511011627b407586b3144214cc02080612236445c02d40418a22022c075806109ce016c0208529271a2692075d08d0117022c5ac83f50916419c5ac80eb013a2aca075c5110632042c7e38b72813b4ad418e809c811714444ec8b59271a3f1c04540d38e661442067c69b0de1033629781850ee61dc42f483dc809b0bd40fd807b00160a34856805d00a2013434c86a1079a1bb2051c221026501ee1a1800b014601ec06780cd00f63ec41a1800b051a0a2c026829d0f150336147833900e501ee06680a306720d0c005825900f6034c29f849281a70334069407b819a01ec069c335204901ee0058347214a01ec27884ef00b901ee37a815700f60322066c0a3051e0ce41a183470016))) (q (q (ReplayFast.packedGroup 5 0xfc011803100820004014832500223e3c009403186160014020832500d20c9449780a700220314219803080830c94015c035262e00aa01fc32502c500f652a832d13d100e6383898f053a02343f580cb05b62f1c277805d1e7500de49780011f564204185854505c610cc088402f800e24bc01b40158cba1b3c06f80150106029405c843b00e90086106892f0e0e00047d5821120320c44053853f01be1a6435086ab054e1974041802f0826008400a84e90716031c21d881f01160424095812d05c500de31b832d015100763c284a907a2025c2e1805900390046192801080530c9484084b9002300444978083014e00a2018c35b05e60142015c331000e08340c9800b0136065437a81b900620c4425491d08037006c0404017805643f40158569002e00dc44d8fd2806f15a40158017100e018c02d402b800a4b942b4830b007e040a00bc07b21fa4b942b2830b0b6a19dc0a680170c261bd433392a12671005e18585b5264200ac33b83f3100e100411480050132440c931843906da005c228805a805b38fc0b98ee880333d340868018803b046c08b801c804f004401b4025815e036a000c0250016013c0b280010402023475e4001809e00940138061007205940058001011a00b4335880d1d3d00b673c817f1c05009e0308025000600fc1068032804b01240128705005a013a012c003004a0cc41054025804e0094027402780060e2c0278027011a0b8a013c057009e009c17784c3066200f2013c057071608b402784d700f60b8c39085930e36010401340578006083402b80618662000a02bc22d01920c42027c07907ea0126000814e808f414c0b44043826e04bc70d403f800e000a01ec2fb228d0046008807f1ac605dc70d403980ae0a2201bc0290cb100ce18093bd21f500ae104800280531f1c25e4023863a000a00fc0e70475004e0828d4080070574001401180fe05e40c08d5c8007008c00183f5008d000e01183f50006004c05a82370d6a0042001c0230026055400080030026007c0118155029d00460118003003e004c0b8801102aa011c05a822f005249940a7402982aa01841fd816703763af2008c003019a0044014805a8023008c001801f0dd6143c04e80fd002200a60c580b48023000c00f807100223a5c0a483871d32148c29383e30051008e001802300560a74046803700661bac0664033806e008c04680330f0d00de001802b00e20d3403d8049002100ce015802300061bac14e402b8006007c011802b0e0a00b605f80a3184900ae001802300b602d4046818b0006008c02d80b5002608dc046838b003e0a8c1ad829d059e1e1a011c003003e) (ReplayFast.packedGroup 4 0x1194072828b0035003e0158001000e0c2c0778005125e1c1c16e8027237e0e2c0e580bf01450006007801106160002008c0051d45003e0e68005800e003c146828b001600bc1068325002204a401480950026005400280008023003c146828b001600bc19280110026005400082a9000a00da00ac00b002a005c0cd401580160392009c00b04410046007801502e1003e10683250022004c019800f25fa4de423680f10a4205aa007c03f002602bc04d8011220e0c94106800f003206340cc81310676061a00cc011002b24bc039400f801e0834192803f0026026c0898311015e1bd4008892f0e0e0054958842900e6061200ac011125e0062007c20d064a00fc009809b02260c440578011125e003c00a801980e605aa00ac09b125e08340198def00aa0fd401d82e71455003e01f802300260834192809b02260c449558011015e4b040c48313005e24bc285805f0812006402580730432042c0b58135018208ac427876f030600f4159800e80270044009892f0a8200fc0088013064a24bc29f9317002a0082014d0252295004e01f80010022008c1068325012a036409480272102004c07a898e80270044106892f0e0e01cc08581750d7500460178041044200fc01180310082000401483050022027c05c815b020e03e407a80388023)) (q (ReplayFast.packedGroup 3 0x364383838b002a004c00280530156024c0e781cb01f6002470d8dc5008a010c00b80f703ce12d480d401785ea19ac333802d003e23e200ac00f0026000400380050e0e067485f810f06b20054023838b02b21aec05540158626003601380930019004e00780df00020014142820d25be455c2ef4011a17e0202007c011001e0004003892f0e0e08340098023002e005400c8193006a065404d91d10dea029c98b8083003a108200cc011125e006406280a680330004009800f002a008c00292a901b2350200ac28b051a0052009c163001e013403640118002001c015801101de009a008c02b001e00042bc81d901ce) (ReplayFast.packedGroup 1 0x306624c5c00080070136003c0058005125e009403686f5004603540d983f5114601aa003c01306b2004c000800700220c4c00680010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26804 : (runProg 6 (evenMask 217) (s26804,get4 s26804 0) p26804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h26 h46 h64 h78 h79 h87 h90 h96 h106 h109 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26804 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5335 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1966,(R Z6234 u13 13),Z1966,Z1966⟩,⟨(R u117 Z2743 117),(R Z7173 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4157 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),Z5476,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2080,Z6493,Z2080,Z2080⟩,⟨(R u57 Z2917 57),(R (R Z7339 u13 13) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4496,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u13 13),Z5724,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6748 u13 13),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7483 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4702,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1762 u106 106),Z5954,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6937,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,(R Z7838 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1097,(R (R Z5369 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1998,(R (R Z6280 u13 13) u46 46),Z1998,Z1998⟩,⟨(R u53 Z2760 53),Z7200,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4266 u26 26) u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1274 121),(R (R Z5543 u106 106) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z6549,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7365 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z535,(R Z4556 u106 106),Z535,Z535⟩,⟨(R u96 Z1541 96),(R Z5754 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2413,Z6785,Z2413,Z2413⟩,⟨Z3237,(R Z7619 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5082 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨Z2608,(R Z7037 u13 13),Z2608,Z2608⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨Z1122,(R (R Z5389 u26 26) u90 90),Z1122,Z1122⟩,⟨Z2024,Z6330,Z2024,Z2024⟩,⟨(R u53 Z2807 53),(R Z7261 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R (R Z4311 u26 26) u90 90),Z281,Z281⟩,⟨Z1363,Z5586,Z1363,Z1363⟩,⟨Z2222,Z6606,Z2222,Z2222⟩,⟨(R u57 Z3011 57),(R Z7395 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4592 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1633 96),(R Z5789 u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6854,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3319,Z7702,Z3319,Z3319⟩⟩,⟨⟨(R Z938 u23 23),(R Z5128 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1853 68),Z6078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2694 124),(R Z7065 u13 13),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3883,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u87 Z1167 87),(R (R Z5411 u26 26) u90 90),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2058,Z6410,Z2058,Z2058⟩,⟨Z2865,(R (R Z7303 u13 13) u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z361 68),Z4400,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1393,Z5692,Z1393,Z1393⟩,⟨(R Z2266 u60 60),(R Z6676 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3087 124),Z7450,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4641 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5826 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6907,Z2482,Z2482⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5313 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z6158,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z7125,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R (R Z5352 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1970,(R Z6246 u13 13),Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R Z7179 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4167,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1212 87),Z5492,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u57 Z2086 57),(R Z6518 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),(R Z7344 u13 13),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,Z4509,Z436,Z436⟩,⟨Z1495,(R Z5730 u109 109),Z1495,Z1495⟩,⟨(R (R Z2400 u78 78) u106 106),Z6761,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3158,(R Z7518 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨Z1782,Z5970,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6972,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R (R (R (R Z5374 u26 26) u90 90) u106 106) u109 109),Z1103,Z1103⟩,⟨Z2007,Z6294,Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z7224,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z228,(R (R (R Z4282 u26 26) u90 90) u109 109),Z228,Z228⟩,⟨(R Z1282 u90 90),Z5555,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2193,(R Z6554 u46 46),Z2193,Z2193⟩,⟨(R u121 Z2943 121),(R (R Z7373 u13 13) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4564 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1566,(R (R Z5761 u106 106) u109 109),Z1566,Z1566⟩,⟨(R u15 Z2417 15),(R Z6814 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3259 u128 128),(R Z7656 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5087 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1822 4),Z6030,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z7043,Z2634,Z2634⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R (R (R Z5393 u26 26) u90 90) u109 109),Z1126,Z1126⟩,⟨Z2028,Z6340,Z2028,Z2028⟩,⟨(R u53 Z2820 53),(R Z7279 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4329 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1373,(R Z5666 u106 106),Z1373,Z1373⟩,⟨Z2230,Z6618,Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R Z7419 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z5796,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2459,(R Z6870 u46 46),Z2459,Z2459⟩,⟨Z3337,(R Z7719 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u87 Z948 87),Z5147,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1860 68),Z6090,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,(R Z7078 u46 46),Z2699,Z2699⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3889,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1175 87),(R Z5421 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2065,(R Z6434 u46 46),Z2065,Z2065⟩,⟨Z2878,(R Z7310 u13 13),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),Z4470,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5707,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2275,(R Z6694 u46 46),Z2275,Z2275⟩,⟨(R u124 Z3094 124),Z7455,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u14 Z669 14),Z4652,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u65 Z1698 65),(R Z5834 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6915,Z2489,Z2489⟩,⟨Z3451,(R Z7787 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5320 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1946 u46 46),Z6182,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2728 53),Z7134,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R (R Z5356 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z6256 u13 13),Z1974,Z1974⟩,⟨(R u117 Z2752 117),(R Z7183 u13 13),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4184,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),Z5501,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),Z6535,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7353 u13 13),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4520,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1499,Z5737,Z1499,Z1499⟩,⟨Z2404,(R Z6769 u13 13),Z2404,Z2404⟩,⟨(R Z3205 u128 128),(R Z7553 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u14 Z773 14),Z4732,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨Z2576,(R Z6997 u46 46),Z2576,Z2576⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1113,Z1113⟩,⟨Z2011,Z6309,Z2011,Z2011⟩,⟨(R u117 Z2784 117),Z7239,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4293 u26 26) u90 90),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1346,Z5566,Z1346,Z1346⟩,⟨Z2207,Z6561,Z2207,Z2207⟩,⟨(R u57 Z2951 57),(R Z7383 u13 13),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4572 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5768 u106 106),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u15 Z2421 15),(R Z6835 u46 46),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 Z3266 64),(R Z7674 u46 46),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z903,Z5093,Z903,Z903⟩,⟨(R u4 Z1831 4),Z6042,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z7053 u13 13),Z2658,Z2658⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1158 87),(R (R Z5399 u26 26) u90 90),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2033,Z6361,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7294 u13 13),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4356,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1381,(R Z5671 u106 106),Z1381,Z1381⟩,⟨Z2237,(R Z6638 u46 46),Z2237,Z2237⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7435,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4620,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1646 96),Z5812,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2463,(R Z6879 u46 46),Z2463,Z2463⟩,⟨Z3353,(R Z7727 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u87 Z956 87),(R Z5155 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1874 53),Z6122,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2704,Z7098,Z2704,Z2704⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4126 u26 26) u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1179 87),(R Z5444 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2070,Z6462,Z2070,Z2070⟩,⟨Z2901,(R Z7322 u13 13),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z378 68),Z4480,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u124 Z1430 124),(R Z5713 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2287 124),Z6728,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7459,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4668,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1729,Z5848,Z1729,Z1729⟩,⟨Z2498,(R Z6923 u13 13),Z2498,Z2498⟩,⟨Z3462,(R Z7812 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5326 u26 26) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,Z6194,Z1952,Z1952⟩,⟨(R u53 Z2735 53),(R Z7148 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,(R (R Z5361 u26 26) u90 90),Z1087,Z1087⟩,⟨Z1982,(R Z6266 u13 13),Z1982,Z1982⟩,⟨(R u53 Z2756 53),Z7192,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4257 u26 26) u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),Z5528,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2151,Z6541,Z2151,Z2151⟩,⟨(R u121 Z2934 121),(R Z7357 u13 13),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4540,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1510 14),Z5745,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u15 Z2408 15),(R (R Z6775 u13 13) u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3211,(R Z7584 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5078 u26 26) u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5998,Z1805,Z1805⟩,⟨Z2598,(R Z7018 u46 46),Z2598,Z2598⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,(R (R Z5383 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2020,Z6318,Z2020,Z2020⟩,⟨(R u117 Z2788 117),Z7251,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4306 u26 26) u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1351,Z5573,Z1351,Z1351⟩,⟨Z2217,Z6582,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7388 u13 13) u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4585 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5778 u106 106),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2444,(R Z6844 u46 46),Z2444,Z2444⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z7683 u46 46),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R Z915 u90 90),Z5100,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1837 4),Z6058,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,(R Z7059 u13 13),Z2665,Z2665⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3879,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1163 87),(R (R Z5406 u26 26) u90 90),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2052,Z6378,Z2052,Z2052⟩,⟨(R u117 Z2846 117),(R Z7299 u13 13),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4382 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1389,Z5678,Z1389,Z1389⟩,⟨Z2241,(R Z6660 u46 46),Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z7444,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4628 u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5819 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 Z2473 64),Z6898,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3373,Z7745,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z973 4),Z5174,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z6132,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2709 124),Z7118,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4146,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5462,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2076,(R Z6478 u46 46),Z2076,Z2076⟩,⟨Z2908,(R Z7334 u13 13),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4486,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,Z5719,Z1469,Z1469⟩,⟨(R (R Z2319 u13 13) u46 46),Z6739,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3105,(R Z7475 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z715 15),Z4686,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1744,Z5864,Z1744,Z1744⟩,⟨(R Z2504 u128 128),(R (R Z6928 u13 13) u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3491,(R Z7827 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5331 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z6214,Z1961,Z1961⟩,⟨(R u117 Z2739 117),(R Z7163 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1032 53),(R (R Z5336 u26 26) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1967,(R Z6236 u13 13),Z1967,Z1967⟩,⟨(R u117 Z2744 117),(R Z7176 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4158 u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1209 87),Z5479,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2081,Z6494,Z2081,Z2081⟩,⟨(R u57 Z2918 57),(R Z7340 u13 13),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4497,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,(R Z5725 u109 109),Z1476,Z1476⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6754,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7484 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),Z4704,(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨(R Z1763 u106 106),Z5958,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3506,Z7840,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3791,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z5371 u26 26) u90 90),Z1100,Z1100⟩,⟨Z2001,(R Z6282 u13 13),Z2001,Z2001⟩,⟨(R u53 Z2761 53),Z7212,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4273 u26 26) u90 90) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),(R Z5544 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),Z6550,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2939 121),(R (R Z7366 u13 13) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4557 u106 106) u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5757 u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u15 Z2414 15),(R Z6789 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3256,(R Z7639 u46 46),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5083 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z6014 u46 46),Z1816,Z1816⟩,⟨Z2611,Z7038,Z2611,Z2611⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3840,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1123,Z1123⟩,⟨Z2025,(R Z6334 u46 46),Z2025,Z2025⟩,⟨(R u53 Z2808 53),Z7262,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4312 u26 26) u90 90),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1367,Z5654,Z1367,Z1367⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z7402,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4596,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1634 96),(R Z5792 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2452 u79 79),Z6857,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3327,(R Z7708 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R Z940 u23 23),Z5134,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1854 68),Z6082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2695,Z7071,Z2695,Z2695⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3884,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u87 Z1169 87),(R (R Z5413 u26 26) u90 90),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2059,Z6418,Z2059,Z2059⟩,⟨Z2869,(R Z7304 u13 13),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,Z5693,Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6678,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3088 124),Z7451,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4642 u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1689 65),(R Z5827 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6908,Z2484,Z2484⟩,⟨Z3424,Z7779,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5315 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z7128,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1971,(R Z6248 u13 13),Z1971,Z1971⟩,⟨(R u117 Z2749 117),(R Z7180 u13 13),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4174,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5493,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u57 Z2089 57),(R Z6520 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R Z7347 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨Z1496,(R Z5731 u109 109),Z1496,Z1496⟩,⟨Z2401,(R Z6764 u13 13),Z2401,Z2401⟩,⟨(R Z3183 u46 46),Z7519,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4719,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1787,Z5974,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6978 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1105,Z1105⟩,⟨Z2008,Z6298,Z2008,Z2008⟩,⟨(R u117 Z2781 117),(R Z7234 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4286 u26 26) u90 90),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨Z2194,(R Z6556 u46 46),Z2194,Z2194⟩,⟨(R u121 Z2944 121),(R Z7374 u13 13),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4565 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u15 Z1569 15),(R (R Z5762 u106 106) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2418,Z6819,Z2418,Z2418⟩,⟨(R Z3260 u128 128),Z7661,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z887,Z5090,Z887,Z887⟩,⟨(R u4 Z1825 4),Z6034,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z7044,Z2635,Z2635⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1127,Z1127⟩,⟨Z2029,Z6342,Z2029,Z2029⟩,⟨(R u117 Z2833 117),Z7280,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨Z1375,(R Z5667 u106 106),Z1375,Z1375⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7425,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4605,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),Z5800,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2460 64),Z6871,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3341,Z7720,Z3341,Z3341⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z5149 u106 106) u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1862 68),Z6094,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2700 124),Z7079,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3890,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1176 87),Z5424,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2066,Z6450,Z2066,Z2066⟩,⟨(R u64 Z2879 64),(R (R Z7316 u13 13) u46 46),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4472,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5708 u106 106),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R u124 Z2276 124),(R Z6715 u13 13),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3098 124),Z7456,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),Z4656,(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5837 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R Z6917 u13 13),Z2491,Z2491⟩,⟨Z3456,Z7788,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5321 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u46 46),Z6186,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2729 53),(R Z7141 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z5357 u26 26) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z6258 u13 13),Z1975,Z1975⟩,⟨Z2753,(R (R Z7184 u13 13) u46 46),Z2753,Z2753⟩⟩,⟨⟨Z175,Z4187,Z175,Z175⟩,⟨(R u96 Z1222 96),Z5508,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z6537,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R Z7354 u13 13),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4524 u109 109),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1500,Z5738,Z1500,Z1500⟩,⟨(R u15 Z2405 15),(R Z6770 u13 13),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3206 u128 128),(R Z7561 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5073 u26 26) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1797,Z5989,Z1797,Z1797⟩,⟨Z2581,Z6998,Z2581,Z2581⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1114,Z1114⟩,⟨Z2012,Z6310,Z2012,Z2012⟩,⟨(R u117 Z2785 117),(R Z7244 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,(R (R Z4297 u26 26) u90 90),Z251,Z251⟩,⟨Z1347,Z5568,Z1347,Z1347⟩,⟨Z2210,Z6562,Z2210,Z2210⟩,⟨(R u57 Z2952 57),(R (R Z7384 u13 13) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4573 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1583 96),(R Z5772 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2432,Z6836,Z2432,Z2432⟩,⟨(R u64 Z3267 64),Z7675,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z911 u90 90),Z5095,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),Z6046,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,(R Z7056 u13 13),Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3876,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u87 Z1160 87),(R (R Z5401 u26 26) u90 90),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2038,Z6370,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R Z7295 u13 13),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4364,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1384,Z5673,Z1384,Z1384⟩,⟨Z2238,Z6642,Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z7439,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4624 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),Z5813,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2464 64),(R Z6885 u13 13),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3355,Z7736,Z3355,Z3355⟩⟩,⟨⟨(R u87 Z961 87),(R Z5156 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1879 53),Z6126,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2705,(R Z7103 u46 46),Z2705,Z2705⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4131,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1180 87),Z5445,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2071,Z6466,Z2071,Z2071⟩,⟨Z2904,(R (R Z7328 u13 13) u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),(R Z4481 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5715 u106 106),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R Z2290 u106 106),(R Z6732 u13 13),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3102 124),(R Z7464 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u15 Z712 15),Z4672,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1734,Z5849,Z1734,Z1734⟩,⟨(R Z2501 u128 128),(R Z6924 u13 13),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3467,(R Z7813 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5328 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u53 Z2736 53),(R Z7154 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5362 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1984,(R Z6270 u13 13),Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z7193,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4258 u26 26) u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),(R Z5532 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2152,Z6542,Z2152,Z2152⟩,⟨(R u121 Z2935 121),(R (R Z7358 u13 13) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z517,Z4546,Z517,Z517⟩,⟨(R u14 Z1520 14),Z5749,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2409,(R Z6776 u13 13),Z2409,Z2409⟩,⟨(R u64 Z3216 64),Z7588,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5079 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z6000,Z1808,Z1808⟩,⟨Z2601,(R Z7023 u46 46),Z2601,Z2601⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R (R Z5384 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2021,Z6322,Z2021,Z2021⟩,⟨(R u117 Z2789 117),(R Z7253 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,(R (R Z4308 u26 26) u90 90),Z277,Z277⟩,⟨Z1352,Z5575,Z1352,Z1352⟩,⟨Z2219,(R Z6586 u46 46),Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z7389 u13 13),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4586 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u87 Z1590 87),(R Z5781 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2448 u109 109),Z6845,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u64 (R (R Z3286 u32 32) u60 60) 64),Z7685,(R u64 (R (R Z3286 u32 32) u60 60) 64),(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩⟩,⟨⟨(R Z916 u90 90),Z5101,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1838 4),Z6061,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R Z7062 u13 13),Z2666,Z2666⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1164 87),(R (R Z5407 u26 26) u90 90),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2054,(R Z6386 u46 46),Z2054,Z2054⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7300 u13 13),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4388,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1390,Z5679,Z1390,Z1390⟩,⟨Z2242,Z6662,Z2242,Z2242⟩,⟨(R u121 Z3040 121),Z7445,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4632 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5821 u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2474 64),(R Z6901 u13 13),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3375,(R Z7759 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z976 4),Z5179,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z6134,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2710 124),Z7119,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4149 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5471 u106 106),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2077,(R Z6480 u46 46),Z2077,Z2077⟩,⟨(R Z2909 u128 128),(R Z7335 u13 13),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4488,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u13 13),Z5720,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6740,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7476,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4688,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1750,Z5871,Z1750,Z1750⟩,⟨(R Z2505 u128 128),(R Z6929 u13 13),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3495,(R Z7833 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R Z6218 u46 46),Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z7164,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1041 53),(R (R Z5338 u26 26) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R Z6238 u13 13),Z1968,Z1968⟩,⟨(R u117 Z2745 117),(R Z7177 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z168 68),Z4162,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5486 u109 109),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2082,Z6502,Z2082,Z2082⟩,⟨(R u57 Z2921 57),(R Z7341 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z5727 u109 109),Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u109 109),Z6755,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7486,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),Z4708,(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R Z1764 u106 106),Z5962,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6943,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3527,(R Z7843 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R (R Z5372 u26 26) u90 90),Z1101,Z1101⟩,⟨Z2004,(R Z6284 u13 13),Z2004,Z2004⟩,⟨(R u53 Z2762 53),Z7217,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5547 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z7367 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4558 u106 106) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1553,(R Z5759 u106 106),Z1553,Z1553⟩,⟨Z2415,Z6790,Z2415,Z2415⟩,⟨Z3257,Z7640,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5084 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6018,Z1817,Z1817⟩,⟨Z2613,Z7040,Z2613,Z2613⟩,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1124,Z1124⟩,⟨Z2026,(R Z6336 u46 46),Z2026,Z2026⟩,⟨(R u53 Z2817 53),Z7269,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u87 Z317 87),Z4321,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1370,Z5659,Z1370,Z1370⟩,⟨Z2225,(R Z6614 u46 46),Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R Z7407 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4598,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1635 96),(R Z5794 u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6859 u46 46),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3331,Z7709,Z3331,Z3331⟩⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨(R u68 Z1857 68),(R Z6086 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2697 124),Z7073,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1172 87),(R (R Z5414 u26 26) u90 90),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2061,Z6422,Z2061,Z2061⟩,⟨(R u64 Z2876 64),(R Z7305 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4416,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5697,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2268 u60 60),(R Z6690 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3092 124),Z7453,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4648 u109 109),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1692 65),(R Z5828 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,(R Z6913 u46 46),Z2485,Z2485⟩,⟨Z3427,Z7782,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5317 u26 26) u90 90) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z6170 u13 13),Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z7132,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5354 u26 26) u90 90),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1972,(R Z6253 u13 13),Z1972,Z1972⟩,⟨(R u117 Z2750 117),(R Z7181 u13 13),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4175,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5494,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u57 Z2095 57),Z6533,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),(R (R Z7349 u13 13) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4512,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1497,Z5732,Z1497,Z1497⟩,⟨Z2402,(R Z6767 u13 13),Z2402,Z2402⟩,⟨Z3203,Z7522,Z3203,Z3203⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4720,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R (R Z5376 u26 26) u90 90) u106 106),Z1108,Z1108⟩,⟨Z2009,Z6302,Z2009,Z2009⟩,⟨(R u117 Z2782 117),Z7235,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z238,(R (R Z4289 u26 26) u90 90),Z238,Z238⟩,⟨Z1342,(R Z5562 u109 109),Z1342,Z1342⟩,⟨Z2196,Z6557,Z2196,Z2196⟩,⟨(R u121 Z2945 121),(R (R Z7379 u13 13) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R Z4566 u106 106),Z546,Z546⟩,⟨(R u15 Z1572 15),(R (R Z5766 u106 106) u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2419 15),Z6820,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3261 u128 128),(R Z7663 u46 46),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z888 u26 26),Z5091,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1827 4),(R Z6038 u13 13),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z7049 u46 46),Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1128,Z1128⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R Z7287 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4344,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1377,(R Z5668 u106 106),Z1377,Z1377⟩,⟨Z2234,Z6630,Z2234,Z2234⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7430 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4608,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1643 96),Z5801,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2461,(R Z6874 u46 46),Z2461,Z2461⟩,⟨Z3351,(R Z7723 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z952,(R Z5150 u106 106),Z952,Z952⟩,⟨(R u68 Z1863 68),(R Z6106 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2701 124),(R Z7091 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3892,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1177 87),Z5429,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2067,Z6453,Z2067,Z2067⟩,⟨Z2891,(R Z7317 u13 13),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z373 68),(R Z4474 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z5710 u106 106),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u124 Z2278 124),Z6721,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7457 u46 46),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),Z4660,(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨Z1706,Z5841,Z1706,Z1706⟩,⟨Z2493,(R Z6920 u13 13),Z2493,Z2493⟩,⟨Z3458,(R Z7791 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5323 u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),Z6190,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2731 53),Z7142,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z5358 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1976,(R Z6260 u13 13),Z1976,Z1976⟩,⟨(R u53 Z2754 53),(R Z7185 u13 13),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4188,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1223 96),(R Z5522 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6538,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2932 121),(R Z7355 u13 13),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4528,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u14 Z1508 14),Z5739,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2406,(R Z6773 u13 13),Z2406,Z2406⟩,⟨(R Z3207 u128 128),(R Z7574 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5074 u26 26) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1802,Z5990,Z1802,Z1802⟩,⟨Z2583,(R Z7005 u46 46),Z2583,Z2583⟩,Z3551⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1115,Z1115⟩,⟨Z2016,Z6312,Z2016,Z2016⟩,⟨(R u117 Z2786 117),Z7245,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z270,(R (R Z4298 u26 26) u90 90),Z270,Z270⟩,⟨Z1348,Z5570,Z1348,Z1348⟩,⟨Z2212,Z6570,Z2212,Z2212⟩,⟨(R u57 Z2954 57),(R Z7385 u13 13),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4581 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5773 u106 106),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2433,Z6839,Z2433,Z2433⟩,⟨(R u64 Z3272 64),(R Z7678 u46 46),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z913,Z5097,Z913,Z913⟩,⟨(R u4 Z1834 4),Z6050,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z7057 u13 13),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3877,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1161 87),(R (R Z5402 u26 26) u90 90),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2044,Z6372,Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R Z7297 u13 13),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4368,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1387,Z5675,Z1387,Z1387⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z7440 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4625 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5816,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 Z2471 64),Z6886,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3357,Z7738,Z3357,Z3357⟩⟩,⟨⟨Z967,Z5164,Z967,Z967⟩,⟨(R u53 Z1885 53),Z6129,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2706 124),Z7109,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4141,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1181 87),Z5449,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2072,Z6470,Z2072,Z2072⟩,⟨(R Z2906 u128 128),(R Z7329 u13 13),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4482 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5717 u109 109),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2316 u46 46),Z6734,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7470 u46 46),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4674,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1735,Z5859,Z1735,Z1735⟩,⟨Z2502,(R Z6925 u13 13),Z2502,Z2502⟩,⟨Z3488,(R Z7819 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5329 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R Z7159 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1090,Z1090⟩,⟨Z1986,(R Z6272 u13 13),Z1986,Z1986⟩,⟨(R u53 Z2758 53),(R Z7198 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4260 u26 26) u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,Z5538,Z1235,Z1235⟩,⟨Z2156,Z6545,Z2156,Z2156⟩,⟨(R u121 Z2936 121),(R Z7359 u13 13),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z523,Z4548,Z523,Z523⟩,⟨(R u96 Z1528 96),Z5752,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2411 15),Z6783,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3218 64),Z7595,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5080 u26 26) u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6002,Z1813,Z1813⟩,⟨Z2602,(R Z7031 u46 46),Z2602,Z2602⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,(R (R Z5386 u26 26) u90 90),Z1120,Z1120⟩,⟨Z2022,Z6326,Z2022,Z2022⟩,⟨Z2805,Z7254,Z2805,Z2805⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4309 u26 26) u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1355,Z5582,Z1355,Z1355⟩,⟨Z2220,Z6594,Z2220,Z2220⟩,⟨Z2999,(R (R Z7392 u13 13) u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),(R Z4587 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u87 Z1594 87),(R Z5784 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6852 u46 46),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),Z7688,(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩,⟨⟨Z917,(R Z5105 u106 106),Z917,Z917⟩,⟨(R u68 Z1848 68),Z6070,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R Z7063 u13 13),Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3881,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u87 Z1165 87),(R (R Z5408 u26 26) u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2055,Z6402,Z2055,Z2055⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7301 u13 13),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4396,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1391,Z5687,Z1391,Z1391⟩,⟨Z2243,Z6666,Z2243,Z2243⟩,⟨(R u121 Z3041 121),Z7447,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4633 u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5822 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2476 u46 46),Z6902,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3413,(R Z7763 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z978 4),Z5183,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z7123,Z2715,Z2715⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4150 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5472 u106 106),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2078,Z6482,Z2078,Z2078⟩,⟨(R Z2910 u128 128),(R Z7337 u13 13),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u13 13),Z5721,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2388,(R Z6744 u46 46),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7479 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4690,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1760 u106 106),Z5914,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u128 128),Z6934,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3498,Z7834,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5333 u26 26) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1964,Z6222,Z1964,Z1964⟩,⟨(R u117 Z2741 117),(R Z7167 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5339 u26 26) u90 90),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1969,(R Z6242 u13 13),Z1969,Z1969⟩,⟨(R u117 Z2747 117),(R Z7178 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1211 87),(R Z5487 u109 109),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z7343 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z5728 u109 109),Z1481,Z1481⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6760 u46 46),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7508 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),Z4714,(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨Z1765,(R Z5966 u13 13),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6944,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,(R Z7849 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R (R (R Z5373 u26 26) u90 90) u106 106),Z1102,Z1102⟩,⟨Z2005,(R Z6286 u13 13),Z2005,Z2005⟩,⟨(R u53 Z2763 53),(R Z7223 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4281 u26 26) u90 90) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z5550 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,(R Z6553 u46 46),Z2191,Z2191⟩,⟨(R u121 Z2942 121),(R Z7371 u13 13),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z543,(R (R Z4560 u106 106) u109 109),Z543,Z543⟩,⟨(R u15 Z1565 15),(R Z5760 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2416 15),(R Z6802 u46 46),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3258 u128 128),(R Z7648 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z864,(R (R Z5086 u26 26) u90 90),Z864,Z864⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨Z2623,Z7042,Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1125,Z1125⟩,⟨Z2027,Z6338,Z2027,Z2027⟩,⟨(R u53 Z2818 53),Z7275,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u87 Z323 87),Z4324,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1372,(R Z5663 u106 106),Z1372,Z1372⟩,⟨Z2228,(R Z6616 u46 46),Z2228,Z2228⟩,⟨(R u57 Z3014 57),Z7414,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4600,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),(R Z5795 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R Z6865 u46 46),Z2454,Z2454⟩,⟨Z3333,(R Z7714 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z943 u23 23),Z5144,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1859 68),(R Z6088 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z7077,Z2698,Z2698⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1174 87),(R (R Z5417 u26 26) u90 90),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2064,Z6426,Z2064,Z2064⟩,⟨(R u64 Z2877 64),(R Z7309 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4420,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5698,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u124 Z2274 124),(R Z6692 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3093 124),Z7454,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u14 Z666 14),Z4650,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u65 Z1694 65),(R Z5833 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6914,Z2487,Z2487⟩,⟨Z3430,Z7784,Z3430,Z3430⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),Z6174,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),(R Z7133 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1973,(R Z6254 u13 13),Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R Z7182 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4182,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5497,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u57 Z2100 57),Z6534,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),(R Z7350 u13 13),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4517,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,Z5736,Z1498,Z1498⟩,⟨Z2403,(R Z6768 u13 13),Z2403,Z2403⟩,⟨Z3204,(R Z7535 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4730,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1789,Z5982,Z1789,Z1789⟩,⟨Z2560,Z6989,Z2560,Z2560⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1110,Z1110⟩,⟨Z2010,Z6306,Z2010,Z2010⟩,⟨(R u117 Z2783 117),Z7238,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z4290 u26 26) u90 90),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1344,(R Z5565 u109 109),Z1344,Z1344⟩,⟨Z2198,Z6560,Z2198,Z2198⟩,⟨Z2946,(R Z7380 u13 13),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R Z4570 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1580 96),(R (R Z5767 u106 106) u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u15 Z2420 15),(R Z6825 u46 46),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3263,(R Z7669 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R Z890 u26 26),(R Z5092 u106 106),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1828 4),(R Z6040 u13 13),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z7050,Z2649,Z2649⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1156 87),(R (R Z5397 u26 26) u90 90),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2032,Z6354,Z2032,Z2032⟩,⟨(R u117 Z2835 117),Z7290,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4353,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1379,(R Z5670 u106 106),Z1379,Z1379⟩,⟨Z2236,Z6634,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7431,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4616,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1644 96),Z5802,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 Z2462 64),(R Z6878 u46 46),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3352,Z7724,Z3352,Z3352⟩⟩,⟨⟨(R u87 Z954 87),(R Z5153 u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1864 68),Z6110,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2703 124),Z7096,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3970,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1178 87),Z5430,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2068,Z6454,Z2068,Z2068⟩,⟨Z2897,(R Z7321 u13 13),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z377 68),(R Z4476 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u124 Z1429 124),(R Z5711 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2285 124),(R Z6727 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7458,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4666,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨Z2495,(R Z6922 u13 13),Z2495,Z2495⟩,⟨Z3460,(R Z7804 u46 46),Z3460,Z3460⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5325 u26 26) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1950 u46 46),Z6193,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2732 53),Z7143,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5359 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1977,(R Z6262 u13 13),Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4254 u26 26) u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1224,Z5523,Z1224,Z1224⟩,⟨Z2140,Z6540,Z2140,Z2140⟩,⟨(R u121 Z2933 121),(R Z7356 u13 13),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4537,Z493,Z493⟩,⟨Z1509,Z5742,Z1509,Z1509⟩,⟨Z2407,(R Z6774 u13 13),Z2407,Z2407⟩,⟨(R Z3208 u128 128),Z7578,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5076 u26 26) u90 90),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1803,Z5994,Z1803,Z1803⟩,⟨Z2585,Z7006,Z2585,Z2585⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1116,Z1116⟩,⟨Z2018,Z6314,Z2018,Z2018⟩,⟨(R u117 Z2787 117),Z7248,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4305 u26 26) u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1349,Z5571,Z1349,Z1349⟩,⟨Z2216,Z6578,Z2216,Z2216⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7386 u13 13),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4582 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1586 96),(R Z5774 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2435,Z6840,Z2435,Z2435⟩,⟨(R u64 Z3278 64),(R Z7682 u46 46),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z914 u90 90),Z5098,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1836 4),Z6054,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,(R Z7058 u13 13),Z2661,Z2661⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3878,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1162 87),(R (R Z5404 u26 26) u90 90),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2051,Z6374,Z2051,Z2051⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7298 u13 13),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4374,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1388,Z5676,Z1388,Z1388⟩,⟨Z2240,(R Z6658 u46 46),Z2240,Z2240⟩,⟨(R u121 Z3038 121),Z7441,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z595,(R Z4626 u109 109),Z595,Z595⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5817 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2472,(R Z6897 u46 46),Z2472,Z2472⟩,⟨Z3359,(R Z7744 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z970,(R Z5171 u109 109),Z970,Z970⟩,⟨(R u53 Z1888 53),Z6130,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2707 124),(R Z7114 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4142,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,Z5452,Z1182,Z1182⟩,⟨Z2073,Z6474,Z2073,Z2073⟩,⟨(R Z2907 u128 128),(R Z7333 u13 13),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4484 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5718,Z1447,Z1447⟩,⟨(R (R Z2318 u13 13) u46 46),Z6738,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7474,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4676,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1736,Z5862,Z1736,Z1736⟩,⟨(R Z2503 u128 128),(R Z6926 u13 13),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3489,(R Z7823 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,Z6210,Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z7160,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1093,Z1093⟩,⟨Z1995,(R (R Z6278 u13 13) u46 46),Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z7199,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4265 u26 26) u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R Z5542 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),Z6546,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2937 121),(R Z7364 u13 13),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z529,Z4552,Z529,Z529⟩,⟨(R u96 Z1530 96),(R (R Z5753 u106 106) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2412,Z6784,Z2412,Z2412⟩,⟨(R u64 Z3221 64),Z7602,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5081 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨Z2607,Z7034,Z2607,Z2607⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R (R Z5388 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2023,Z6328,Z2023,Z2023⟩,⟨Z2806,Z7259,Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4310 u26 26) u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1358,Z5583,Z1358,Z1358⟩,⟨Z2221,Z6602,Z2221,Z2221⟩,⟨(R u57 Z3010 57),(R (R Z7393 u13 13) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4588 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u87 Z1597 87),(R Z5785 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6853,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3317,(R Z7701 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z926,Z5114,Z926,Z926⟩,⟨(R u68 Z1851 68),Z6074,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2690 u60 60),(R (R Z7064 u13 13) u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3882,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u87 Z1166 87),(R (R Z5410 u26 26) u90 90),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2056,Z6409,Z2056,Z2056⟩,⟨Z2859,(R Z7302 u13 13),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z4398,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1392,Z5691,Z1392,Z1392⟩,⟨Z2264,(R Z6674 u46 46),Z2264,Z2264⟩,⟨(R u124 Z3086 124),(R Z7449 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4636 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1659,(R Z5823 u109 109),Z1659,Z1659⟩,⟨Z2481,Z6905,Z2481,Z2481⟩,⟨Z3420,(R Z7764 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z980 4),Z5189,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R Z6154 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),(R Z7124 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4156,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5474,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2079,Z6486,Z2079,Z2079⟩,⟨(R Z2911 u128 128),(R Z7338 u13 13),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u13 13),Z5723,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6745,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7480,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4692,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1761,Z5927,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6936,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R Z7837 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5334 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,Z6224,Z1965,Z1965⟩,⟨(R u117 Z2742 117),(R Z7168 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26804 ok26804)
