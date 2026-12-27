import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36809 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391845) (lf 120958091526192) (lf 90119)) (node (lf 15637749927) (lf 837768490630152220) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1135006070466101300) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 17181925536) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 102263641554972) (lf 1153022670817132582) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 125351842578460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 1144016568390189114) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549861) (lf 720660612170072076) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 918833288956182580) (lf 855787289602146364) (lf 12013723795)) (node (lf 8120639513) (lf 1026938373388664918) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 117655261151318) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118554302) (lf 1153040261392826382) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 105014166282391) (lf 8926462042) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358201) (lf 963865983809404974) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798918) (lf 124805308317708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 8560136009401529499670) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3441009) (lf 120958896832572) (lf 1597575)) (node (lf 1400971) (lf 102261024309276) (lf 1400971) (lf 1400971)) (node (lf 44535388921925) (lf 9372080995515052818484) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 101161714303032) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887580933094851559428) (lf 139646432673797) (lf 846773493277622320) (lf 9887580933094851559428)) (node (lf 483379) (lf 927837191353778222) (lf 483379) (lf 483379)) (node (lf 941365585509941392) (lf 112158239834188) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974935) (lf 1153018271025725452) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 102263641866298) (lf 8560226103384309628990) (lf 118208171532435)) (node (lf 94905178124558541550600218) (lf 10604183648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 126450683084890) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 120957017686036) (lf 3383707) (lf 3383707))) (node (node (lf 88521290481808) (lf 1144039658604183652) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 1144009971320225838) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1022425976594284558) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 792721505682587674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3506553) (lf 140750777221190) (lf 122887)) (node (lf 12684927117) (lf 1144026463994478620) (lf 12684927117) (lf 12684927117)) (node (lf 130306155323533) (lf 927843785873408058) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 140754334302278) (lf 958563) (lf 958563))) (node (node (lf 6420178585566483398790) (lf 10604290144) (lf 1044931877553291312) (lf 6420178585566483398790)) (node (lf 93091568007182266614972436) (lf 1144013272002838580) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564352149) (lf 8412679181188222074958) (lf 14564352149) (lf 14564352149)) (node (lf 2089211) (lf 1153002877996924942) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 112159112495180) (lf 972886377472131142) (lf 14563877015)) (node (lf 8389107771) (lf 139648580960376) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938767) (lf 125351842578528) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 990906277163565076) (lf 3260687) (lf 3260687))) (node (node (lf 10773348927599102173188) (lf 138547391594616) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98531217785703672605851654) (lf 837768492777685044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108407095464) (lf 124805308399638) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391821) (lf 990893083426488346) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253511) (lf 3506559) (lf 8560118002699601379364) (lf 1253511)) (node (lf 34637770743823) (lf 1135024762163740700) (lf 34637770743823) (lf 34637770743823)) (node (lf 100948774286038799349235726) (lf 1035930175722487866) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023635) (lf 17181671523) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 810743599364210734) (lf 891813887597920312) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1026932875830526028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854576788) (lf 1144027563506270286) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9445872513900345000124) (lf 990883187016384526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 837756402512576650) (lf 117653784674309) (lf 140752254074968) (lf 837756402512576650)) (node (lf 8523341883) (lf 8412553062806469427246) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 120957017702422) (lf 3277083) (lf 3277083))) (node (node (lf 1035923583082487942) (lf 10604183580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 927840485325258804) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 140752723329050) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 936838893184614436) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 846777895753318456) (lf 548875)) (node (lf 12416589993) (lf 98962086723612) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1135006070466150452) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 1130517866820010022) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885902347) (lf 9060483100) (lf 7674701309857208188966) (lf 2885902347)) (node (lf 1450033) (lf 126451354222620) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 8412643151291691417676) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443547829) (lf 846764700271607820) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 98964972896308) (lf 1153030368875036732) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 1135024764445753430) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076770979996205891734) (lf 1026938370838528086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 720658413683654676) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014032031887) (lf 139647037456474) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969646010416) (lf 963865985822670894) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407277777063) (lf 124809334849548) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 1153025968278323222) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3539313) (lf 936853186835775550) (lf 1335443)) (node (lf 11879669925) (lf 102262634922012) (lf 11879669925) (lf 11879669925)) (node (lf 12249124497688531386380) (lf 918836585008037946) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 138001326522428) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 95668115922990) (lf 1153025970023153712) (lf 13758472331)) (node (lf 12148170915) (lf 1035923582410866734) (lf 12148170915) (lf 12148170915)) (node (lf 114912656949392) (lf 112157703012428) (lf 114912656949392) (lf 114912656949392)) (node (lf 139654554501334) (lf 7674692288364302270476) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963857191877664902) (lf 102263507845178) (lf 1153040264614051902) (lf 963857191877664902)) (node (lf 105016045559963) (lf 125354929684580) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002650) (lf 139646433230938) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260681) (lf 7231862348601457147924) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 126451354222599) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 9298185929530488422446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243913) (lf 1044959917650018318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 936836693758705690) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3375485) (lf 140751448309840) (lf 1171591)) (node (lf 846773498378748044) (lf 1026933971449659420) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854109071898132676) (lf 963872581281824826) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 138002668699728) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 125354929586183) (lf 7674692312553558081592) (lf 1187857)) (node (lf 101716973740181) (lf 102265185321018) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 9298122896727891165262) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050675347516) (lf 1153003977508569102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416458905) (lf 113258623877198) (lf 140750776680518) (lf 12416458905)) (node (lf 4094074909) (lf 810743596478529582) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 126451891093600) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 120956211937300) (lf 3227925) (lf 3227925))) (node (node (lf 15369314469) (lf 1144052852743716988) (lf 15369314469) (lf 15369314469)) (node (lf 127008023060679) (lf 837768494790950964) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 124809334931478) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 1153024869035114522) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253509) (lf 10604290076) (lf 140752253648932) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 126450683035676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 1144016568389992506) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 17180680286) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 963865986829303854) (lf 8560226100085774745656) (lf 14027202705)) (node (lf 4228325399) (lf 1135019266887614540) (lf 4228325399) (lf 4228325399)) (node (lf 65427317923927) (lf 1135020364117442638) (lf 65427317923927) (lf 65427317923927)) (node (lf 14093884496544902529118) (lf 990888684574605326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102264984453258) (lf 1026938371710943318) (lf 140753059414120) (lf 102264984453258)) (node (lf 4228341807) (lf 9297996778346138517550) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1144039658134372452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 1153011674626949142) (lf 3178789) (lf 3178789))) (node (node (lf 3288670247) (lf 837765192095219740) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 927840487338524724) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 124806382223408) (lf 1859787) (lf 1859787)) (node (lf 3473755) (lf 792724804620124198) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 972878685319921720) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 98963563118620) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 1026919679140855860) (lf 6107521035) (lf 6107521035)) (node (lf 7584211047) (lf 1022425978875985968) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 126452897726492) (lf 891803991993270310) (lf 13624254603)) (node (lf 7583703057) (lf 138546787516444) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 963882476483821644) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 972865489838211084) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 1135006071070359604) (lf 1153040264479834172) (lf 10182836929063844724740)) (node (lf 12416614552) (lf 126454441230426) (lf 12416614552) (lf 12416614552)) (node (lf 53332287348809) (lf 9371981935014948159574) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 792721505279934484) (lf 3162371) (lf 3162371))) (node (node (lf 855771900802187414) (lf 8926462048) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926021652528) (lf 1035923578652672046) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805726941383) (lf 1022398488803180558) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473719) (lf 990906277297782806) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106501) (lf 3506547) (lf 1044939577892864062) (lf 106501)) (node (lf 11476967565) (lf 963882476215304220) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082829) (lf 918836586618650682) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 124809335259198) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9961448974183116652550) (lf 102265185689658) (lf 936845485825196080) (lf 9961448974183116652550)) (node (lf 837768498751226002) (lf 837768497341087796) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586579) (lf 1035940072535146572) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466033208) (lf 1153035863212032012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 1135009369739460666) (lf 1153049060707205182) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 126454441312358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 126451354222682) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 1153018271562596372) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1135033558861054054) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1135002771931398190) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 1022407285298987028) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 1044923084815794202) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204807) (lf 3473789) (lf 14765260894) (lf 204807)) (node (lf 1062952877562298508) (lf 1135020364117164060) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854107422429315212) (lf 9298122885732774887482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 124809335472216) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 10604306544) (lf 8560136028093227171896) (lf 3288473613)) (node (lf 103916265447589) (lf 102265185501242) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832672917) (lf 113257751461966) (lf 14832672917) (lf 14832672917)) (node (lf 141304224719069) (lf 792721504877281294) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 50029725442067) (lf 1026933973798649934) (lf 1153040265822011472) (lf 50029725442067)) (node (lf 12685107381) (lf 810743598491795502) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315920) (lf 138546787516512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162391) (lf 1153049057888632852) (lf 3162391) (lf 3162391))) (node (node (lf 3154452519) (lf 112160789856284) (lf 3154452519) (lf 3154452519)) (node (lf 127008023109831) (lf 7896125296833490157620) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 828747000475746330) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 8560226083593100328986) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384593) (lf 95666571690012) (lf 6936768496512700645414) (lf 1384593)) (node (lf 97318524477583) (lf 139646433181724) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1035930176393625658) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056518695862450) (lf 140754334580840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1035923580733145134) (lf 1153040264211398712) (lf 1812111379)) (node (lf 11437512784544570687510) (lf 1026933975342153806) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 52232641372183) (lf 1026938369496268886) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457101795695841518534718) (lf 990896381156114446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537051025421) (lf 117656670634070) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911243935) (lf 918829987938271278) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 1135033558257041510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 1153012774138593302) (lf 3309861) (lf 3309861))) (node (node (lf 3825541157) (lf 95663551791132) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 963869282746941492) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 124807724400708) (lf 1663147) (lf 1663147)) (node (lf 3375457) (lf 936839992696242214) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 140749837697080) (lf 1597573)) (node (lf 3959775267) (lf 918836583665713180) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 98964100481076) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1022420481854636088) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 8926461980) (lf 120957419896870) (lf 11476885643)) (node (lf 97318457376912) (lf 1144052852273938460) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901283135817486237712) (lf 9298122895628379537484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 140748226920460) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 918836587625283642) (lf 7674737351848366751806) (lf 810731505810817156)) (node (lf 1531963) (lf 139648580960346) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 1135024762164019286) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293443) (lf 882793497827508244) (lf 3293443) (lf 3293443))) (node (node (lf 88521290481808) (lf 125353251962980) (lf 88521290481808) (lf 88521290481808)) (node (lf 5570601027) (lf 1035923578652721198) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 1022408384407977998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 120956346155030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3408249) (lf 140750643003460) (lf 1155205)) (node (lf 15906250917) (lf 1035940071326973980) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 927843783860142138) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 1022435875957178438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124972175) (lf 117658348462166) (lf 8560262124484747264048) (lf 113810124972175)) (node (lf 31339638464533) (lf 98966650486836) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1144026463994839116) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 140746884366348) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 112159112249420) (lf 1153049061109858372) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 10604183664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 139646433362010) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 1153022669609173012) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 9060679792) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9372080992216517935150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542568) (lf 1022435872601735188) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227975) (lf 7674638252865355120666) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598041) (lf 3383707) (lf 140753058922600) (lf 598041)) (node (lf 26941189349391) (lf 1026938369496236060) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 102262098313274) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 140752723837016) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 138549069389948) (lf 990896383974686776) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 927853684028194892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990910679371776148) (lf 1035941170838765646) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141304224522429) (lf 140748226936846) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10404224881745549475850) (lf 113257751363591) (lf 1044949469739335760) (lf 10404224881745549475850)) (node (lf 138551150198964) (lf 7600896323561772761134) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 1144052852273938528) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 792721505414152214) (lf 3293463) (lf 3293463))) (node (node (lf 127005338427555) (lf 10603986972) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 918833288083767348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 1022435873004388378) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 140752253567002) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646761) (lf 98965106622492) (lf 7010591501604692099110) (lf 1646761)) (node (lf 131403519221903) (lf 8053850140) (lf 131403519221903) (lf 131403519221903)) (node (lf 936862535504150670) (lf 102262635364410) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131061) (lf 6051198665889813790732) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094675) (lf 95666572296238) (lf 140749837156408) (lf 10403094675)) (node (lf 1515577) (lf 1135020366399242318) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1135024762163773526) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388927) (lf 1153030365788028942) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521357615255) (lf 125353251864666) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015844126878) (lf 927837186790375470) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074083391570215076) (lf 139646433427568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 7674674279463350894614) (lf 3408175) (lf 3408175))) (node (node (lf 7046897705) (lf 95665028186140) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 9371909858729212428340) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 15235514528) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 828759099197292592) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 96767761432624) (lf 548871)) (node (lf 11879653541) (lf 918833285130780700) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1144013269855060020) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 1022413883442593828) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885787659) (lf 113258757996572) (lf 846767995719483430) (lf 2885787659)) (node (lf 8781505959783715651726) (lf 125352379449372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 9372080998813587701818) (lf 1712209) (lf 1712209)) (node (lf 2072821) (lf 6789095450437302304780) (lf 2072821) (lf 2072821))) (node (node (lf 14161207443) (lf 918833285130780679) (lf 8560145037491505184828) (lf 14161207443)) (node (lf 3825639465) (lf 1035945572643422294) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068102) (lf 117655798022230) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1148555360443678910) (lf 140752253468686) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282383) (lf 8053800967) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228358193) (lf 963865984212058158) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 1153024868766679062) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3457393) (lf 103364831199292) (lf 1204363)) (node (lf 12550791339) (lf 1026922976333217820) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 7600977394952135344186) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 101163324915768) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 139646903238684) (lf 1153024870511509552) (lf 81000833945388945089052676)) (node (lf 417827) (lf 95668115554350) (lf 417827) (lf 417827)) (node (lf 941365585509941392) (lf 1144026463994593356) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 6936804511016068513804) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 1026922978548154426) (lf 1153035866567475262) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 138549069316192) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374549144) (lf 7516979290) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 87970863104020) (lf 3178761) (lf 3178761))) (node (node (lf 10805772432) (lf 1144039658738401380) (lf 10805772432) (lf 10805772432)) (node (lf 14161633475) (lf 8486529190285791756334) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 1022431474152505358) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 828750302701617178) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3539321) (lf 120960239009872) (lf 188423)) (node (lf 15906349221) (lf 963883575726948380) (lf 15906349221) (lf 15906349221)) (node (lf 121509793800333) (lf 9298086856935755857978) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 124809335406672) (lf 958547) (lf 958547))) (node (node (lf 7600770206283894702214) (lf 10604306528) (lf 140749300285488) (lf 7600770206283894702214)) (node (lf 93091568025196665124454420) (lf 918836589168787514) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832787605) (lf 8486466157483194499150) (lf 14832787605) (lf 14832787605)) (node (lf 2056379) (lf 720658413281001486) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 1144026464464650316) (lf 1153040265150922822) (lf 10805780629)) (node (lf 33539064504349) (lf 1144052854421438588) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 125352379449440) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 936830092662407188) (lf 3326223) (lf 3326223))) (node (node (lf 12148056227) (lf 139646433427461) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 837768493180338228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1022425977131155478) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 1153022670011826202) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3539327) (lf 1153022670682914852) (lf 1384583)) (node (lf 34637770711055) (lf 1144031961552699420) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 102262098362426) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023603) (lf 17181728988) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 837765197128482862) (lf 1153030368606601272) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 1035940075085283404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1026933972255146062) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 1153012773601722382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86871821664394) (lf 117656670388310) (lf 140751984640088) (lf 86871821664394)) (node (lf 516143) (lf 8486340039101441851438) (lf 516143) (lf 516143)) (node (lf 57731139018789) (lf 125352379547748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375389) (lf 87970997321750) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583015338118) (lf 138549069316124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 927840485727911988) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 140754333941786) (lf 2056431) (lf 2056431)) (node (lf 3359067) (lf 120957286219812) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 855785095008075832) (lf 286739)) (node (lf 15637815465) (lf 98962489376796) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1144013269855109172) (lf 6107537483) (lf 6107537483)) (node (lf 2072813) (lf 124809335062566) (lf 2072813) (lf 2072813))) (node (node (lf 9597722763) (lf 125351036682245) (lf 990896382766727206) (lf 9597722763)) (node (lf 3288719401) (lf 126451891093532) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192783) (lf 927853681478058060) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 855771899526365196) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 98964972961844) (lf 936852082894962748) (lf 1220629)) (node (lf 8120639529) (lf 1144031963700510806) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270018969750) (lf 9371972927815693402198) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249059068) (lf 1153003977911222292) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014031999119) (lf 125353251864672) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010416) (lf 9298122879135705120814) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 135805324288199) (lf 124803965763596) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 1153029266813255702) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3359091) (lf 972881983854805054) (lf 1597587)) (node (lf 12685025451) (lf 1135009369000722460) (lf 12685025451) (lf 12685025451)) (node (lf 12249124496039062568972) (lf 8412634134196832010298) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 140752723607612) (lf 17114718415) (lf 17114718415))) (node (node (lf 13758505101) (lf 98966650789940) (lf 1153029268558086192) (lf 13758505101)) (node (lf 12148170899) (lf 95668115734574) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 112158239883340) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 1153024868095590412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963857191810515078) (lf 102262634921991) (lf 120959030509630) (lf 963857191810515078)) (node (lf 103916399648939) (lf 125354929750116) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844702937114) (lf 125351842578522) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293449) (lf 990882087907393556) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 126452897808486) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 1035923579323858990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243881) (lf 140752723230734) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 972865490777735194) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3391869) (lf 120960775880792) (lf 1237127)) (node (lf 1062952877965000868) (lf 1035941170838618140) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8117504253868195217548) (lf 8486466146488078221370) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 1044959922079203408) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 126454441484390) (lf 7969840217733447778360) (lf 1140973581)) (node (lf 103915996995749) (lf 102265185370170) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443449541) (lf 9371909873022863589454) (lf 16443449541) (lf 16443449541)) (node (lf 1711436586065756220) (lf 720660612304289806) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14563942553) (lf 113258758094926) (lf 1153049061244076102) (lf 14563942553)) (node (lf 8389107765) (lf 810743596881182766) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 1135033558256894048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 1044956069761974292) (lf 3277077) (lf 3277077))) (node (node (lf 15369412773) (lf 95668115193884) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 9297996781644673400884) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 124804636852246) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 8560181047596826542106) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384581) (lf 10603429895) (lf 140748494979108) (lf 1384581)) (node (lf 105015240155307) (lf 7516930076) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 8486529196882861523002) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 17181728862) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252850316) (lf 95666437832750) (lf 1153035866164822072) (lf 7674638256168252850316)) (node (lf 3825524759) (lf 963883580558852174) (lf 3825524759) (lf 3825524759)) (node (lf 52232775720983) (lf 1144027563506401358) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 1153018271159943182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402512576650) (lf 1035945571099918422) (lf 140753058463838) (lf 837756402512576650)) (node (lf 8523341883) (lf 9371783754641110941742) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 126451891175526) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))) (node (node (lf 3825541159) (lf 918829986595848220) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 9298086853637220974644) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 124806919094328) (lf 1859755) (lf 1859755)) (node (lf 3490139) (lf 828753601639153702) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 120958628397112) (lf 1138821)) (node (lf 3154468899) (lf 98964099989532) (lf 3154468899) (lf 3154468899)) (node (lf 13893214411) (lf 1035926877858742324) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 124809335144496) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403045515) (lf 8926396444) (lf 990906278371524646) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 139646433361948) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192777) (lf 963882476886474828) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 120957017620492) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 1135006070465789959) (lf 140752253845564) (lf 10268876947)) (node (lf 101716906541208) (lf 10604118106) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769431) (lf 117655798153302) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 828750302298963988) (lf 3195139) (lf 3195139))) (node (node (lf 855771900802187406) (lf 9060679776) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175925887434800) (lf 95665028546606) (lf 175925887434800) (lf 175925887434800)) (node (lf 131407143297191) (lf 1022399588314824718) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 936831192174034966) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3539315) (lf 140750240350270) (lf 172037)) (node (lf 12684976269) (lf 112156226453532) (lf 12684976269) (lf 12684976269)) (node (lf 112713566560397) (lf 9298077849736501100602) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 140752723673156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961593089371192508422) (lf 112160790323276) (lf 8560226095687728234544) (lf 9961593089371192508422)) (node (lf 1482805) (lf 927840489888661556) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 112158240014412) (lf 1761491) (lf 1761491)) (node (lf 13872496543862660726840) (lf 120955675066380) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972893719) (lf 1144016568860000314) (lf 1153035866970128452) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 126454441377894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244364) (lf 1144040757645852762) (lf 16913244364) (lf 16913244364)) (node (lf 3244301) (lf 6936804515414115024916) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 8053981189) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1144009971320356910) (lf 15369543875) (lf 15369543875)) (node (lf 108807751456828358694338600) (lf 1022420479438716948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 140748227035162) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335879) (lf 3506557) (lf 127558114082920) (lf 335879)) (node (lf 1062952877964951692) (lf 1144027563506122780) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854109071898083468) (lf 9371909862027747311674) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 118753900347480) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 10604290168) (lf 1153024871048380472) (lf 5435957261)) (node (lf 103916265447573) (lf 102265185566778) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482261) (lf 1135020364117262414) (lf 16443482261) (lf 16443482261)) (node (lf 141304224719037) (lf 891800696679612430) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 50029725442059) (lf 113258624057422) (lf 120960238469200) (lf 50029725442059)) (node (lf 139100906021045) (lf 9297969756748374245422) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 139646433362016) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 720660612841160726) (lf 3211543) (lf 3211543))) (node (node (lf 3154436131) (lf 113260301500444) (lf 3154436131) (lf 3154436131)) (node (lf 7896134315035445444742) (lf 918833286070501428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 1022425977399590938) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 1153035864151556122) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 98959536390149) (lf 990888686185218086) (lf 1646737)) (node (lf 131403519221927) (lf 125351037239324) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 1035930176930496570) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 720654015100207116) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 95666438012974) (lf 120958627856440) (lf 5570207763)) (node (lf 11437512781245633052694) (lf 1035941174596911182) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103367511432038939215151174) (lf 1035945568885227606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358953199) (lf 855762000834707470) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 33537050976269) (lf 1135024762768031830) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866543) (lf 918829989548884014) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1144040757646000230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 990888685111476246) (lf 3309863) (lf 3309863))) (node (node (lf 7046766629) (lf 95663954444316) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 963869283820683316) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 124807858618438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408225) (lf 120957420437542) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 855787294031331388) (lf 1138823)) (node (lf 1433771) (lf 927843783054671900) (lf 1433771) (lf 1433771)) (node (lf 13893197963) (lf 1135006070466281524) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 1130517868027969592) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 8053293063) (lf 140748629196838) (lf 13624369291)) (node (lf 1466419) (lf 810743601041932334) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 9371909871923351961676) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040503) (lf 7231862344203410636812) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 927843786880041018) (lf 891817186132803646) (lf 1237015)) (node (lf 33539064422427) (lf 125354929586272) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691900407449987498008) (lf 1144031961552978006) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3416479) (lf 891800697082265620) (lf 3416479) (lf 3416479))) (node (node (lf 88521290481808) (lf 125353252028516) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 95665028595758) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 1022413881966198798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 140752253534230) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3424633) (lf 936857584882286662) (lf 1220741)) (node (lf 12685025421) (lf 112157702848540) (lf 12685025421) (lf 12685025421)) (node (lf 114912724033677) (lf 927843784262795322) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 124809335324742) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113811198713999) (lf 117658348478550) (lf 1153040263674527792) (lf 113811198713999)) (node (lf 33538661720085) (lf 98966650617908) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 9372081008709192351820) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 1153049057351761932) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 112159112298572) (lf 936857580453101638) (lf 10268893333)) (node (lf 1548349) (lf 138549069316208) (lf 1548349) (lf 1548349)) (node (lf 53332690001999) (lf 139646433427546) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 7674692292762348781588) (lf 3162383) (lf 3162383))) (node (node (lf 55528894275619) (lf 138547391594608) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 7527109350565335220276) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 124809334915092) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 990888685379911706) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598057) (lf 3408255) (lf 6789194542823244169252) (lf 598057)) (node (lf 34637904994343) (lf 1035945568885194780) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 1135009369000984634) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007219) (lf 140754334449752) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 138549069406332) (lf 855785090578890808) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 963882481047224396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691476) (lf 113257214640206) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139104127525053) (lf 1153011674090078222) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404368996933625331722) (lf 1135020364721520718) (lf 140751447769168) (lf 10404368996933625331722)) (node (lf 1564735) (lf 7896044228741662457902) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1035953266137808996) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 828750302433181718) (lf 3326231) (lf 3326231))) (node (node (lf 783718705347707014) (lf 125354929586204) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 9298077846437966217268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 124809334964250) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 140747823890458) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7379454317793767374980) (lf 102258473926661) (lf 7674674288259443916838) (lf 7379454317793767374980)) (node (lf 131404458746023) (lf 138546787385372) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781587041621250719886) (lf 1135009369001164858) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 6789068428839538032652) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 1135002772535476270) (lf 1153049060304551992) (lf 12013707411)) (node (lf 466997) (lf 1144027565653999694) (lf 466997) (lf 466997)) (node (lf 119311441649815) (lf 1144031961552732246) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619886) (lf 8560226076996030562318) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88521357615247) (lf 126452897726554) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044462) (lf 927837187193028654) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 1144052852273938544) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 990893083158052886) (lf 3440943) (lf 3440943))) (node (node (lf 11342766245) (lf 95665565057052) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 98962489688116) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 15235022942) (lf 7584194637) (lf 7584194637)) (node (lf 3514795) (lf 846773497706807344) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 1044931881311469616) (lf 155659)) (node (lf 12416524453) (lf 927840484519739420) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 98963563479092) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 1022420480512458788) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 9060433948) (lf 8560136018197622521894) (lf 5033271307)) (node (lf 8781505959783715618958) (lf 1135032458745249820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 7896134317226884448332) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549813) (lf 792721504743063564) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013756563) (lf 1026919680013271092) (lf 1153025970828460092) (lf 12013756563)) (node (lf 3825639449) (lf 117658348290134) (lf 3825639449) (lf 3825639449)) (node (lf 972895731106496662) (lf 1135024762163822678) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249059068) (lf 140747018584078) (lf 17249059068) (lf 17249059068))) (node (node (lf 87421577519247) (lf 9060679770) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325425) (lf 8486466139891008454702) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 7674701301061115166742) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1044938478381236284) (lf 1335435)) (node (lf 12550758563) (lf 1035930175722176540) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 7896125300132025040954) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 140749837197368) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 139646432673799) (lf 7674701315354766327856) (lf 9887797105876965343236)) (node (lf 417811) (lf 95668115603502) (lf 417811) (lf 417811)) (node (lf 114912791199888) (lf 1026932871938179148) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114783959) (lf 990893082486964236) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 102263507779642) (lf 972881979425620030) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 139648580960352) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909905947) (lf 8053850202) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 1044923084413141012) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 126451354222597) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1026916380069101614) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 124809334865934) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 846764701211131930) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3187075) (lf 114359947477072) (lf 319495)) (node (lf 15906152589) (lf 113255738097692) (lf 15906152589) (lf 15906152589)) (node (lf 130305886822541) (lf 9371873833230728282170) (lf 130305886822541) (lf 130305886822541)) (node (lf 958515) (lf 114355853836368) (lf 958515) (lf 958515))) (node (node (lf 7600842263877932630150) (lf 125354929586181) (lf 1153049059767681072) (lf 7600842263877932630150)) (node (lf 103916265447603) (lf 927843788423544890) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836805) (lf 963883577471844430) (lf 14832836805) (lf 14832836805)) (node (lf 2072701) (lf 6124994650483552600078) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 963883578881130574) (lf 120959567380550) (lf 12416393365)) (node (lf 68723570860085) (lf 7527082325669036064814) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 1144039658134208608) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 1153035863748902932) (lf 3178773) (lf 3178773))) (node (node (lf 15369281699) (lf 139646903238776) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 8486340042399976734772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 1130517865746268182) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 7674692296060883664922) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 8926461959) (lf 1153024869706203172) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 6443188252) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 102262635233338) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056419) (lf 17181925596) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 927837185984806917) (lf 990906279579484216) (lf 11879587985)) (node (lf 3825623079) (lf 112160790151244) (lf 3825623079) (lf 3825623079)) (node (lf 48934106587159) (lf 1035941171509903438) (lf 48934106587159) (lf 48934106587159)) (node (lf 9335178535360133824700) (lf 6936768483318561112078) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102265185853586) (lf 117653784674311) (lf 1153049062452035672) (lf 102265185853586)) (node (lf 1040447) (lf 837765195719196718) (lf 1040447) (lf 1040447)) (node (lf 107598678076773038304280644) (lf 1144039658134306916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 1044923084547358742) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 139648580960284) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 8412643138097551884340) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 124805576917028) (lf 1958091) (lf 1958091)) (node (lf 3391835) (lf 1044925284241702948) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 891813892027105336) (lf 548883)) (node (lf 15637881001) (lf 1026919677798285340) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 8486529193584326639668) (lf 6107553867) (lf 6107553867)) (node (lf 1941709) (lf 140752723427366) (lf 1941709) (lf 1941709))) (node (node (lf 10403029131) (lf 125351036682247) (lf 855775194974240806) (lf 10403029131)) (node (lf 7583703087) (lf 1135033558256893980) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 9298086866831360507980) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 882793497290637324) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 98964099989511) (lf 1153035866433257532) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 10603987034) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108003719927611542) (lf 1035945569556414550) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105598) (lf 720660612706942996) (lf 2105598) (lf 2105598))) (node (node (lf 7010483411371519295630) (lf 126452763508832) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926021685304) (lf 9371909855430677545006) (lf 175926021685304) (lf 175926021685304)) (node (lf 135805324288167) (lf 140752723214348) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 891795195900248086) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3391859) (lf 120959031050302) (lf 1597603)) (node (lf 11879669901) (lf 1144016568389681180) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082885) (lf 8486421110491804434490) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 140754334220348) (lf 17114718383) (lf 17114718383))) (node (node (lf 918813498284261508) (lf 98966650806324) (lf 1153030368069730352) (lf 918813498284261508)) (node (lf 12550824099) (lf 95668115800110) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1144026463994642508) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 990906276626694156) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253401) (lf 102263642062906) (lf 140752253861950) (lf 1253401)) (node (lf 103916399648923) (lf 1135032461027147876) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 1135032458745249882) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 7674638249566820237332) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 126452763656294) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 1035923579860729902) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642341) (lf 140754333843470) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 120957017735194) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3416479) (lf 118757993988184) (lf 1368199)) (node (lf 1062946280492531852) (lf 113257214492700) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707800064226900869260) (lf 963872582355566650) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 140751447810128) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 126454441500774) (lf 990895284463042616) (lf 3288473615)) (node (lf 103915996995733) (lf 1026922980225876026) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564237461) (lf 113256140849230) (lf 14564237461) (lf 14564237461)) (node (lf 1711436586065690684) (lf 990876589946519566) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14564139161) (lf 113258623926350) (lf 990910679236673616) (lf 14564139161)) (node (lf 8389107741) (lf 8412526041208705155118) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818520) (lf 1144040757645852768) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293461) (lf 140752253517844) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 98966650126364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 9371783757939645825076) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 140752723296278) (lf 909355) (lf 909355)) (node (lf 3490127) (lf 990906277566218266) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646725) (lf 10604306460) (lf 1153049058962374692) (lf 1646725)) (node (lf 97318524510351) (lf 8053800988) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 1026922977138868282) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859763) (lf 17181925470) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 95666437881902) (lf 990910677626060856) (lf 1204243)) (node (lf 4228177943) (lf 113260301598798) (lf 4228177943) (lf 4228177943)) (node (lf 48934106488855) (lf 9372081009808703979598) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 1153022669206519822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 117656670568534) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 7600977388355065577518) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 1135033558256975974) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 7674593214670058078230) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 927837185984806940) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 9371873829932193398836) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 124807187529788) (lf 2056395) (lf 2056395)) (node (lf 3539291) (lf 855775199403425830) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 101165807943736) (lf 1204357)) (node (lf 3959808043) (lf 1135006070465789980) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1035926878395613236) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 140752723509296) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 9060614172) (lf 1153035864956862502) (lf 11476787339)) (node (lf 11879702697) (lf 138546787581980) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192721) (lf 963882477960216652) (lf 62128917192721) (lf 62128917192721)) (node (lf 991351) (lf 87970326233100) (lf 991351) (lf 991351))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 140750105591868) (lf 12147925139)) (node (lf 12416516248) (lf 10604183642) (lf 12416516248) (lf 12416516248)) (node (lf 53332287348761) (lf 1135024762163953750) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 846764700808478740) (lf 3252619) (lf 3252619))) (node (node (lf 855771900802154638) (lf 138547391594592) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4765294659) (lf 95665565417518) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1022401787338113038) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 1153035863883120662) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 3252619) (lf 936856485370658884) (lf 303109)) (node (lf 12685025445) (lf 112156629106716) (lf 12685025445) (lf 12685025445)) (node (lf 121509793849485) (lf 9371864826031473524794) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992464) (lf 140754334285892) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723237347941498886) (lf 113260301951054) (lf 1153035865627951152) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 963869286907691060) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 1135019264605814860) (lf 1728707) (lf 1728707)) (node (lf 13872496542763149099064) (lf 1044956069225103372) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410069) (lf 1144016568994218042) (lf 140752253911108) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 1135033560538775654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 8053981274) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 990893083023835156) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 8926462064) (lf 12013887651) (lf 12013887651)) (node (lf 13758963909) (lf 1135002771931463726) (lf 13758963909) (lf 13758963909)) (node (lf 128108608659657) (lf 1022425976996937748) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162439) (lf 6936723453919357091866) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598023) (lf 3539325) (lf 17181671584) (lf 598023)) (node (lf 1433647) (lf 117653784674332) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 102261024571450) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 124809066037336) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 10604306552) (lf 7674701319752812838968) (lf 5436219409)) (node (lf 101716973625493) (lf 1135009371282964538) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443285653) (lf 1144027563506221134) (lf 16443285653) (lf 16443285653)) (node (lf 141304224653533) (lf 936836692953399310) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 50031738724379) (lf 113258758275150) (lf 1044956073788506192) (lf 50031738724379)) (node (lf 16980091067) (lf 9371756733043346669614) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 138546787582048) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 1153006177068728342) (lf 3227927) (lf 3227927))) (node (node (lf 6912598055) (lf 117658348077084) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 918833286473154612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 1022431474957811738) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359063) (lf 120956614590490) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384601) (lf 98964972404764) (lf 8560081975002093977638) (lf 1384601)) (node (lf 105015240155279) (lf 126450683084828) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 9298194943326812946490) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389599349) (lf 990869992742436876) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 95666572230702) (lf 1044956072177893432) (lf 1812127763)) (node (lf 11437512784544570589206) (lf 113260301779022) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 103367511432038939215151126) (lf 117655261102166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358953151) (lf 1153025967741452302) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279055281468424212) (lf 1144031962157006934) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 140200551866527) (lf 9371864819434403758126) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 9372081023002843512934) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326247) (lf 1153018271696814102) (lf 3326247) (lf 3326247))) (node (node (lf 3825606697) (lf 1026916379263352860) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 963869284357554228) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 124808529707088) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 1044926383753330726) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 936852087324147772) (lf 1204359)) (node (lf 1400995) (lf 963872580610506780) (lf 1400995) (lf 1400995)) (node (lf 927853687049044106) (lf 1144013269855240244) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 120958627897400) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 9060679708) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 434227) (lf 837765198806204462) (lf 434227) (lf 434227)) (node (lf 114912858316945) (lf 112156629221452) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798679) (lf 7674638245168773726220) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 963872583899070522) (lf 7969930293024530235454) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 126454441230432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 9372081014206750490710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3514795) (lf 936836693356052500) (lf 3514795) (lf 3514795))) (node (node (lf 10805821592) (lf 125352379449351) (lf 10805821592) (lf 10805821592)) (node (lf 13624713411) (lf 95665565466670) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1022418280012775438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 140747555454998) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 3449251) (lf 108862389338182) (lf 1351813)) (node (lf 15906349233) (lf 112158239719452) (lf 15906349233) (lf 15906349233)) (node (lf 130306960662733) (lf 8486430117691059191866) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312604388730732592) (lf 124807858077766) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113810124955787) (lf 10604290138) (lf 120958090985520) (lf 113810124955787)) (node (lf 93091568025198314593337380) (lf 98966650683444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836819) (lf 963883575995449422) (lf 14832836819) (lf 14832836819)) (node (lf 1007675) (lf 720657313769357326) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 1026932874152804428) (lf 8560226107782356140102) (lf 10805780631)) (node (lf 4094124085) (lf 139648580960368) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 1144052852273938522) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 1153024868632461332) (lf 3211535) (lf 3211535))) (node (node (lf 10773132748219717271556) (lf 139646903238768) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630687948871) (lf 7600896326860307644468) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 124804502634516) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342663) (lf 1153018271965249562) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 8560081973902582349860) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 117655261069340) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 1144016568389943354) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 15235514462) (lf 2056439) (lf 2056439))) (node (node (lf 14026940559) (lf 139648581017726) (lf 1153025970560024632) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 112160789971020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070428668052) (lf 113257751511118) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445872513900345131228) (lf 6936723447322287325198) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102815008776339) (lf 1135020364855738446) (lf 1153049061915164752) (lf 102815008776339)) (node (lf 516155) (lf 837765194242801710) (lf 516155) (lf 516155)) (node (lf 1859779) (lf 1035953266674679908) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 855771900197453846) (lf 3162395) (lf 3162395))) (node (node (lf 8486285992611741450374) (lf 126454441230364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 124804905287706) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 1153049058291286042) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138699) (lf 102263507337244) (lf 990893084231794726) (lf 1138699)) (node (lf 7010555477762724118670) (lf 139646433230876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656526) (lf 1144016568390123578) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566517) (lf 7231790286609372577804) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 1144009971790233646) (lf 7674701321951836094524) (lf 14161191059)) (node (lf 8120639541) (lf 117658348109910) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 1026938369496318038) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106302) (lf 1153035863346249742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282395) (lf 8926396506) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044446) (lf 927837188803641390) (lf 139650796044446) (lf 139650796044446)) (node (lf 61029942616103) (lf 1144052852273938552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457327) (lf 1153022669743390742) (lf 3457327) (lf 3457327))) (node (node (lf 11879653543) (lf 1135002771930857500) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 98963563429940) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 127558583844968) (lf 8389501029) (lf 8389501029)) (node (lf 3539297) (lf 855780696961564720) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286731) (lf 3359079) (lf 140749300826160) (lf 286731)) (node (lf 15637749925) (lf 963869282075574300) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 98964100350004) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 1022425978204897318) (lf 1941733) (lf 1941733))) (node (node (lf 1812062219) (lf 6442680325) (lf 1153024869840420902) (lf 1812062219)) (node (lf 8781505959233624260750) (lf 1144039658134208540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 927853679867445324) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007269) (lf 828750301762093068) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 1026919677798285319) (lf 1153029269363392572) (lf 14161240211)) (node (lf 8120639541) (lf 117658348355670) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068054) (lf 1144031961552781398) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249059068) (lf 1153049057485979662) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014032031895) (lf 138547391594586) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094107697) (lf 963865985285799982) (lf 4094107697) (lf 4094107697)) (node (lf 131407277777095) (lf 1022435872064864268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 990896381692985366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3506545) (lf 140750106132540) (lf 1597579)) (node (lf 12550758539) (lf 102262098051100) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 918836584605384762) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 140752723574840) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461060) (lf 139647037456412) (lf 990896383437815856) (lf 9887797112474236461060)) (node (lf 12550840499) (lf 1026916383156109358) (lf 12550840499) (lf 12550840499)) (node (lf 114912791167120) (lf 1035940071327137868) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577781975) (lf 1153022669072302092) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 102263641997370) (lf 8560262132181328658494) (lf 963853893275631750)) (node (lf 105016045559987) (lf 1035953269224816740) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844703002698) (lf 138546787385434) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227913) (lf 140748226986004) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 126452763590758) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1026916380605972526) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 124804099981326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 855771900465889306) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3219847) (lf 1044949473497514064) (lf 581639)) (node (lf 15906349197) (lf 113256140750876) (lf 15906349197) (lf 15906349197)) (node (lf 130306960629901) (lf 963872580879171642) (lf 130306960629901) (lf 130306960629901)) (node (lf 974931) (lf 124808529166416) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581174406) (lf 125354929856612) (lf 7010609525898806263864) (lf 7600842271574581174406)) (node (lf 101716973740197) (lf 963872585442574394) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482329) (lf 963883578008715342) (lf 16443482329) (lf 16443482329)) (node (lf 1711436586065756268) (lf 675618015739559950) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 963883579015348302) (lf 140752253927494) (lf 14563877013)) (node (lf 68723570860061) (lf 7896017207143898185774) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 126451354222688) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 972858889681436692) (lf 3195157) (lf 3195157))) (node (node (lf 12148088997) (lf 139646433427463) (lf 12148088997) (lf 12148088997)) (node (lf 118211393167559) (lf 837768494254080052) (lf 118211393167559) (lf 118211393167559)) (node (lf 893003) (lf 1022435872735952918) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 846761398649716762) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187973) (lf 10603429893) (lf 1153035864822644772) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 125351037190172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 1135009369001033786) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056403) (lf 127558583386206) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 927837185984806919) (lf 936849883871707192) (lf 14027071633)) (node (lf 4228325415) (lf 112160790216780) (lf 4228325415) (lf 4228325415)) (node (lf 52232775721031) (lf 113257751642190) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 7674638246268285353998) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853578) (lf 117656670437462) (lf 17181671518) (lf 102265185853578)) (node (lf 8523341871) (lf 837765196256067630) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 1135032458745413732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 140748227002390) (lf 3522845) (lf 3522845))) (node (node (lf 2751782949) (lf 810743593928343580) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 927840486801653812) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 124805711134758) (lf 1958059) (lf 1958059)) (node (lf 3440987) (lf 140748495519780) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3506535) (lf 936849888300892216) (lf 548899)) (node (lf 8560118009301034123428) (lf 1035926877187244060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521091) (lf 1026919678603984948) (lf 6107521091) (lf 6107521091)) (node (lf 1957999) (lf 1022418282294476848) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 125353386082332) (lf 1153025969352065062) (lf 11476770955)) (node (lf 7583703081) (lf 8053981212) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 9371873843126332932172) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 936836692819181580) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182728842672787832836) (lf 1135006070465789957) (lf 972880879913992252) (lf 10182728842672787832836)) (node (lf 12416614568) (lf 125354929586266) (lf 12416614568) (lf 12416614568)) (node (lf 1777753) (lf 1035945570093285462) (lf 1777753) (lf 1777753)) (node (lf 2105596) (lf 6789095454835348815892) (lf 2105596) (lf 2105596))) (node (node (lf 720663361889681550) (lf 8926396512) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926021685296) (lf 95663954804782) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108608413863) (lf 140754333827084) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 1153030366324899862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 104464342827070) (lf 7158066364012550996100)) (node (lf 12684976293) (lf 927853678659469340) (lf 12684976293) (lf 12684976293)) (node (lf 121510062301387) (lf 918836586081779770) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 1130517868430622782) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 102265185673274) (lf 7969930285327948841008) (lf 1171471)) (node (lf 12550824083) (lf 1135002774213197870) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1035940071998275660) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164280) (lf 936825694615896076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 140750239809598) (lf 1677910037)) (node (lf 105015911276699) (lf 1144039660281905252) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1144039658134208602) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 990888684977258516) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 126451891093511) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 95665565597742) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227529) (lf 124805308383252) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195205) (lf 87971265757210) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3441021) (lf 140751985180760) (lf 1630343)) (node (lf 1062952877965000844) (lf 113257751363612) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898132620) (lf 963872582892437562) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 140752723771472) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 10604290160) (lf 846777891324133432) (lf 5435957263)) (node (lf 99517816152213) (lf 1035930179480633402) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449493) (lf 113257214591054) (lf 16443449493) (lf 16443449493)) (node (lf 14020088513050675347516) (lf 8559982882616152113166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269787) (lf 1026933973664432206) (lf 972891875030270032) (lf 1269787)) (node (lf 68723570810909) (lf 810743597954924590) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556818512) (lf 8053981280) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326229) (lf 140747421237268) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 102265185058844) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 7600977391653600460852) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 124805308432410) (lf 811083) (lf 811083)) (node (lf 3178833) (lf 936833391197290522) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253521) (lf 95666437472284) (lf 6789194543922755797030) (lf 1253521)) (node (lf 105015240155303) (lf 138546787336220) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 1026922977675739194) (lf 114912858267791) (lf 114912858267791)) (node (lf 1728691) (lf 140753059471464) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 972878680890736696) (lf 1543675923)) (node (lf 11437512784544570687526) (lf 113260301647950) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 65426915254295) (lf 117654187360342) (lf 65426915254295) (lf 65426915254295)) (node (lf 14093884496544365527102) (lf 1153024868229808142) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 33537051025429) (lf 117656804786262) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 7896125293534955274286) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 1144040757645934694) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 990883187553255446) (lf 3260709) (lf 3260709))) (node (node (lf 3288670245) (lf 963865983540641820) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 963869282344288308) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 124807321747518) (lf 2056363) (lf 2056363)) (node (lf 3318163) (lf 891803996422455334) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1044936279357980728) (lf 1335429)) (node (lf 3154468875) (lf 1144013269854748700) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 9298194940028278063156) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 140754334122032) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 8053293061) (lf 1153040263003439142) (lf 13624270987)) (node (lf 11879702673) (lf 139646433427484) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 963882478497087564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 1044923083876270092) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147957909) (lf 918836587491065914) (lf 1153049060572987452) (lf 12147957909)) (node (lf 101716906541208) (lf 138549069316186) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900407449987498056) (lf 1144031961552912470) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 855771900063236116) (lf 3260675) (lf 3260675))) (node (node (lf 855771350710796430) (lf 1035953267547095140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5033730115) (lf 1144009971320176686) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 124805308334094) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 1153040261929697302) (lf 3391803) (lf 3391803)))) (node (node (node (lf 565253) (lf 3375481) (lf 1044942876427747396) (lf 565253)) (node (lf 11879620749) (lf 1026932871938015260) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 7896134307331279798330) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992432) (lf 1022431477910601798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593105863934074886) (lf 113260301967438) (lf 972874282844225584) (lf 9961593105863934074886)) (node (lf 33538930286613) (lf 98966650437684) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 1144026463994773580) (lf 1728659) (lf 1728659)) (node (lf 1024123) (lf 140752253452300) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 927853682350473292) (lf 140750642462788) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1144040759793533030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 138546787516506) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 8560117993903508357140) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 8053981191) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 1144009971320422446) (lf 15369609413) (lf 15369609413)) (node (lf 128108541542600) (lf 1022431474555158548) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211591) (lf 1153012774407028762) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 3359103) (lf 17181179998) (lf 598033)) (node (lf 34637904994347) (lf 117654187327516) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232238784583) (lf 1035930175722438714) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007267) (lf 1044959922616074328) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 138549069316101) (lf 7969849224932702535736) (lf 9731956877)) (node (lf 103915996881045) (lf 1144016570537721914) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691524) (lf 1026933971449806926) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141304224653501) (lf 87970460450830) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50031738707987) (lf 113258624122958) (lf 140752254009424) (lf 50031738707987)) (node (lf 16980091061) (lf 7527109347266800336942) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 139646433427552) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 747685509140365334) (lf 3277079) (lf 3277079))) (node (node (lf 88859811084653856798556166) (lf 10603937820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 918833287546896436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1130517866014703642) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 1044956070164627482) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646745) (lf 98959536390151) (lf 1153018272770555942) (lf 1646745)) (node (lf 131404458762415) (lf 7516979228) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416656582) (lf 9371981919621785370682) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121131109) (lf 720657313635139596) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 95666438078510) (lf 140752253812792) (lf 10134659219)) (node (lf 11437512784544167936022) (lf 113260301844558) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311441748119) (lf 117655797973078) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358887615) (lf 1153029266276384782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279055281468424204) (lf 8926265434) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140200551768223) (lf 7896134300734210031662) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003056068993060733092) (lf 138546787582064) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359023) (lf 6936804516513626652694) (lf 3359023) (lf 3359023))) (node (node (lf 7046832169) (lf 1035923578652311580) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 9298122882434240004148) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 124809066578008) (lf 7584194661) (lf 7584194661)) (node (lf 3473761) (lf 140748629737510) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 972880884343177276) (lf 1335431)) (node (lf 1532075) (lf 102260621656092) (lf 1532075) (lf 1532075)) (node (lf 1679437) (lf 1144013269855305780) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 120958628094008) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 138547525812252) (lf 1153022671488221232) (lf 1155085)) (node (lf 3959857203) (lf 918829992099020846) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199944) (lf 112157702963276) (lf 114912791199944) (lf 114912791199944)) (node (lf 974951) (lf 990888684440387596) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 102263641817146) (lf 936853182406590526) (lf 118208171548823)) (node (lf 94905178124558541550665754) (lf 10604118112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 125351037239386) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 972865490375082004) (lf 3547567) (lf 3547567))) (node (node (lf 10805821584) (lf 1135032459349426276) (lf 10805821584) (lf 10805821584)) (node (lf 13624729795) (lf 1135002771931267118) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1022421578547707918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 1153049058022850582) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3473785) (lf 1044943975939375174) (lf 1613957)) (node (lf 15906250893) (lf 1135019264605519900) (lf 15906250893) (lf 15906250893)) (node (lf 121510062301325) (lf 927843785336537146) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 1044959921408114758) (lf 974965) (lf 974965))) (node (node (lf 113811198828687) (lf 10604306522) (lf 140752253747248) (lf 113811198828687)) (node (lf 93091568025198314593337364) (lf 1135006072748081204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352197) (lf 963883576398102606) (lf 14564352197) (lf 14564352197)) (node (lf 2072827) (lf 990873291411587086) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 112159112429644) (lf 1153035867104346182) (lf 12416393367)) (node (lf 4094124061) (lf 138549069316216) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701903) (lf 1035953265466703968) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 7674701299961603538964) (lf 3244303) (lf 3244303))) (node (node (lf 10773348921001831055364) (lf 139647037456496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98530627489893313900199942) (lf 7896044232040197341236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541313192) (lf 140752723279892) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375437) (lf 6936804518712649908250) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 3473791) (lf 1153018272636338212) (lf 1187975)) (node (lf 34637904994319) (lf 117655797940252) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 1026922976333529146) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 127558584336488) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 139648581034110) (lf 1153029269094957112) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 112160790020172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269451923604) (lf 1135020364117311566) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9445872513900345131196) (lf 7305658328797149446158) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102815008776331) (lf 1144027564110495822) (lf 120960775340120) (lf 102815008776331)) (node (lf 4228341807) (lf 837765194645454894) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 9298194966416557129828) (lf 1859747) (lf 1859747)) (node (lf 3244315) (lf 936836693490270230) (lf 3244315) (lf 3244315))) (node (node (lf 1035920284480454790) (lf 10604118044) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 7896134304032744914996) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 137999044821018) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 792723705108496420) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 102258473926663) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1035953265466703900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416623758) (lf 1135009369001230394) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564533) (lf 720658413146783756) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 918833285130780677) (lf 7969849227131725791292) (lf 10403111059)) (node (lf 991289) (lf 117658348159062) (lf 991289) (lf 991289)) (node (lf 118211661586583) (lf 1035945568885276758) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118619838) (lf 972855591146553358) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88521357582479) (lf 9060614234) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650795946142) (lf 9371873826633658515502) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273252903) (lf 1022395190134030348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 846759199626461206) (lf 3244337) (lf 3244337))) (node (node (lf 12416524455) (lf 1144009971319816220) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 98964100300852) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 17181728928) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 936845490254381104) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p36809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc42a752898d861b7c32d8330a50f21343f9528590921f1e42c87c6a3e7155c8f952838d2e1864374528185120e3a93fc3bd0b01486e3fc921aa46b168c31b481784120c5a3f2c7e5102e48d23aec8450eb949f6394805ca4f7081c2df52798d860dcc38052778e421ba240cc6130dd1175640c85d4a4eb1a9437d52738d6e1a64376471b8e36212a8f8c4870c711c8635d885710b61c8438d88490fca47c42e386cca4e31b0c372865b043e0cda902c6bb08161804902526f844617ca936c6c304460dcc31687030cc60ce2935c0bf08f949a61db8448a4631aec3fc92312435499e2598506a4cb196c33784daa4c71b0c11183730c5a0cc43318702a4631f8c37487210c7e48c2930c8590fc5486e35d852b0a52172c90d525f8d721bba92ec07300ee066a92dc7f30a9d4966425884d0f491fe635b885710b61c8438d88490fca496238ec71d0ff1496629585290b8e190c363525781fe04aa92ac6132429494e1758f9ca4a30d94897524f8d06136a846c1d506c64232926c4b5096e00ba285c6c306ea1c0a282c50b0cc21412925c6210d721a6c1b786eaa493106c20c802ea48f1ae43639245a3ee490e35c86970c321baa920c20b0b7916162ab8584a47f156c31383d10d4e167a91ec413241148ee1b986fca47308040fd8572a46f156c2af81dca2ef45dc37452358a4e192c2ea48158e4220542ea47798baa099440b884d0ef148ce38e87eaa4632124363522f8c0248b62a286b924561b1c42487210fc6215c8cc522b8a8a103430f86b90c7e190c37492250a4d48a642687e4a44f105c20a802ea44b12943f252238056058a1d1c67101360e8c083802ea4430d54305824aa43f09bc14c521da3ea217290dc6470dd148662ae855f005d485e34c85470dd11f0e41287c2a42b1a6c37452138c26484635c869b0dd5483e31b920d9096213440f520ba2de2072904c60d2389481e20586b9240b216c38d87e510ae1c8442486c70c86149a901c61324031ae437551ff8ab21a043018572a3fb1ae41b286eaa3f702fc1118371050547e62ac8607238947de8f388568ef71dec8fac83d10150c4618885d4a3e70ef42c251f18d76149c32186caa3df0a8418e42598b92174c31c825908c947b610a82a106491ba635c86e8a3d7120c31a47bf8a4e10a43f188590f7d47a63f191e790b221228f2c6b90de24794134477d904a1df28f2c77d104a217a8f1c1db0c52077a8f0c04d03b618a48d2472990361ca22c4c39b07a909ce026858904e60772171c03d03f606ac0e642d985b2196c17151df81ca068a8eec04d03fa09bc0ed40fd81fa03ec33851db854e0cc28ecc3f508da128a8ebc6630cde140a8ead1d51ff207e480251d583ea07dc80b51d387e20fb482351d18076051403d45938ab6164c2f951cf840e16f28e6c68b05b9472e027839f08260f4a81bc5590aba0ee281ad035206e0f9c82351c99be60f846fa503587de0fac81a51c787e60fd422451c58d86087c2f951c38c4e470620985f2a36b086c8da51b7809a46da8dfc1f703e63f7a8dec0f9023146ee1bc862d06f946e607c8145023146de0ef802d07ad46d63148280a367013c1fc807aa36341643199048a35f156c36086a30ce146b6168830ca35703e416a8118a3531834125476b908e1daa8d2c1fb2349469e0a481a0a34b01340d581dea34701340fe81e08f6b01741df8723108a1ed2367c72110921b3a8c7c6b70f2a1e74390871d10921fac294852b0c86171c3674d6d843e09441258337011a03840564d5b8d7e180c34086de9a63100c03d45c58b8a1b3c42487210f2a20ac18e85d10ca117162e285c90ca20c74417883d0f31067e0cf8d30995f18bc24049a990b21e524d2c8590fe1129638d885a893f127c03984a48eff121420484288ec70f2c0174715890a153a0cfca891ade067c39087a310921c540a7815518e21b0c35c91a3043e0cdc1aa918f1ad91c566b78a89033e1c843f887a30ec632bc63885390d7226944d4833f06c2153c2a6817502ee0e3c1c683ed026e034c0fa805d0e4e1c543bf82930c4208543779189064132be6b78a89033e1c844248caf1ab635b2657cd6f1512067c39087a30d06468c1aa86c30a721ae48bc835b231a216c38d87e50a56102c65785310c121b928d1c2a718260d241b291a185f60e328cfc6c306aa182c36f419f8a72215c3f186b90d361bb4374835b0b96067c295815518e146760c88275031d15c62ac8570a3371d5441a873ea3331ae430f840d0dd2191c293519790c61eae1c7871f8e3e1eaa8cad16f0fe145fe36685c90639356e35c917f0d961b34339867d0cf617d43008c131ab632bc8c9c1cb232315641db8578a31f0cec365867d06a2304a8c6c6b923171a6c376518990b61e5e4268796a30f0a7c18e5185861e40628c1c4850a9515462878550a3030ffc2df517f869a2a228bec6b90fc61f94390871b1092216c36385c30dd1067e36186b90dd2067c2e586210a562eac0a78223067145ee39d88450f9d45e6361821f066145de2ea885b0623213440b430f862201d418751758a261a4c8b9c679060e1ac28b8c7a322df216442b516d8d061b920cfc69b055a26ac37686e906b60dbc307861f16622eac6728223017e0a1c14181fd03bd06760ce806f033d0f6e1cf83da8b7314ec20483bd08bd16de2db80790b71) (ReplayFast.packedGroup 6 0x16062ab8580837f00d40df41bd806a06f21d4c03707510eae01b83aa814b00c405240a180620282051c0310145029e01880a6823b010c08e411180660442058c041016102d602080b4816f010405b41d7808a075a1d6c0370759070601a81c0821f00cc08743c1808e0f021e1c04707850efe02383be878b011c1e246ed8d721bb22c1c5570b051f0642687c090032134400472b90b21caa3fdc859100d1f5642c87d48f1721643c54011903600423b7c81b0edd1cd640d87348f77206c409474190361d023dcc81b0f751ec641a87b08eab20d43aa4749906a1d223d6c8350f711e4e3d687928f131eb43c447678f5a1d9a3e2c7fb0f891d963fd87648bab20942ea4803904a208a3f7c83d10751e1e41e87868f6720f440147a18f421eca3f0c7a10fc11f4e3d087d28f7b1e843de47818fde1e023b9c7ef0ee51dc63f787708e27211c38947af908e1eba388c8450e21194641986508e5b20c4328472b9056194202ec72d00b91c96395805c8e471c9402e47178e460172008c71700211c6638c80108e271c4c008431d8d7a0c72192c6bd06490c7e35e831e86471af419146c78d6e1b1a366c6b70d991bc635c86f08a571aec295452f8d7614ba293c6bb0a4d14a635d85288a5b1aec29645678aaa159a2b4c5550ad111a60278468a62b012498a52c180964b0293cc62d24f149d6360927484e707f413951e183f647828f1c04d23c545b635f916ca473156491c4589809e1622910c21f244147ee31791faa4af012c92b52178c3e485a8edc6c323b546e601d91b8a37b00ec8de41db809a076a0eec04d03b9077e02681de83c701340f143d7809e0f5a1eac04f07a90f4e02783d287b3013c1ec43db809e0f6a37fc6c10dfd1c0636087008df71b0437d47038d821c0a0f0c04d03c10ce636183388dc31afc37040ad807202b20dbc55f036d0e962ae83a4823300ec08c40c5809203122cfc55b0b3d04960258124824f012c093412b809604aa094c04b0251031e02480c68183012406040c38092030a091c04b024515ce2ac85728aef15642bb459d8ab616722cdc55b0b3516662ad85988b2f156c2cb41cd807a07321dcc03f07710cc6361833086671b0c19943358d860cd219bc6c3066d15d62ac85748af315642bc46e58d7e1b92371c6bf0dc51b7e35f86de8dbb1afc36e531980924c6262dc6b718b54c4635b9310a46f013491b5037807e40da388c71100214ca60609327812a025c2f953258b4e0bfc87d4e7f9cfe3c240b68f52a64719c4084931ea64317ac11382250ce212ee25c84bb005d4c7e2f585e9013a486298ec02b0046107298dc6190b054c6606e846b26294c5e10d80dd01c60a048d2824c88d311a41cf83d4a62b025c0614c5b8d761af462d5313964614e458b53118d761ae469e530f809e1412986c55f0bd60734126530b9dea0974847530989661372983c41b017a0272982c14b03454c0e0a6830ca237104c23e4ef39de6447c22c911a9d973b2c739816d1d794b9600d801d02c51e7e3cf87ad25c91b3e35b86cea6030ef48a252ff8aae187434f92fea5fb08541b692fca50f154c425d28710954bfe0ea8582a5fb1884375c6b70dd54bee33d85fd0d931adc36452f9a0ca3cf415c90d2a5ef05b46e75171a2e20e32922c36524894bd610a928e8d971adc3655187842a461a979cf2702da3a62978c22b0be54bbe7938e9902da3eca976c2b91fcd479e25685430a511bae36491e70dd51f2e41287ca9d13150c37447959d1205b47d246cf8d9e1e52975c8550e3e0e2a922c6b7248a1b22974c29f05794b9e1588670a5cb218c92152e3a52a4b8614e82fb05dd4b363be879a8eef21643bb50dfa59a0172831d0630ac6437a96fc9a90f45202e01d803f0aa213723f1c7e310b21fc42a54805901620f43e4473b904a2012059c041108a1cec05952dd808202ca96dc6190b011c9e41a872700b91f463e8805ca55f017495781bca5b3200c41e884ea5af09bc0ee52d589f60652969c7d90ea321143a852d1901a1fa2416c84d105a1942967c4ed128d1f6e3ed8747908e1d1a966c7310e494b2e077811ca5934b2429a85370a72332a964d2c919c2150468352c98a86151465f52c7999a151c67752c599f614ec66a52c38a7a14fc65e52c18282048a95fcd591a4e150c68252bd85e24aee42e878f907a1e3a417c83d105e19423c2c84d0f091f7641a87dca573211439d52b7901a1e6a398c8470e614ad60a580e500f54ace073807aa563010c3a9811c99e314e467852af8ed61c92394c05d0e521f7a956c2d306b11f463e88726a5571f743e8c8350fa14aa602482868edb20d43b649a39342268c03d52a781ba01ea952d17107151fae0a6807a82cf1a642a184ad0a521fac3fd879d10c20c842e686f082cb059c011816489c30c8494e852e89b3136432c84e0a547039c0d092a180ee129a94fc2af055a489a91dc6c10c5a48ea94ec79f0f5a1fb237ec6c10d46189437e518b8d7a0dac8c549a58a9e26943f146ef8d7614e41b086ee8fcb03940d047d7907a1f5a252c4a50fc94a6e899856320cd1f363fd87cca2ef184c2a1869922ed4a663d6879ea52f100428252958f222036412880ca3df1af41b591ee90af0d9490946eb90ae1e5435c86eb0c920c72949c9a910914a46144827ea51f1af41ae91eea51b12b429a8526a517)) (q (ReplayFast.packedGroup 6 0x3c9aa62c0e50532530e03a81a2a97b4e3c98d93350d4a1bfc86190b5200e122c2a490bb297a530606f9304a97b42fc75094bd033a05f47de816d297f132479854bd8296292c0d189ed00e207840ea9076a41f17e4907549980fe526496e54bb8a1e401c95180e70302129c1fa8504a97303a425394b780f20a62a5ad3ff24b21c462fc867d06961b22134c3ef0c6609941348213042e033c38854b390061ea2a58c5dd0be2092a220c60b0d0a1b92218c431088217caa57c20d283952b625f84cb0ce152ae082808d29530cb40b454a7820a19c2a52c0ef021d528e0d781cca93b0b3c08c474d83f6076a39bc56f0b81016e02c805700b606f43b8874d0e6e002e08680050141001e02c8057000e002ca4e54a189f6049aa4fc58f0b7d52760509441021d526e078816d021d5266a4780a4a92f2e842a28b8ea92b023405654938ee21d32a48c07f25ba028ca47c7310e795236086944f0239522e0378522a913022c06b80c2a90f48048c4d18906391d8e25d94630a0604843b1548584060732907d20f0d8d520e924944ca9030a7417d82bc8ff314e43fc547f86f602fc1be547d8fde1aba9c6c543271913ce34985130a6a13caa3dc68b249a137268fc53d0a86347aa3cc5c3240151de3958836a8eb1a848d5c2a1235551ce96c85648c93192418e5471819a3ffaa37c08725b93b460678ed0a8db00cc01b80351e5151ae0a282e0a8d301dc03c8314a8bf01c4a2f546780e201bc18b5465827e0c52a31c4bb0a0d5186331866f0a0d517e0378314a8bb01dc18a51ad87e646b2685c7ef10b933c66858cf119f9516e92f9459a32a153a0e9c1d30e21515610f9455233d515e10f8334a8ab196c19b5453a3ee1b3293fd27f0505514609e8128a89f1d1c3a9544d8c4e17caa25c08d02c551263c382bea88f1a141a982a70dbe177c19b5445890a3252a21c6750d95510639a874aa87f0a7c19e831ea87b01bc14c543b84460ce2a1cc621173550de34786eca86b1fdc2a754338c021b32a18c0ff024950be32385cb0a4d50b617d942b853a0bc2a14cc3f090a30baa13c5e70671509630586dea8471a2c33854218372159aa0fc6270d4e0f442cb541d880a1702a0dc29d105d50662e98324a82f17f46365415868a20d2a09c62124bd504634286dea81f12147d4540d8d2220baa05c5c90d91502610d8282a80f086c2f954058c5a0dcc381540383960b82a00cbd7090a2f9a990c2a72642476a9ffc34b23414ff61018298a7f70bfc35853f9865a19c29fbc34d204d4fd636391f70dd94f261a3815527914e46209862727214fce2e78526a7e318845d5416782aa059a9f7c6750d8d4da633e9368a7db072c16c53eb8276048a9f4c1cb0ae54f9e90e92fea7cb1a7c0ea92ff252b4a5417753e38aae1a7c41753e1854e0cca3fcc7f90dd94f7e1138334a7bb16842cc51938d0e464a9edc1cb0af14f661a793d78cfa1b2a9eac7ef0d614f4e3958848a7a31c9c39f53cf8cea4cc29e6c5f1049d4f2e150831ea793463c18f53c7828204a29e2c0df08994f0e9e18c1b068631ea9e1c34f068e2f1a9e0c1ff03c14efe038807503354ef603983b887471bdc37a83a323894eee03981a0a77312cc26d53b7a3d214aa9dac14906294ece1a686cca76301bc25453af854e0b729d6c6a50e05090e12185f2a75704f409153a98e8e1c8a9d3c1cb274b181c2bc53a38c5e17ca9d0c7ef0f311f46153867089331f4424c539fa4662184376538d8d1e4e329cec85b0e361b1a9cdc5fd0cf61b1a9ccc2070af14e5e10f91daa72b0894113924ca727070c125539187a211da9c7c6a30c4a1bea9c6c67522fb45f429385c70b961b1c8fb86e8a717144c2a65389a2de149c2e586e8a70f009415853858b420eec2cb5383a46614a29c0c50f0d594dfe8fb86c8a6fb0e6c1e9537b8d924de6949831ea6ef1b1c42492610a4d4dd631286a307ee10142cb53738c4a1a8c2cf8597040217029b8c4b309ad4dbe10081daa6db48a4293536b877611da9b4c34f0d914d9e1d487a100b94d9630186810db94d8e42386ad26c31fec41b535f84460a1a9aec2f905b51cb6919872ca67b180c99e535b812603029acc71b10714d5e1028314a6ab00ac1ea53538246141a9a8c2d1061d4d3e33b85a50d5d4d3610685bea697051408c534984460cc29a3c559076e13749a2c0fd02314d0e1db84d6a6831d4438b533f8d0e15c299ec6810ae149a63029268a677024c061533981fe058299bc40b10454cd63169274a66718b438053318c021b1a997c6050d0e0edc2b845b9890a16e2996c6752657180496b91e90d8d4ca63e587e8a63718ac93a53178a26458a986c6090a621b7296dc0e703354b5e25692cb8816149a946c40d0a4d49fe06c807aa40f144c35651ed841616fa8f3c62b0df51f263e487d709e511e62f28478a3cb425c2bf9142a35b0e6c1eb47118e221c5a270c6bd09c145de35c917684b3188c12c47bf8d761efa6b6c6c31ad946ae35b85c4a2ff1adc8bf519980924ca28c3c297262d21662ac930c82cf1af40b3484d8c424792423c69d24fd21162fc9206907b15148cc45b98c3616e241dc557263520d635e91869067010c96548318aae4b6a415c04d25ad209635c91e690471aec946481b86d247b2409c1452355201e10291ac86431af419045658aaa1592086c0330219) (q (ReplayFast.packedGroup 6 0x2cc2918075029a050484bc1e111f3406484b8f6681670a345c2828f052202cc2548413083e11546ff904f20aa10fc21e84371d3217cc81c803107d247940f088f91fee04b402291c50e2e1c8c1bc92b90e6202dc0528ed9010206247d951e5a3ca4e642db51e5851208740f191e520320c3c102825305a613728f2c28905f20e1c107822f204d23e682785bf062a416480c86ab11f223dc03d40b380e201bc06e80e316fa16fc2918ed91d324164827807f006202ca5c2c3d9094e52ec03785bf0a460c548f28b8496fb01c4037831520311ed63b688070f6a41248d88549080a413a3dac3dd00f201dc3b68291051e201c20083f507f62df418a9019209e410481c91e50272011c1ca80370f69479682784e720812df6201807900ee1db41468769271e14ec29b8b7d062a2e125bed4d315f91db64038769271e1db429d848b16fa01dc03c91e529a62c1c18a8b0305fe169c875840321f52df63b684550ed24e3c1ec8b7d094e03a406e90ad08ba3baa5bec76d0916201c824476d900e1db420f848f16fa53248f2c07300f20a648034b7d8eda123c403876929a6535403b8079062a04a4824840108060fd4803862d0e02534c9c7826f16fa416480c8f979ece1aac2758b0696fb45947cb914323ca2df2a6ac76d091e107c40394c9a00e41245bbc0e909511db6403876916ee1db2a61c43f0951343e07184a696ef401c0708b77209215248278d0f0532526603c943d80ea148a687d38f0c5a534c380826f1fee343c291814d028240641758f669a1f01dc20283f7025241648208f670afe2df62788b0296ef03846ff938f0d822ddc31694d30e0209bc1358ff7086212a420183f508024164820904f0afe139c5814b7781c21b0414c94b9045a01e4315843109511db64038769271e1db40648495200e3a6482480cb1db22df414c94b900f201d410581fd041211bc29190591fee40648208d0f209d1db64038b770eda5262951c0752879425e1758ff68edb201c74c80db16fa0a6410481fd040607944038fe71fee40643b68733014a01f404080c501823ecc31581890e011db63b681a729912df631682750e012dde403900691cf05240d1480796fa2ddc47390970ed24e3c403807300e2032407280df01b216fc95194c3051a0a3c31991511d623bf4018807f01664ed487540b380820fc4355813917121c5c29d80b2900f2ddc47390970ed24e3c40394d529ba068a687c4e70d5615fc68754dd80ea05242df829929864a8c319828d22a244fc87584e70d562e22a6ad38f07b20f5c3158027073e1c0423e818301812dde3b494d891cf425c3b48b7702963edc0398079080a068447394d30532430a5bbcb77212e1da45be915b22c6123ca6292a3051a2dcc2898b6e96fb534c0ce4b77a12e1da45bb8255051a5364a6292a296ef425c3b4819d29aa534ca62860d271e1dac861915b11ce122c2db8b7716fa1a1c1db85790a2607248b194dd26095356315841329a953769c7807301b23edc2df92a311ce1dac88dc62b2235536e329866109b553660a58fb729af01cc0d154d588fa060c38054d38c5a0ddc38054c3a2ba15248b254bd8bae179422752a3a18642ec2a490b4a12f1da49c78f550c56479c38086530cc2425c1bb819ca52f1834a03509781ce4a5c14692a3212e100ca6185bea12f039ca5e8fb7034601d40a4813d03c243c47cb82eb212d52f6073807700f20fd420081a1062a450c8b18181170a4c962788f96a547039c951880709514a8e073849b08264a8c2df85b700ea081c30281a10af2060c8d68480a547126c07394c30a1e039c9da8b850a2623e447b807b0286137421b84da970b2e149928b88a52f039ca62819d0346060403a81491eea078484f82eb20ed3ede0a585229eab039c253880780ee068a3b5c76b0a6a14ec5bc476b970214dc5bb4769a6361a9437f876b0ed24a8c0738181094e0fd494b47698ed61da4146828924ea179c2eb86a50dfe4cd498d938f1f6e456ca5e819d03023e541ba8f550a6e2d748d289f1067e425488682eb21d605244034fb78ed61da4146828924ea179c2eb86a50dfe4cd498d938f091652f47aac35b033a27b41ba817d03022d648d2833f16f205547aa93cb1f6e0baca68c9a9299b1e8c1c654bd849a037c0ce930503460604282850700ee0e841ea476b8ed24cd498d94bd0ed65332473d15b11cb18cc8b5476b85220a3c146904920ae41548d8848b092615241068201040e2394473904f20323fdc7f381a70ed55336a5e8769271e412482b91b10a92413c20285bea997053418a54c78ea220caa5ec76905220a3499a931b093e107ca5d94bd094e03740718ed91d3201fc052872f257202c2a5ed05708060fd42009059209e1414a3290190d562e5429b8b7ca97701e403884a68ed31a9437f933526361da4a5c94bb2176100425380e7200d1da699a94bd0ed21254a654769a66a1a9437f94bd299a0d6c93a860f298e123c2fd90490c72039441482990e3e01d40f2820303fa0e441c781a120ce425415a817d0306069c0de8fd31dfa1da4a67c0870165533624594cba98a4122a63d335297a531ca629054a98f531482b9049298a124c2a4904f298e0a6407080db29333a64a4c8ed8a98f0794104820303fa40647f38ff7006a069c022876ba98e1c8c3b594c985f606f2a63c1350992) (ReplayFast.packedGroup 6 0x1ab441c9229259627ac30485310dc54ba61aa89fb0c164ba2aa7c5810d5a0eec2878502aa9b27ec8ee89ff0d4a553438186ff0bae1c3c1aa92e8aa9b27ecaa689f70b4e18448ee89ff0d4a1a54252835b06ea0bfc357883f106e20343c585810776140c286821f02364b0417882af01fe0a7419b835113cd55368ee89ff0d4a18944e5c50b1395552e1e8941f2a7a14342cf92c10402552601481daaa8f3ffc8148385201d4d8e30a85570b4e4d8aaa2c13f0251550e3fd8848aa8321444018634a3bb47744f9553d87a21a9c2814e898d323a22a92c607049d53fe204845ea7d316b435651dd8d3627ec30991dd0dd2216c38d94ff13fa1b9c38683551ab627d42d6860b0c2627cc9f486832a7e1b7c4f5953d2a4954fe298916caa7b17d497451c38ab6470aa9dd16f2505544e94c8863240146463439190aa2353dc2b353e993e620748b79510a7b753dc35652e9894a1c348b686d125d2279c9f493db0372072c4fa85f70ace1ceca8953dba2da27cca9f93daaa531ab49b08580a9df18ac23b53dba7b627d42fb92e913ce4fa48b686bf10de21c4a8988030c6a18f42e5860f0c22185414494ef13ee27b4a58824b04a627ac2ad86a3043a088421f9539005e0f3423b53dba5d2279c9f4916d27b654eca8995291006170c2fd863b13d60a242218252aa7715cc9ed83ff0ab227cc35f886f10e2122c24789ed13d618ac20983b1088617cc129821d044247b401786a32a730aac07e82e0aa534ba44f393e922da54eca8953e98b4216b49f452e9a2da27cca9c89f525d216842b883a70a6227ac24785fb2a521f0ca8952e9a2da544c97485fb2a794ba6a9c89f522da12943e188032a8206e4aa186350c7a17342e5860f0c220a244fb86a30a6227ac214809f049e087c4f4829f067a4ba43c189a9063a0d6c3815543aa7e27caaa0c9f30af254eca9fc48f2a7b14c44f5553b874e200c3e186350c7a172c144842704a6110c4f55539a2da27cc25285ad0bee14c44f5848f2a261cec40185670c6a06e42e594eeaa2727cc2529512a9df1f0c40184290c7a027ca775537a402173418e55358d5e54ce3f78820a5d30c1c974553185fe1abaa97c5ad0c6d4fa69f489f4aa5b342c900552b860e0a7c41688390d5d548e14e872a894b27cc2529522aa3f4a34a8ed23310a61b32252c4a50c0627d433b89fa894b12944fd5519816627e2252c6730cf2279c25283570dc953c696f838a894b19e44f383570a6227ac4f8840b0cee27d42ac867913ce54644ff86c10c8a190c339886f10e227e42fd848f2a3e14dc29a89ed139627bc31586a509661c0c338850b06b60aa415589e9249217cc108951d0a5a129418e94f10f3554762fd951caa3f123c2fd840b0cf2279c321867325965476a7887e8aa3327e4a8e89fd13f6477433b89f50c06547c31f86730c2617ec247881910be200c31a85a12a3215caa94c427081627c2a93c6130bf654962478634aa4754744fe551faa3e27aaa90c5a1051218daa8fc6732a3a27f430489fb0cee54648c889f4aa3b19d44fd551b8b424cbaa8cc6770cf227d40e589e6aa2f149c919886106ca1bb2a89c83f2a2627bca8ac6930a264feaa89c6a505fe1a5435785a10b5a169c4fa89f70ae618942cc92390356076aa88c6130d1e1ba48eec53913e1129618d86bd06760d0419e89fd13ce1a0c220860b13e627c420584a513fe27e44fd848f29e21fa441f933713de12cc35291dd13ea072c9ed8573098a134428382d9027e083418a51dd8d4a0cec2aa85ad0cee5444410881f0f661f0418885670852183c30a86110372027c38189ed13ee094412983d1043a47742cf55118cee16b431e83872a1f1a5435754f18e761f0c401842708520e9c04f93db13ea16b433b863d29e2159a252c40b094a184c4fc44a58a721af425286eea32718348c9535d90be217439d87ef0ace1abc0dc935caa1b198c16d550ba9d2217aa84c3b70c0a15e416b84deaa0f0b5c26c55058bf24ecaa81c1cb0c0e092aa7fc5f9276653faa80c801103d51f6a3e885ca9ff17e49f789faa9fb16b42b394f70d5d53ee2598522a9f316b42b254f7900220e2a10c73b284153d60a592da908b184c29c88450dd153ce26882d8a9e306e4a77c28904a553b6129824f0386088401754eb868e1b32a74c8030c6d539e33e83450d9146568ca86e8a417482c37454e5876e137aa71c3410d99538630393e8a6431b0c99054dfa41618d20cfc19f1a8d5376408879305ed535624f84a901ba12020dec2b9037951361eb83d323965132a64c1270207040c0808670a87b022c06b80ad29120304006c4130c5e4a5a002c00d000a116496e9399877e47963de87429f2f03bc08844538bae1794226444b88a617742254b85888e10d42f94807855a089419b47b58c0e15ca3bac13f03fe0c4a2b5c57f03ae0f143de8774887315ac21c83b88f03177c2f8844e8edb00a401281688ed31a242bc447f8f7a1d6a23cc47908fd1c96312870285271c943c082928167201c05990568e730ea43d087388167201c3b4938f0eda1ed40599049236215248278b7da87a16fa059c769100e37fc3da938f0d8202cc31694d323ca413c5c2807100de2df42df81291f2e41628f2cdff0a4601bc5c2c4a70952104c94b40b38ed21db414687b5100e4e3c3608b850c56479c38086530cc2)))) (q (q (ReplayFast.packedGroup 6 0xee2ad4c66b1def195c26e4ce58c16195c42c86e50cd63b6c16a8ce51dee568695d8f0108021372672cedb05aa216467282371def37b46fe8daf1b0205cca614ce5840a3bdc2ad855f03be17842f484770ab637f46fa8df31bce37ec6f4863319c9562600d805f01593bde305865710b21b942f58ef72b42562412595a785aa3b6aac4c60b10b2195c3728ef72b42051410483149def013c2f5855b0aba0fd41eb8f0104a2093c01e820501d23bdcac4807aab47022c06255a18ab61574ad0946907a9568642c95a32b415696a998636ab4719b432b8ded1bfa36bca6181731b0208dc170830eab43182c32b88590dca17ac12785e10bd211f406b808b0a6202b2acfcdf71bf615246fa559d8eae0472672c4570afe3392acdd4c31cdd566603b95989c27390c3198e12a98715642ad94c2ab3301e418b558583020662969c11d25a61462a61d4c32b0a565e2d385ad14fd56562d18c18ab27032c93e55918ac63042495c13b12553b6e2ac855f1db5563eac68d3f0b5a351aac6c5a50b4e35023c1c9a90f05562e22480230159562609f865f0cd6141aac3ce6f1cb21aac71355858ab2156cac1ca890b4a2a02ac0c0b908f955fe2ad855f03bd55f62ac855b0b6d55ee103824caaf314d4a70c4ad0a514b8e2bf863315113c1e34f836325fe0754971487590ea21e403d487190de21c403d4959886e0fec1dc48599e0e1b641ab855b0abe182c6ff895929c2216471381a300ea04f46e681df05d63832abbc4ad27c555d61758dc0aae30bec5ff4f078cae182c1ab866b1bf2538442c8f070346050c26d54e180ce01a40d154c38ab2156ca50ca83151e168c54552c78ab2156c5088a0f0b46283295dc3fb01c610ec25451b790b61e5c18f4f0790b24c124acc9590292019c0d14f0181c6530a77bc14d00f60824102824c9deb038c2504edb840a0732764c67f0ac60af2760c6e725924b1a72acdeb1bca0ae46d74dcb9c7a39542768dca92b32164473490d841a0c32483c5590ab601dc03a85ba90b301c407280df10b11f7e03881a28f771034295477581d2129a394c6810dc916ce309868f2401165634494e089ab150c29c8c488793311c29e8c5480a3010c0288ec880ab1ca428c40538bae177c14140519b5636b40228ee3008e3be44ac859509aa040c02889831e01014648385610792011477187751dda36ac6d680471df225642ca84d50206163c783857b00aa014c35585b30f761f7c0289579024d241e1e480451dc61dd47768dab1b5a011c77c89590b2a1354081858f1e0e0b8c76d89071e021aac48695710572046476049c783660ac2483c0451dc636ac6d680471df225642ca84d50206260a26ac0471df2011477189590b1e3c1c2ca83c91b5a36ac32d86870eea0b8c7768edb09aa3c04a5684cf1dee241c76049af85c62676303857092b3011477180471df236b46d5895903be00a40d9899d09fe46dc093499d808e3be40228ee312b2077c01489831e02469476d83c90d0e1dd477684d51e0e0fe42de44d58d0e26743558ef7121a135415c8ec093070504a504959808a3b8c8d28edb008e3be403c807512b23c0427d83d70056049a4acc0451dc607fc77682011e0e01d41e486ab121a0ae4760892b81ee04621e4c0451dc6011c77c811b1b5a36ac34583c909f613fc780829b03660a9c4ac81df03c608040ff93351e0e3bb4355892b138e26bc34d836b05ee4aec9214959808e3be41e480451dc613ec7808f050b1e0f449c78f071dea07fc77686ab12b2271c2a289829deb011c77c80451dc6163c78383c9271e55e46d58dad0d1613ec78083151db23bb4aba86ab1dea0d944e343c9aaf20f2434580451dc6011c77c8dad1b5655daabcc13d1db101460238ef900a2015427184fb0a3a3c021e4c3c9008e3be41fb83f300ee1a2c26e84b310cb12dc09343c980ee1a2c0238ef91b5a36ac07b83c91dda0b2443243c9808e3be41fb807900ee01cc34583c8933b1aac2b1899c920f0ae42b18906aaef049c01581030b2a0f5aabac13d030204a4091810109fd0f260228ee3008e3be46d68dab0792077c01481b310cb13fc09343c99e02011477180471df2012c6d68dab0b1e165478381030d56049c43283c900f513fe27f85010ce146de03b8075236d55ce07b813b024d55c609d813f1d820ae4776530d8d064c32838c26320e155be0fe820b0b3913ce25684f2aadb0ab41128330aad7050c08c536f8b3e4dbc2cb55698af2081c2b84b6d891e122c5b65567828e46f2a7cc67729f1559607080e908994f1607393c4aac7037c2275195a32a1532ab0c04b0092065aaafc0e526095576256852ea7ab0d948c682ff27aa21724e5c9cb13f1556e2ad86a72845556626e844309b555463a08760aa9b0d4ca0854238966508a9bbc4ad23b94d8e25692e98d3245f2423c557108d272e4e589faa3bb1b1c8f4928c93ff18ac28549cb93e647744ff92e913de144c4e58693094a18ac31289ed26c627da974c4b325d1272e974866123ba272c4ff52e9894a27c4aa689ef095a4ba44fe85f92aa24ddaaabc71b0e2155464f891dd13fe101c205840d13d627b431595510cbe4822aaac6930a26554e36393590d5955468ee89ff13e210344f6862b13954dde4f9853526ed4ba697489f12a9a27bc4f98535095a12944fd86930a260d546ad89f50b5a) (q (ReplayFast.packedGroup 6 0x593a9cec34b051a4bac3885211a73a4842b13c2ab2c4d59569bf9210aca71c348cf56518dce1c323edc1370fb5593e1af94f12b5d593694c88550d95592e0aa852aa8230d5ca0856498a8a14aab23c5c70a55544e1b081552a260c82b22d2250de1590e2e185c9290d1fae63d83691761166e10487ea8a3718a42cd451789fa049a02cc51700b2146a2bbc6870aed1e0e19e87828b3b1a9c2ce40b5801202d2b20c45b016d58fe2ee847cac7b08249518314ac7715bc0e643a98a92116c24b4003806e1ec439380030751016e2f385f10901001e003805aac73039c0d1563781c610fca4a5635a6e616dab19c5d70bce092ab18c0e7260958be06e80c49a63082c6984099813602642f9562d81ce12a2b15c58708da0f52a63c0e3298d58a691c81deac4f0aa40175625841617023a6c1ab0e99588e06e84a08f070a7cad78783057d4ace09e92b28fa31b0c3e8562186960c1c97d9359269d587e15482ab249158762048426a9170a3431b53d3a6d20a749e9428580e6522a13ec2850bce09f2394c6030e51586e8ed86850bbe1b92b0cc86324bd585e42d8797279511263068448ac2b214439d8568a677036499d560b81524506110809c9dff3bfc8a78459228157961f3839508ae5792a52c12f2949529e122960a820f041ca5356138b6e464630291908fbf01d43ef55f7872a57da218c4310159584601b83e724f9583e00e8015028e100403d560d87ee01eaae3c0872b8d57f60718023298f10ec05647d98a32531c3ec55ab81c656aa486c16d0102034c86f95fc8e73109439c95fc84a7053448642498492177c129560b846217caa3dc023003a0054014947aac130acc0885607829656ea3d7c17b28790eae3d783aaac0b163c0ef55fb82da57eab01c99d0399580622180acabff037c056456d8d1615b2afec0d3084a028aafdc081014557e635295b2abef0f841df55f5841a01eaaf9c14b2be303640d055ef8bba1202af6c0cb084a116ca48543182f250c2af5c07f01964b72af4c0ff024d579e04580d70159579627883beabc752241b895a2abc3081c8d948df81ee049a46ec8df11ba01eaaefc62b0e0157762008522abb7005400e807aabb306bc15855d78026006c03d400b8e62002aaeac39d0771574e41688090b095746023839526cd573e16381ccab9b0e6c8d683d32b97189c2cc55c9820e05a2047c08f012217caae3c45925b933960198ce4ab8b05fca1e55c383124d6aae0c07f084a0292adfc6830dc156f6259850cab7700e406f807a88d711ac23885f2ab73100425455b787be0e541df95b587521ebe3d787b6ab6718ac38155af867a0d7c41a55ad86ee076a23ac6750d9111ce34d836505f64a94900444186ae110213cc47308ea17ca136c26d04f217ca086c0f105720432950c06f2541527e03a8077293d1cde1ff87368adb15b417147db821e1f6c28c55958db21c229ddc14b27763edaac8c20d040a15ca698c0e91a6155d604380b0a90b1a1434081cca58f092c12880e1015949060499218a06f012402f828705312b5e1ae8ad69b6318cc6fa4c11856e04d40864c0d8ab2156c6068c110b4e303a672d27d0e96043a51cc0d70116030242cc03d00720942415c08101410ad62ac855b147256b49208ce50c16195c42c882b0dca56b42f5866d09920b7460a825101c24c146fe8531056930562ac855f290928e62ae85590c16195c42c86e51056305467285eb0cda157c03c8db11472092c0e684c905b928e6200840500e637c46fe82b5046e132451c42b59bda37ac2f5866d0cae094416d8de5292a132415a8dcf1b5e05bc9634df180ee535a6d8c60b0cae2164658c5310dc930561fe945c90573394305865710b21b942ac855b0abe15746588df128ba01e481b882b0aba1564a2e83f307fe01e403b80730cda156c2af865709a2068c16e8deb1bee37f46f38df3039a36c4355857f182940de2ae85590c16195c42c86e51962517403c807700e633942f5866d0abe134416e81cd04a240dc0d18deaa8bb14c41dc503790b2182c32b86e519ca32c46f880e1088640dc03b81a31bda0e046f74df18bd619b42ac855f0cae093c125844309a240dc16e8079039932c6672860b0cae216436f866b0cae13742f5870d19625654ad8824e996337ac6f6945d0ab615642db8dfd1be237ac6fb86ab2b22530c6f6866b0cae137401d855f040608dc0e68d81022a05c46e7957f2aea0a640748cb0aaeb17842f59575009648640498287030e0dcc0b255759bce55d46f555958cbe1784a62819d0e1a38161bb87029b67565460a4db19c0a36cc15a8db09c0b0adc15c8e049963157c2ad81dd0bd237ac6fb8df11bfa37d46f386ab2b2208dc6c0844d084a32c40ea8b72ab2337b46f5866d0ab2195c6f282db056a5642ad6cce50c1621642f5824f2b5e56b4ad8c14301be068aad7c60b0bd621641258ce50cae19b42ac855f05ba07340388075034656b66f58ded28bb0e1c6f44ce599ca156c2ac820d28ba16f2ad5c43f015951ae187946b06294abe0d392aeab53342c9214ce58c1621642f595a919c9002e3a3800a947315642ad8ded1bfa36046d78df51be205cc2128a3d1472169451b55a98292068c07280df049d3396305865710b21b942f58ce50496094410495a9028a0c52ad4c66d0ab2157432b82e12b320c5c0a695a90886) (ReplayFast.packedGroup 6 0x5e56ad1818eaf270d7c5d0526f8d8218b4937579186b2434abc7c073296d5e361ba86feaf170cf419f8a0aa4b349641c65789869a0d2c5055787843e0ce2b39c2152ce517462e8882caf0b1a94285578388261132bc0c6c10c5a501c1aa929f2ed15dfe9a0811caefb0ddcad9569b86a65a6abbdc6f50dee5de604c97069d0305cc7405777a8be239abbad6bd26dd4e5e1ba9396aee70d54394577186aa45e2bb7c4410e1d025604a8480aed75dac9fd576d82960682bb5d523106d5da61b99348aa471a54a9157678d7a0a8434a947727f55d963128596a80f182c15a9406ad8f0a34b635763890611e2bb0c6a51c095d7e40187f6aebb1a04badc6030af15d5e1469756aeb30c1cb2757578c2e18e2baac03f007a15e2b4dc3732d355d4e3528502aea31a543584e058c5a38129fdc69527f550362ab940cae9f00443a5573186820d74b98574d8f122152326c5a10c9917161a086b706ba0a8435085c4ae9726a42e8464d8b2a2a1a2e8c5d10c9a0c72ba4c28904995d1e1b189e8ae8b1814226574386c62e5aba0c3ef0e4d5cfe0b68e92ae7b18bc23e573b84460dc419a5673ace61b2ab9cc6230ba95cde026804f0b3d5cd62f8824cadaf1844b6b5733837206dab98c69523555cbe42786caae5b102c214572b854e50ea936c14f24d9160e30885a70d22160ab94c59515995c9e2d386910d5d5c965ac8b5b283e2d8ab91c3750e495c862d384d4ae3f055419f9716adff155cb7f52e7805600b4973571d890e5872b8dc15506430d7c10a8320ae332034423571786ba4f2ab8ac5570c361752b89c52d2e23174c190570f8c2a5c0ab86c08d02d15c2e0be8198ae130e1c8125707820e05a2b82c5f70b5a18d2b81c4870c695406a7c95010c693f060b68fc102fa404ab50c5992d42167ab3bc33d2ced5c061bb8724adff1a744175291839e4a441c5477b84ca1dec2c155a58bee16b4ad29666a7bb1df440182650c6e073c9ee54f1842a0a34a78831cadfb16842ca568185525a02b7dc6250d461662b7cc33f14dd5a0610e9680adef53449e556f5807a00e412456f3839e1662a97c413089d500e2fb952e8d131a24a01541b8d2a506ab78d467234d5bbe1b1838eaddb070c12856eb82e64082b74c39d08395b9e59d828d155d5b960e792e0adc70d2455f56e182de3e8ab6fc21f054e0d4419b56dd8b4e3c1ab6dc351272d5b66206852ea3e318548f856ad83aa5ab2b6bc5a70c6d5b5633187029ae316b46b856d39e5e3eec0b68e9eada310cc22285f2a8770dcca1d54fd8bee53f2b67c40b0a595b3604780acad971e2c41b56c9a58e023412856c78c2e18da911c02724455b161b8969aad8716840dc85729e6b3cd47e0816d1d495b0617f82fb183d5afe1b18bb8ad7b013c1e7802e8ff71fec40e4e1f8282049270ece1f1c3a1caa6b0c5a71ac1026e04d808d089d5aee12795e728115ae6025804903295ade1fc96b0ad6b475c960850cad67013495456b1aad216fc2b856af86c62abab56c6910c22169c2c193610d5d5aaea999530a30315cc8c08578ad53181c11a85730af20ffc8f656a7862a0b7a935c62f24d55a96111837106714db674484ad0a864db442d53a18cee5a2c9d093caad47205440e54218b5a19dc2fb950b0b660a2442f942104955a861fc85c0ad3f085415081d52d3b0bbc132877d0f215436329950ca72708749c9569b8446476ab4cc28d2a155a5e05c847882775514094813b05b95a5633d96952a665a2ab4ac5ad09a95a4e0dc968cad231a6c8b789a924025a3e2e6928ead1b17f433d8566ad1716b4a9854798d1e19d43d287a30e3645bca3c86c889ab185c26a56898c1a1142a98c6952a615a1e01e806b007601a418a82d8ad0b51ac16d5683805e013cb2b5681838606dab3fd665100d59f62d6967ba8fa16cab3cd599041a1702a85c6130bee16cc2d6950aacef0bec1ae90c6aceb0d0410a92fb2ce74a4c947567183aa4a54b37c5a525fd59b61a086c9109226a41b0869b251e17349bf566b87f20f4a91ac28d246959a630e85a309a9599e33f85ad2a1d5996012802902c5465e310828d232e497aa9ad5350c6d598e012821d258d4a26305821f2511539e1b7950f1a1616ca9bfd37f24015056a739293282959562d192feaa1f0bf4a875513867e544aae9c5572ba5520e2ad9482a68f1a1c9a352118bf24842ae8c5f92ca9547e1ef95d0a06f018c81b53d58d1e4f5256bc36515ad522e29b951e8ad70f942b547bf88161efa1d4c3ed075113562fc948a879313541e44005819e00129f5c0f727d55426344950896fb10145be56578c4a595a959c04b2565043609a810cab8f033cae3566181a20292ae6c3f32b99570606795c0a923032ca48565f82663e5a0dec1f103794d3e348934e8a2f050428b563b840e58ea21cc403087158ae1fc962aac370d4cb0d565d82965772b05c4172c1551ee08a947aabc7035caf155cf840a573a39bc2070e6d58161009604acb71a94a0254f98bee53e2423c61b108d51561aa9454a8e3033ca384ed181aa3b4241dc697107520ce097883290631a5c418481b8d7a206a409c03b102527a64e589e880a3010402855a381ae568a392c6a30e494e9e34493a6aa7f1824a9f537d87e64df2234c3f508d147860d591e08b130fcc2c456598c5e02fc14356578d464dbab27c33d051a))) (q (ReplayFast.packedGroup 6 0x5eca2e8c8430e3e0e320ddc2ff29a1055e17f835d05421a54b4593a11072055c2e884af0375620e27584ed0a5e172c2c058818cea0bfc1ae940b0f4a0e32c3fc8030f3519363b98a93153219d4a0588392a625a2c326587d85fe0d74c3dd4d128d561e60778ce4b0ef1684a87540b8682502aba7c4e505e11e2620585d48f0b12b42e246518cf219444168789107261da0ddd667106e1e2c41c87850f2e1a5433b94fd03760a841ae833d27420c7415f82f101125d3ac3bc2bd2d861abac3ac67527f620e4a05c7970e36502c947569986ce5a621d4c0cf075159060679640a6c714e49b1400587c20012beec6972fb961ce35286fea80f1afca03528986aa4a22ae7c1af2b9d09a630b826887471b0c1d1535d8cee4d729e9c67d27a561c603885c0a2ef16948bb934eb0df16946b252b7a5ea4adcbf957f985425fe497a57658d465d92729ce53105961b610382d8b0d748a441158698c065d52c33c5ad30b9619603784a0b0c702fc6575861890a5872a99c5f70b5a4fa4a99985cb0bf1fcc2a5585d8c2a122c31a58598c2218d2b37d39b2a8659bac20c6c10d4a19c428691d7305f0504c12c103024560861d385a12679604e59a85a7167551de2aa947727d15236077948caf63085418e51f18bf647c2b82c61509165c129bcc34126f21b2ab7cc33f06822a62b65d83f142d594635398209a5b5b2c17747738ee634b2a7bc6830e1a50928c5c60b22d945dea7b98409a5b45dc696836b231616cca86cd370a723542a08c60b2ca250426adc70d1ab534b669687738c161dcc37391ef8d065ec2696cd2d22ef0d04c174d2d90ba0dac42d87971a5a45dca358a850cee47baa35c33f305147be3f78a852d162a428bbcd2d05421a541b5885d0f1e0bfc178811b30b2216c3f787730b2a464c8f785a1067e54c43598a3f0c861904287840b28d62984275941906362a442fd9176a8d7181c0e5868b096651aca868506a8d712ccac8946b0cc6141a696d8250cee34b417f98590ee65be48f7c8630e3e216c3cb836b23de604c1c5582590ba61643f795310b42165442e87ef06d60bfc431871f30ba5a2c548833f30496176542833f0719616e10e81dab0b31dcc373830f05fe615c38390d2b0af0cfc19e8a14b0ab0e6c1dc54198f2e48a4a0c499d8d0e2672c29c0b901d5614632592cab09f190c965584d891618e2c25c48f0bf618e265ac48b19691c5629f8714a9ff1214a7f53818d0e4cbc1db85a12702135a9fac53927e94b4e09992d2aa431654a909502822f1a2c26b84db076a045aa0cd4190a5d58ee0d5963a8dc3179422846858d0a1b82a87c6792a1d61260e19662a9e7072ca7993a6b08f53e49f483a70a1e135a9f4c67727d13226245848f19112f3e2478bceb0171afcc05584587fa137abd3d81d0a8a5e9a08bc11700f55aee10d96bab0870e9c26f58418cee17fc2b3583f8c165042c13c62f304d60f617f90dcb07718bca0441bf834e06fac1cc5130a9560de17f82f0b06b4a64431879d246612b42a186f10b9614bac19c5070d4e1622ba7d74f294960c62c484dcb05f1a54c1753a9a7520442c17c675303560b629c92cab057169c423582982aa4f2ac13c0bf05011dce1b582ff06761dcac12c36b05fe1dceb4894cc83af556c1e880bf2c3e32ba0dfc7730ee2075c9a781beb0470554b6751838a7e460ac10c3d10a19607e30f8be6b03b187c2a286f0b0370a84bd7c36b2f5d606610d8280b02f1a9c3148598845308a411c85f2b02b05c474c5813842260461449502aec70eecbb18638876312ec91383b1005d549610f9524b01f1a9c283580d8b4e20c2a15c2fd28555a4e14496930495602e3179406b01326a441a580782aa2c32095c10102556016367831cb007155c6a655018b5a5402ae8c6132ba15bce31286a32de55ffe2eb97feb00317e436357ffa97a11441fd84a6a3a308248e857fd87960e92bfdc84f27b15126a24884eaff307543cc878f05dd4fce2d3869523ea1fbc2c182e70d5d4e162048635270a117a417c84f109220bc93093f2afef2144427880d0fde5c9c1738582afeb04fc09352118c264842bf2c2152fc909fe8d2827ea7b716b49ed94f8aa9b0d4c8ed85df2a995fce0ea8582afe3169c2c057ef8d1e2062744c825244a3a22990c68506a64c82bf6c09902d15fae04695fea90f0db43108215290d5fa693585f105055f9e0578286afcb188c2048814ae731034b9c57e3817e0652bf0c5e7049d0ec6b5e83b1074954de8b789a92a6d5f7e2d2883aafbb18642c257db8a862bfa69fc5ad1a7d5f6638786fcafa717dc2ea4bd5afa62f52bebc1af0ce15f5636c90c8afa730142438be2afa31a9433857cf8db23eb2be6c2cb0ce15f2e38786feaf930bc4be3c11b0a0d5f161e886a70c4e4dbabe1c3672f551de62ab861d03aa1de2be0c70d0dc15e76bce8bc30696319abdfc20927695ef61a6833f18cd5eee06f88e6af175e2c5e157b9a1ba1b6486c5789af1230241a48a7aaf6f07542c257b58e1a5532bd9c33b2f631c3436f57afac8659b22e8c6bd0f2e1742bd6c543273e2092bd5c62124015ea61a686caaf375e6c56557a7a44a4a32bd2d29d0a5d5e8e36c8fa4af430d9c5af579f832a064404980c4af3b0d0419e8c08af370d845925799964a2c342a28aeeaf2f01fc06580a48973141c28284b907a9) (q (ReplayFast.packedGroup 6 0x5a34b6785a3095a62fa6b6c68b06a2107cb6f96db054e264c4c882b5307e35b40e183a30e196306046802ea73f4e7c29558bf9a92556c68158bd8a56102c2988caaaf5f193c323864306825ebac5dc19101260652b7cd6f9145a0d3464158b98d1600f401d82deab031274ac052c5a5924b12b53c68b00d600f401d80692d4d62debaf9756a96752cc1c758b5877613cac59c5350a76334ac58c3752f9546a610f8351235162be02292aeb0eb0d04c3a58ada41a6172c55c70f01651cae272872ab1531554bf2881d2e0549661a69258b14f0dd4b6d52078d26481ab81c6152e0562961fc83d4afcb1af4bf254738bfa51cc9cd554f8d22553a831c2ff20c5628e08f8506a67705ec99d51eba3d649aabefc851109e20343f797df05ce4d3ac50c7731871627e1a0836126fd54a62d29528ab530d94ad49530b13b184c3478851109e212440187ef22de18dc35783850b655c0e2d6970298eb16b463a5389a4c24e22912d2251acd074e1e5847683a307440e94d0b8d1e5fbc68593e8b1330554c4c589b86ca4632c4cc5392435504e1b39412b12f0d04514589582ca525410f824eb1270dac5b3589181c25252c47c6992f85192692f86ed0b9a1922c46c2890505622e10a9738b10f1964329850c9667168c5995885b0f64e6ac3ec365242161ee424916f10ad611e146834106be4bec3d5c7ab10a960f62fe91dcae335c643f4536f879a4dbac0dc69b30355fa68f497a8ad431c3c9c7554b8c4e552ab22c74d038e5a82afac3cb0a19554e2f38702a8f30bfca3c838caa871a442fc85a72aa551f62fc85832a861b1a99cc3653079359e30f85450dd120962a19645104931d6347947d2fdd31ce428880309a931c62d385a31acd3186049933898af0a348f84c4b8fe61fc4914916f305a191c3764c3d860e0e2a567c4032be909861308ace985b102c9b6426184c231825e2c7270e7e5b2a5b1c3070cf21aba133c5fb2d8d09861308c4b18e6144c1338c570a6a4cdc93097c88fab144c8b947778a7a1a6440c4267978a099c61e8c5704c2312c93088a084cf31d4616930d0e1a31cc6388bc50faa1ddc1308c4b082618ac62b84f3077611dcc31848109062d8c0578617051a0d8c13398870b925d5a5e2c26118962f142898c7298d70d9c8cb4bc598ea30b4a9f8531106e09846258c7118e61a4c9f4917318d62f149978b7d0c995f263f8854ca703122c2fc854b10961b1a63acc7518e619d463082611896144c9fd88390e361b1c639867518c20984625851327f620e491485c71046315a63bc4ad0a824772400c40d0c3e4db2130c26118c10bd634786e884c3098463b82f518ea200429f987b18e61a3c3748c5709665f24616885d0fde14c4341885f0e7648ac9c08c6b308e31c2be4c53f0d1e1ba4430871d0e290bd663997e918ee61ec400853f0d1e1ba442d871b05ea30b433a97c8afd30bd461686c510021a9463997cb0cea0d6c62b85370966118cbe4d39b0d9631ac1a583b730f9118e34a82ff109e21243c787ef24c24fec946850f0c9e5f2217ac6c5100261ec20484852fd231dc352976116c631ccbe58675279e0d6c428884f10aa0bfc34a87cb0f1e1fbc38f86b10a1e12ccba985070776046c23182f504ba0e42bf4c801245e315a400c80118e230f4bf48413185a315c1308c770d3661ec6308539091e516437457e998e230f41308c7718e6602c5b1924b06de218c38f951b851a62128fec5f3036a0ac2400cc71100231d28cac68f0a724652512c0bf0c5e039c07297e8900317e440048158d3647f2400cc7518e2098463b8a250f8f215c1a694528aa31c6c36643c7878e11e2130c6a5100256cc61e8c7118c21544616849f0bf6102435295b3187a122cbb08b6330f65d5c40e8c570f8e1aec29b911f1c8a119413088148aa31a94ad98c3d18c2122cbb08b6330f615442fb8c6b18ae14dc146854f0fee200ca8d863a8aa31a94ad98c3d18c2122cbb08b6330f6315c20685372eae207441387c70e3a117c1dd84b30aa25d4ac44c4c508a5621e17f88290e3e6222400cc612ec231c41ad80b3310e30b43878c7116c60a34639880105fe1e94c44c38b2a130ceca9f480185fe1a54304880109661a0ca9f853106760e2c3d387ef308e31aca8496c31789621e638976116c60a341ad987b0bf6123c31c88290e3e31ccc42c2ff072161f69d38bc4b0f731c4309861718ee5d845b157918a7214ac912918ca55f079c95756cb80fe02c22cdc3fd007e012406d859aad8719e43c387ef29025b0ca87550786aa462aa68c14323794e8e09b80f127514d663a58110a4b3496497d50f58db243d2712d3592f5134ce2a490c88e5b1aec99b84ad0e590046008876102b1229611193a285cb0b94a0648a1895a150494647bb82aa194629b87ba8c9b46441db950682af0c6417f81570ee65be4384865106ba19341c687a50f2e1c6c947946b0b9253ac69e4651861e5e420abc77302ae19e432894d105fe0d74386983f30f6300a328c70d2d95174680c8525a0121b648094157a9a2055cc3e82ff06ba1dcc386930d307e328c1878d391a52123c2e890eb27f654c4b93849f0a261684699941f19f5055e3b997b3142e0c3c45288a129a2182c34182ff06ba0a8435e86950e1a2a4c71281bb14e25c5c0ab8a870ca2149487c57b38e1a60faa68c60b0d06) (ReplayFast.packedGroup 6 0x34c145849887830f043878b9d136a06741ba96db180d26d64da814f16720dd481686d928ad26d64dc89b5056a182c8178faf20a20dd419796650da20e8a659c52b081632cc6abc53120a10f066ab8c7907822ce26abca8f02aa0cfc190879d231e35569198d771a9314ac205930d19652e765ce835d18f12e761ad8363175e2ce423387251ad5119ebb08d13044618b40eb9405173a339c30d83bd1a92119c0e797e69a9f519c4734d49881a208c968879e9a87075c29c989a9a4b0bec8794b21867a433a1e0c37516421bfa05ac05d0e4e1ef439f80b507811616a6e85849a07187496646eb8c421baa66ec30f21b932ae305835524e131960a78e88980f306418782fb21b51bc61a686cd0de21b2a233c40d11424ca423346f18cfa306433d8d630c02464c65943258a8612b4c1a9419064a216c2e686f0973b198ca1d814f0d4a344c32f865d1a6a12b40068b9d1966212493096ce973b197c33196db043e48f460c8a8f066232cc1aa920f1aed2c863528d130d1a1c946b58701266618ac5d78ce706c607543cf88110f264b84b6d8c1894f312b4b6c499388265cf24c8c28904f9075e0eb8d248f3f1a748f945cb8d3e5fe20ebc5cb2ba6075a2e5c79f0b96319453c81551a8651d46aa98c7246662f434197c083af350c6ab854519ba2c843cf85cb18ca29e40aa833f06c2353c68194751aaa1afcc63923313262644a9f8cab3046193c18f929910c6301c92197c31a92075c5ce4c078b96319453c833f1a86355c1b08155318e48cc3cf94751aaa54fc65598230c9e0c7c94c88631a9e340c25986830a8a337435f960e8f3f172c6328a7902aa350c6ab83611a9e340c3cf8d490d4e5874603943f0f324a643c788632ba6607466e83d10c4e5b942cf561da8ea0d5c6aa479fa8ea35541ab8c071a86355c2e58c6506c229e40aa879f287d583e4e392431a91271e2ad86a707a2189cb2886710b3e040c4e355d39a861a6c6ab5203883602f42404d4f9a86355cc6392330b96319453c83610a861a64256833f02aa14bcc1a97109a8751d46aa860b1a862e749018cdd318e48cc4508d032ec22c826a1cd4f2406337430a840d0b96319435e98c70f8a08541468d43195617ec8f88487103e58743cb8311074e56bc2aa98cf180d350e2e58c6506be08546a7920319ba185420686bd3196574c6a195690f360a84bd855d3a8ea355435f899313221a04a9f853123220edc0e482412c1e1142ab4c5552fa5480e590862b28ea35546a782b52ad21afc2e58c650d7a5c04150988b173a0034bbe80bf04360ddcbb0965919561a3435192030506340c0e785fb1a92208414484ad2ec6574ac45cd4f051a172c63282150542630cc65831d13521e8c1c75569b18e48cc2e58c650c8655a4c6b8caaae03185c3088b9d2e023522ab4d4751aaa14c4ab483b731a955a6a3a8d550a6254fc33986bf13262644c4598d31a8655a4b07d191082e17a40e28241244e493422584d709be583c07e86a50509634ea3a98d31aa9622ea3a8d550a621144c4598d59a86634e33f8441180d622ea9f824123215d2e35e86c910a22124ba5988aa8eb2c84b3698d51956172c632834131b21b2ca3a88491a0626a4c6958d98cfa19ec60391931a851b3e3678322b1ab2c84c6c98d4a8eb12b4a3a58d98b963194c6392330c86635ec118a78b1ab18042e58c6506821b1436488491352635432784ad1a061a94bb097cb173a0d6cbd858d58c02172c63283410d9221244d494751a06634ebb092f5173951d62e58c65318651d2c68c55b0ab216f2c67d3a71a8559b6c678d4ea31319ecb3646eb8dd663443229188b1a3480431f86eab19f355c30985f90b9631941b5869b2402216c38d8a790b9653ac63258cd86d6484a133c5a104cd632e2e58c65067e29e2c64c5f90d91631e3ce8a791a4a172cb8f8c64b18b0554b8b4649a46621843f6929906c21922b35c59f0b320e7cb3558c38b960d7463252cd86d24bd40ea92cd04c962fe345874d03b607fc16d5693855a089419c568d8d160b8416e820527694e76315939cac930ecc26f55778e1a4c329cec70f0e0143861de90e0a3e7186c8f952e9895a150c9744e19881a59222e5c5cb1aaa0d5470c536986ea1c322e5c5cb1641483e30093688b9729e49078d570b96301c1a7867d0d9621248b788571a9d483e2e58c07053a0d3c33e86b70d8a0dd469286cb109e5f2c901c6a50d46340cabb8d489c333864a7b50c98d061b7a70cc21f1c3232ac2e58c07061e0bec53c834916420dd4198866313fe337424f8d4f090e432270cce1914f2172c603953f1aaa0d3c384830f05f6434a70cca790b96301ca9f8d55069e087c4c98991061e0bec70c9203253e0cc41ba8b20a407172c60382fb0c1a49bc5ce8d4f1adb0d8c9ce45cb86a235b465591931a8654fc6928d551ada32ac3068d4f2dbe053c1a8821f0d8619ec9cd88511092480c39d92610a5a172c2068cdd238635242d19693241d35b66b68d24aa43200ca905203909245bc428880d1a9e5b6c1ad8351054e1a2c25586472406355cbb491af173a59546a44d6d9a9e5b6c1ad96df029e1a2c2058d6d0bb2182c3038d551a8619ec9cd884924c214b425584ad0fa2340c35292111aad35b620f8d4f2dbe053c1a882a7043e1b0c6b68d552d9206e40e58d4327362144424873b24c2))))) (q (q (q (ReplayFast.packedGroup 6 0x197c71e95c30cd6156c71985e10bd202bc04694c708fa162428693bd007e2bac6ddce5d1c7613c46e44aeb8bc217a4057847d0cbe251c6dd8e5d1c8637244198aeb0eae05f49e487410e0638c461b964106da358271ece330bd219ac2ac85d90aba195c71e91f30772136cb18844e9c8f4b0c7604e3d815e38cc2f085e90ab6256423e8589198e372ea478e4708b238f2663ce33098a156c2c4866b0cbe140ca188dc30ab233046618cbf198e38cc262866b0cbe156c2c485030ab233044ac855d1b960ffca2e8cc91caf19eca394dcb9cce392c2a48e569b8f393c73585491cb1370e6e58dc709ce13ac6e14dc79c7213c46e35431827a50c2acfc0af1c66197c2f085e90cd6156c6fd962108fa37d42c4845b1be637e42628df72b3e140cb00c4e7197d4ef62ac855d011a110c9de9600ab87012c07f95c2ac4325646fc561d81be066a663c5a5198d4e3633585590aba195c1ff938c9c1738cc70584d11cb9382e71984d11bf2574c2f484d1015e17842ad847d0b12523c266866b0cbe156c2c4850301f200fc2ac85d90abe15747288e3b09ce330c4a3921901360ee403c83ff1cbe15fc0ef8e0aac2b05e40cd548f88b6117471b40a1a91e0282b07d55102b558360a395dcabdf098462783bd1881563e2ac855b2b1d578615a8532aba7050cb1c4e33856a1c3c719543f837250faabfc17f2be14efe2f085eb0ab6157cabf93bf02fa05ec14181e2ab87157c2ae8039318156160fe923784e248daabac5eb0bb20932aa1c8390d59550613a95c2aa77034441554e982921f92a6ec04503da1c8a16ec66d0cae08d416e8c14a96716942d181749ac30ad43838d60a87718dc90698c89ac315642ad85b71ac14aa6a1d804d0bc217ac1b892a928754f469e89574a87719b4a1d5475b1722452a24c32906b135bea248df29ac339bc6b085590ab605d4c378d6e92b315642ae8958a893379c2bf8dfca87f17f433d9615273550ee9e496a4a8330b4c18753c982ba057c90c5393841663429a0c5590ab608349a0538daab20ee29a0c3ff0b794ca6168824ea5ef073412652cd8d225882953d2f71b5d10ee21d83b8a4ff156c2ae84fb07ad49c60729584a4db24ac283524181ae01ea90ec201246d486e32f866b0cda199432b818102fa4c8a2ddc5590ab601cc2dd4d698ab61574c524d618ab63582697c5351a5d35866b085ad0b4635ca6b0c5590ab635846b4520f8c663852709ce131cbd36c66fe8db11bd147ce3358657232f0ff426d518f81fe49028c1c5e10bd649fc91b45bb80e216ea8a2c401094d426620092a69f6b17e49164f99a5064874bee4efd8bae58fa6bcc3eb268135de259924e926b40b436c901a908f512436445b98b7220144234931895a4e32496c6010cea169caa093309243175caf7491992322482493cefd08ba44fa48fc6752a8524768ad914908b23c1248cc9191aee24d248cc06100ca148c48f89271262246435f805f003601240258539123a26dc32c866b2e0e22c4982818e923b013c026804b0a1e1a343538261125a4a0c298885d228a42647cc87ef0afe0bac35949199232012c287891f0a7235e43f987f1123a48a48b7891b25964a0c255965104c135e602780490a96460c24184791235249e48f804f009235e448c89270a7214dc49a891b1aab18ac2098480924f35e448c804f0092143c493891b08f2104c24184810a9618ac31387f11aaa24d2493c50f123a152c24589269aef01840328d770a452476206804f00961fcc3f8922922de4a34411883d0956247449a86a50a1935e602780490a1e35e423c891b1ac714dc2428d629af3143c2418d630a6a14e448e89351aef1a9425989b69ac7358cc2f4d6ba50609826b1d2290e364b2c32193309aab54ec1304d499d623f4c0b68f4485eb187c17a4d4380c201942914d358c4a1a8cb9b4d1387ee100423b4ce78cea17e4309868f19ce344c1c083832a69344e67386750bf2184c34785b32cf6217c1c394e899cf17e433a989d08e932ce14694b32ead31e61a4919698330d3cc644c07a66e31643bb8c5c85870d3c9ec974d05852ebe01e95e0973b0fdc4c184fb00560f4a59ccb390a7a150c6914b399a0214e467a4a8f8d360d9497049b98c0e0714b3149b78096013c28649b5839e5cca4d9c6632d691d9ebea90e48ecb152481446f18db21c3a24cc4e709da3e72233c04f2c190f0658a853916810c8630586e48517115429d8485093e453a0bac1751a6905de930921a82eb075c54781751af21c3429c8d4310b648a438d86f11aee35240a7815528aa31e20baca8f03ae0a2c29b853519ce2ce4689862b2ec24c6cafc9785175e1c3c1ad8c7902aa0cfca35879d13521d943d1860b02ea05dc1c7838d0216027c14482f905f63064345835727260b6416e824f2f8a1d3415582211ad605a40ea8fb485172a3c5ce8321051631e40aa82a128d64f246aa879c85170c841458baf06e61bf46b5846716710c861458baf173a1c3c1e08c792d36306424c87a5245249b41904499951e0d248d043c18e1e2e745478155067e0c843f6876725321c7c0ba831f287e0e34085829b18320be4345835705b90c861458baf0a5232cc256819d2ec2344a145cb9d151e075c4db89b3078231e40aa833f06421e744d492330e3a1d943d187bb0a5615342a7817502ee0e3c20583ed026e) (ReplayFast.packedGroup 6 0xabcb524d9380620104ac94d91837a524c0864d87a3c650240ed4d81819e58426bfc6bf0d860d62671c4c1099e19c2663c539143d3306a0f8260981b14e48b54aeb887e14ca3a1c66b00160e9c77b45bd89d610ea2cdc395077d125e0fb81f903e6383c2f585d91c064ca476d411787da125c955851880b3018cc68400b9c6616f400580590b36045c06c865f0bc206640c187030e8525663b98a1c8e870ad4383459b801601642de8e330cbe17842ac855d1be25174384819d03061c0a16ec55b181a361ca5985ad18250166719805900160b742cd8da50ab2157467180591c66002c6d289591b461d0c6c885e10bd2156c6bf816d1b2a369c23e8cc70b12115c6d0459b9b4a25642628743007e19ac2ac855d0cae37c466083b91b4255642cd8d9f15d604f40a48d9305d23672575cda31b52156c0d1807100be03948c18d9b25c636623a1c4d11b490b760058e330ab215741ff83b905ba13446db87238286068a21dc0f525a50b76719805900160b7421d83ff27264d046ce803f0bc217ac9c6859b1b3e0a0c90e82e71b31166e0ce818102fa486c6da8d84887713146d242dd8016036448381a2801701647198d9700160ffc9c993412c4238cc02c8d970e86002c1ff98d11bd637a40fa8df501aa36bc09a80330aba15641ff83b9009200fc2f485d90abe08041038de71bca395402282dd1bee1314227808b005e03b4088874b24fa4724175927f1b810b760228de901aa36bc01983ed255d002eb1087431bfa37d41f78daf05ba3604069843b001604d409b8deb0b3637da005c00b1bca56146f380451bfa07cc01a803f0e461d1c575949b1b9d2baeac28de701b601248c78dc105da55046f7443b85ba002caba42dd8876579a005cdf91bfa002c6f59621098a37dc3558aeb09a20b72575cdb102e9002e6fe96211bea081476d95a705660b446d78aeb1bee04dc6fc800b0886579a005c0331bda0fbc2f585d91b02093c06981730016537491b8de695d7012401f85e90ab217642ae83fd098a05341dc9241089d16f602c8dff1c6636e4abe8aeb0b7936e671989591cc536de2f485d901ce558a6d9c55f0aba01240458db295d7052cb1c84c5099a2bac01f85e90bb236dc2274db39b6600ba6dbc0df0296157c2ae8dab0092022c017819b1b6719ac336817f02f604226c3c55b1b6630322dece6f1b8e0ea6ac781d680b338cc02c83a91b0e16f26c5c5f72a01361e7198d870ab611542c485591b1536d632f866b0cda199432b805f01be4c8a6c5c5b72986392c22c8e3e9b1322043b9889c9b0f38ccae9895901ce38f2661c12f29191f4e22a853f2f3116f62ad84550b1237cc22e8dfa8753016466183a888f717842f4847c8877110c6fc43a99c6610ec0578e330bc217a42ad83a90bd21784057847b0ab238cc3e983ff0ab616f405785e10bd6082c1008e111c0e0a0412e89ec8fa702bc2f085e9198211ec71f85590ab61f4a661c059015e38cc2f085e90ab2156c1dd8cc32afa10ec23d8e4b0fa7292c3e98a48887715642ae83fb0772107ca48843a9b0704bcc3c443b887625646c44cc38776016405785e10bd2120c23d8cc31c6637e42ac855d1492360c2d083ff28ba395c5284d838ab6292c2ac8a490fa637f2661c5e907761784057848308f601647198cc301be360c08b83bb0cbe17843358e5d148a361c521850d148e066c29c81810e0635826c3ca451cba197c2f08dbb0a8635844e981810e05360e2ac855d19c7110c6f883b8998701641dd80af090617a42f0847b0ab2292415a8a510cf617f42ad8a4b19860cec36488510e761f4c2b24cc3856a29442ac8a490bd61764a1f825095d719ac2ac855d0cae465c1dc47d38b4a293a149c0df2ed901667198aeb00b2373c3e982931bf11f3e24b94cf0f9d0a4e21d8df5019e010405785e10bd215642ae84c509a2110c6fb938d1b5e0ee48e981371bfa37fc019816f07e637b423d8df30db2090411d84591bca37a48df8db12746338c67482930572097c92c47d39b024a9c3a1c4d11bf101665758e3300b21d0c26887d2997f39bc9078e4e8fa738cc057874319861f4c6da85e912b2178423d8cbf1b05361603081a2997f38cc4ac84c51b6e05b46c38d85197e362a6dbce3312b213146db8dbd1b7232fe22c8cbe9b6b330c262865f0cd6140a6c1cd8302da36d2661c959198317842f4855b07511f4e719874312b237540578dd308b21f4a65fc4e70a9232fa3e9cdd30bd238cc4ac85e108f637542628dd90cbe19ac3e985032c0237723e9c5491bb91d0e08b94d70bd215642ec855d0772113c07393050cd6195c26d85d90bd215642ae83b92ba6113a08bc03f0cd615642ae807700ea0184037814b022e0ee202cc0af1c6617842f4855b087601641d4c47d0b1101665758058822f045c3358657076a136c0a195db023101662f48e3308761784057847b1b92197c3358e311c16133426885031bb60ea420f8e3b1c8638cc2ac855d07720ffcae3873f0fba39442ac855b09ce15246608cc300b2169472f43a98e8638dc71c8dcb22f60ea23a1ce432b8e1d0c3e983a91ca1382e06f8e0b1c7b4c1432b866b09b5382e7058e329c633974705c4432bc1372e067946e9b9310ec2ad84550b12372a21dc5590aba0fec21d4aeb815e38cc2f085e90ab6382cacf8e3d011a531c23e85891b96)) (q (ReplayFast.packedGroup 6 0x191c01d801500261dcc48b831312020bf417a8677127231d449f403b8c8e0bd42b0803b05760bd42b0801500261b9c033806b00da1704254870d007200fc75d9139084a4572189c2a72d4d00ee17a864700260c4c01d850f10623684685898e906301a403682f50c8e0c4c01d85230a1e19dc009868f0ac201ac42286ad107e20dc406916f106226342e0941e9063004c921883110760d6c1dd81cf1b4a2302422c5a10b4a507c4c6403b8cee004c422894d00764cc4498884912ce45bc259953d131a5f7c921403b802600ec01f840b0d1e265434184dd095612cc4b385432a2d211601d803f0816187c917936d132a259c34193088627004c17a86470a7222bc1898844915f17fc30985ad091e537cbf748458436191c0348067007200f44dd86831b32182c00c8357049a068c36c88171212202e18390188627004c29c82f50c8e19dc34785610dce01ac036922f26564814422928312a61704189464785ea005400986e703ae191c4a0856100ce00f401f806b00da05d42e084a90e0a123c94d915c8c8f00544a0801303ae1a0c4c08539081605d4309848f26da25c4259880b0fe61fc4914916f305a191c40c42f5807a00fc17a88ab13350bd601e803f05ea22ac4c542f5807a00fc17a88ab8d0e4e9244cc68f007600fc33a93cf109e21243f792610d5a481c28784dd095612ccc16896285eb0bd400a8013127a266430985fb091e18d440e916f12f221a629c97ee85eb005400986e700ce00f401f806d0b4215dc49e898b133212a4247899b00d201ac386831505fe43aa0bbc2ff071505ae29f82f4802b004c373816b0e12004c0b5803d232201a401f806b002a05dc434899f062a418a434c013002a05dc01e919110d2262c2d6898e90d3004c00a8177007a46444348899007a464415d48998cea004c34788990bfa0d949fa48998026253c91685f9133121a60bb85a1007a464437382bb126217d44b48999283e169c4cb45f58b4216b42d2831392da507c0cf42bb92fa16b44bc41778b4205ac01e919103ae266c4e0867b02ee52cc4d6941f12e24d8c4c0417782d6270401e91911336255c2fe922d13010056035806d007a46442e08013007600e475d8f51002a075c4cd81750bee184c0b589c11302226429c816d2461005601e806b00da46442e0803b1ea200e475d816b002600544c789bb133219d42fe86c712fa224c424853902da05da00ac16b002600544ca8c0d130d00566738013802600544a188ab138a05ac01e9191134219dc035806d0b8226f44e289c90bea00ec01e87051ea241b4c00884f0fde367c434401980d200ec01f806d003105ae034803b007e01b434185310031005600989bd00d601b40b58d9b0b8227142fa801505662714034803b007a01ac18982fd20c23cdc87d82bb21ea434200ac013002922ae0098695138905ae0b58013137a27144e486750bea4cc442787ef0d2a21a648a868b007600fc35686af0a1e0be426e866f28e905ae00989bd138a272433a85f52662213c3f7816a8beb01a4033803d007e01ac03685a10b5a15dc4d1416b8026543c4e2401989b253ec26f401592662452009c01909425df4469801909425df4460806900ce005400985f5115612cc45e88b90a2636e40d0816b10d236bc7d548ab807600fc2fa801909425df446084dd0ce61a2c34386831156231c46c85fd0d8e213c3f788af22ea22e2457d77d00d200549a945f580321284bbe8069002a01b428785230966596c457812330ea5944286869511b2232c1dd8d9b118e233c33b86112a511286034803b007e01b46db401980d200ec01e803f00da128400c88b50966148c26c85f512e2255c4c088a12466214c9cd899b232214ca2fac4a1003222d42598661007a17d44a68945129214d49968937232222ca2fac8b50cc217d47028db1118117d625080190cea22d4259803d0bea259c4bb895b265a464449d45f5894200646ed88b5095600fc33a8661007a22cc2bb85790b4217d436391dd315a25f245acddb09420064034803b007e01b426e850f0a465d8446988b5118219d46d89381119d376e25080190ca61a1c459495b92ce25dc4a6898b095a60f2459ce0511a622d446088c70bfa4e6c428880330ce233a250cd9b094222f44bb8981129225e4bb089630a261a4ca99897c89431a0c6cd806900ce00ec00a8013007e01b44ad88d3116a23040d088c71b72155433b88af02d6376c25984df0a6221a445984a11b5e503a6edc8c11172144c4b9c4ad2ecd256e3418069007600fc03697610a4613743308e048033006403688d9132a256c4e0976107a625cc2898693130e22843f387d70fde13cc1de89b12eca168417f86b29bb3269499b4dd5934a22826e9c5f50bfa17e4baa89989b9f12b4a454dcb8bf21b326e4c2ff05f6242a6e3c66f09bd37061a098569b7b1a0c3874dbb8ca6198426f4db980d200ec01f806d280a36de32986610d4a148c26e4db58cde13726d8c537117936be0aa88ae9b533c84b9f8fac9b4f0c1c8694da5817e016cb2c492f9246366c49741bf83ce06fa6d1c6752aa9028603f80cb01425b2a499c9c52d4e055c15389329b4336844bb853f129124e649d85391271368629c85451299367e15c86ae9b3b17e49234d9b8d0261a26ccc21b0c1621626cbc04d009217c42f2828687e70fccc2a4d9582ba) (q (ReplayFast.packedGroup 6 0x258e2fe918892b704f4b0a47d38dce1f4a4abc5e52cd5254e33e8c18929f104cac0494d8cea51f2488c6771221236607888d88b370f7c2cd401987ee00624a4c0cb2d95251634593ae8fa31a2c3e842db8d160b6a170c68b05c1250e345935c928319e4bb5493f86ba4e8249ec6b727a524ee2f297fe905f1aec41749398c2248d249bc69f2ce104ee345813a92671a9caa5492f8cee4f6a494c6bb2e71249633c9522924719d4b9849178cf2506a48ac67729f92446347967c921719dcb45490986ca5a42482c0372a3d2406026903691fb1a2ca9c456b83da15aa47dc53922f9005e2fd971c8013004c202820b2569000e0bc93ea80031094001873301460004004801691ef04bc07784f1117a567201ec549007923ce00983b7096e493491380a908a123c630491c291df1c2c82b48ed8d4e5cda475c4ed1dfd238e7c684591f2523860278049208a3b5c22c903c834f069c6c848d982de304216fc68b05bd0686a3381a091a7114422783fb119f037425348cb82e254ea463c4550fa65e6429b8b189183004c56748bd8e821ee496e8009077d22e603980710b7d20163498615077a169c2c0880508bd22d605f862f06e24d7a0ecc0130c5e1a9c1e8859f30c6480c0ec92490976048428648b3806600c473b48938d26144c9f4487d8c2a200c3e58487270921c63f7878f0d2a0bf4a8782ef0b425bca437c4090c2a117a3ecc25f04ba422a2facee91dc2096c7784577891e4cdc29a92610fe260e22a8c027005605a2296c0130cc619bc4db97fd005d0c4e099811c84af123c2438c3a835b1e7494c923310aa14b4036c5c70d9901ae3058249049e06b40e6403fa8d64a74b67403d826e13ac3ec401989f6260c01583d6802f00dc21283e726cd00562eb85e704a1004e009803d002e005447740178032004c01e88e3054200fc00b83410bfa19ec9bd85f510dd00fe00c8013007a0d74471403d86c601ac00c803f007a4e9c491801710fa24a417f925880d7005c01e834106be01ac33a96a705365934bd8406b807e00f49d3899b2cea005a033c551103d0066189803c802f00f400c803f274e26ec00c801311f60a3400c899f0026019c035806d0b820a6400c806b0026005c0ed88fb04ae2724b7d89b10b46075483a44d598e61c42034c5f1089900f60348257137a00644e4801311fa21c43888851100613542d0803d007e224c2bb89a09127095c00988fd003227243888851100613542d689c480d3004c03488b311ed01a6449828d00d122ce438867900d2224c00c8013002e01ac146830711f61c4442787ef2e4e23c40ed98772df501a64678019137605d4438830700d601a418b88b3002623cc45a8375124a59d4a0a89990d0e374a45ac06b0026005c0ed88f320f21c940ea89a69167004c1b188f291471a7cb4f489380d601a418b801300ce0a6400c8dc90e1e427a438c019002600f401f891111c224242fc8617051a242c4598dc90d2a5a54a9a89050b4215da2e5c4ad0a5900e628990f0803300640098067007200f40358299049115d61ae85ca8ac7182c36e44a18bee62a215dc2151a0500662b186db0032004c033806b05320aec01c803d094209342f386fa80331b6436980188ac71a0c00c42bb84ae158c15d89148ac7095c4518349056601a403381a30ac601ac4e28317060e14922b1c25700d2019c03589c5307e245418b83070346406212bc5751126095c2b182bb10e1158e009806700d60a642ba803d2441095e449801300ce01ac14c85750ac6095c01e9699116a488449748b58ac6224cb4c85751b365d6415d89049127158c92585750026019c0358299007a224c91089289127158c2ba885b0f2e56bc15d890a90e31a3c2b1892512121bac1a188928aeb095c4dd8563051a15d240cc16d1f7915d612b89c104ae26ec2b18575133e0dbca85457584ae26ec2b1803d007e181c9d385790aea244433985a129cd1bae14f94868beb05544754563802623cc009806700d60a64009825711f623ac45a861300d2019c01c803d00d601b4305922110e2093447182112a25108e1b686ea84af095c424916f0026108c92588ec8847108c12b884922de17d400988b511d614e440c44239172095e12b85f530024e6c33a803d128246444cd4257807e095c42893cf26620bd445993a71335095e033806d0bea107c2548039117a123c36286e70e0a3ac401f9133084600f48338e4d0c2623042fc86b90026200c2ea86350c7216842b18577133623bc12b85b29183123c2fc885f10b6200c38d86390d9a0a2419d96f4917b1b9cb36801311da17d433a9801117321248b7924a9133123c8ab48598e3663222fac5f5121219f442c9331109245bc009924b11e517d60ba86750d1e1a2c00988f30c422164373803d007e263c9988899109216848b785770dd205ac4cc853d0bea254a45ac0130d1e23da42cc8b5007a24fc48491910c1a26642fe88b910b21a3c0ba48b980260dbc47948598cfa004c4798621282a4dfc492833b043e2162375c2150dd522d6009806700d624fc14c803d2322266433d868b1ba6004c4798039049246a419d92fd124922ce33a867d121522be0ea8a8e91572064422d1f7300118de3098636907714e4324982c90630a248fd46478086360a17ac67b26610aee1ab968680770a0c8f1827c802b00f401f88aa8027) (ReplayFast.packedGroup 6 0x29221d9c2a7144e0a9c5108a29198e28ac44092ab1432287c2058deb1216288c24785fb06ae16549d385a1074e0ecc2138acf0f8a08844139503051239326f5c40b091e17ec17f8695107e1f0c401972d084e5d5c1ab860b013e0e9c4f493a70436288c6f58250a5570a9c6638a2b254f14c42205259a71e0982663c2a7198e288291ac78f12d146361d7802e998f0a9c93f9235145a331c42d871b10ba1fbc9cd8a230b2a168451486752a61331e34d97ab231a27a429e89cf198e287291ac2a71102496450d8c0d0c5628a4513923513d2185c95352358cea19b4334800d0436286491a93311446213c954c7ef1215496692c82a7144e185495389e906ee273a92cc2a70cc649644f495b31436289c31192a78bf228a417f828d0d2a19d4b4a95352dfa288a92cc6631c0a496293fc35d2e8e0a9c1ae927f0cc60d947028a2c998f5d846638a2ca50b122c30a840d08be4a14c00529f8b6e0fe42c496b0a53b268c22647c989161f2294dc3fb095149fe1ae9259854e273a926c2c9237149262d3954e9cbb0a4472e52479b022292920c5fb10061f0c21398210c6948de4d192089183052407388c0a46b156430385f2a4631a2cbe652278c52501a910c6d903ae2c542598b070a6a4142907d21d241e2af290ec9e115a62c5415982fb061e06740aa81651f45483e1ab920f1629486e9f3924aa43312cc28f84dca41f2b4c4f0819d02ca0cfc0aa8fa4a3e71aec247840b0c72207c91498510621004e0248012a3a7032c47b41b589661d8c0da8670a3930fec5bb51bf87da10ea2b7c65b0cde135a1ffc1ab04e601341ff856f0452268caea4df7869a4e244248df6906b0d7c19e8834864b0554192517d804a45f28d9c1b303bd097676a8ff104ba3ffa8d4c5d90db9466e0aa8ad0a32f295c2a18a64a31f2e0c2a18b8ea313314c29a8c5ca307036c03d516b820e45aa833c9d9300e2b2a7eacb0b20ce2c927a4c613303d3ace7598fd502da3d228bfd561032e064406c807aa2fb008c158517b809a080403d5171820e19c48b5d38702d143d60b98f22a13317742eb8049009e120283cd0790a7214f45f7507997f6150c5f8506d9816300c29a8bf8a0cf5f6c5864e8b9d16406c0b98f16a0c72e6c2438b7aa06f123c2428a4c9fbb29dc51a8487148d3e4e1b789e89f1b198c1984f3784ae50a4631425784ae30a42458c229e573ef47e98f298c663f72585cf29163214d45854f298a7a14e457e4eff8bbe175cb594e9b806e00d40188e9a9def3bdcbc98c689def0dacbd04e47a592391a3e9c7d30a722bb2778d5d72bb605a2723ce47258a34a26cdc79724520554b2585290ba6366a770c34908e53b6e2e386430a4d3b5e24794588dd719f41a2981a86870d0c3754ec1839e5a72733c68b06a65f0272ec8030f96122cc2e828f08ca117c1f293d0863b0a7c19e831c9097153c42586cc9cb319c426b83a70015395e2a0848b1ba93956b0b98cc9ca30abc0ae83328f671874bdb45678cee1ecc3f785670d5e06e417c82da9c9f0bf4ba84e4d8bf6123c31e4e43a472076a484c9092c862124a71497d881625f271fc077276138f6103820d05bd38ee2fd848f30b138e6300951d266d38de05d82973031211642287769c67611426d4e318a6a34ea708c6190c264fc2707c21b30b5382e1048205049110c604784309057032c4154e0786ca45c4c4d4e038d1e14e43744dfd8bba179421a808f2bfd37ee07a815a9bf337b429c93829bef1b3436585c30c7e49da6fac5391bda1bb492f9233285d37ce19f92f49bdf080c16d4ded8a7221848c6431f8c9e0c7a6f3c35f1bcd37ae0dc89149bd308541a08617051a17e49ee879b10a25ec432298c89bcf0d04ba54de584c205944ee819d02aa0cfcbd18fac8f570d7c1a087aa9bbb05545294ddba33657aa41ac38f25be20d26e9c68309b9372620184a88b1b16348d247ab8bf20a343d586cc8f131aec3c44db9805a36de4d083a4888700c401a803700663cac73c84431e5136ce2fc94530eed36c62e385269b5f0d041b0920110b61e5c38d86cb0c8a45fa6d0c35f29e1367e1b297a69b37193c1914d998d9a47a44504d918c0e087c1a896df0396464cb6445698bfa4bec96c8568858719f414f82c28ad300d401b867b0ad101e60f081e300f200b41ea47c98d3a0ef430d8541081a12b43e4845e8027004c84c4d838026463a6c0c013255134c600993c89a17004c90d4d03802636ca233c01308cd0ec600983b098f3004cbba4c7580264c82639c0132f01312e00996bc9833004cb414c1180264aca606c0132c3d2b3e00996269393004c69849c5802653b24e0c013272926f600994828ec7004c3b149bb8026518a25dc01309750e8e00983a29367004c98f49b180264ad24d6c013253d269e00992489347004c91349a1802649324cfc0132431266e00991b2805f004c017407b802601ea412c621104926661b79892932f19acc21800a932b543c492c925106d263e36097d0931b0a14adc498b8aaa19fc14e882c83bb18b431281dc8dbf521436f498786ce31e2145c41f0515260e29a937693031a94c58497d86ca5e4201ec3ed00790c9634c832492f319bc4d94977806a62ba4b8c5f72e0525b629c8c4a904b1a6441249698d2a60da451c369114524e62fb893890df121c43748a58d8622924b3c0411b01)))) (q (q (ReplayFast.packedGroup 6 0x75a2d7cb331656169c59345a98b5e16c42d48d5c9ef3195c4cb4f6d9eda43547c282eb21113db683d8f7905ce3db283dc2e905da41ea83ec2e905da41f27f5c2e905da3faa599c5ad1665371e32d8dc6a68310040719341094d4d762ae83d48943095c8318ad915c2075c56f84a115dd4b9e249848d15bd267e084899e8abb157497352af956e0c1c58a40d781ae022c9579488a6a7400431990529eb33fe47ac82eb1fd13b160218ec49fc33fc48078fa9034e3f82998c5bf0b6e081cbad4fff9ffe403c1c3901c9ed718ac23e847908320f5a579c0431ed52bc657c8af315ee2acc9668af0a5934cc478e4f5f85ce3d5a768d2c91da107b67af81eca56757e435287250b1214328f2c2b907c225da2b9c3a70016090412382330ae657542f94f5fa3ca40ec7af8f1d2566411a8f2c63323c94b2606a92c8a68357e4291506183ee07bc0fa89af20c141764d7905ca3cb47941f0903e8abf157c33849af935e3c5282ec1f103f24172570cae1091e2c6a998cf110c663c92990c39f07a53dae02380451ed53b1602280411d89305660a82032fae580a1f7c04307dd3c6e02681fd00f53b0e1118373050d1ce639c8f19072a3c6a1f7c0411d8507b67888fe9200a07b41f74ebd81a63a62726d3211a7f34fc0eb47399e3a39dc78c8ebd00fe0f9c39c4e17826a04bc7ad4deb9c9a37aa70ace171c2a19c2994c74b0e6a57ea000c1310001460e02491829fdf013403d490da03240e47f78fb3209204d44864e859d0a034c7ff5323934e32ba739ce7326452b66247848b15b139ce06980cf1ce54c8e74780cb1da90fbe7ff90051eb20fbc3234ee789e256da768d4711da23b9a69fc5a71a7d4c8618085ad191138264c78e088c7b1014291463b8c7a170c31d531f8bf219d4a1d52fd8bb617b422752e38302143296cd027070e406204cc6c10c4a026460c506396da418c5b852c9819a3b52961c5bf1a6a01ea95ac98f0bc21c0a7b2c6c1024e1bd408140079d2e03447f28f651d2e07bc0038646a5670f9432343a1a6fa0f4c1d084dea55f3814062529b81ba4a6a955c0e30951479679286471ec941e629e853514e131166228e1b1c0141b607f970c9cb741e48364e498a46138c720c833289e529271ac3f709f637760a08522988b386c6228ddd0d8217b42f18e6d0a92391c72d847d029638be06c81a29bbb311435f8ddd1c363994299841f1cda138c2a48e5b09f613147208e3508ae56da6ebc5390a7e375a4b3c9670ead386e3608e098d7e1c226eec6c10d7e1c24333865d0a0e39949828dc58bda176c35f8533098a4f12622ce49188a47946ee817f030638bc2f6926b06ba39249558dc50d82199c361918905da0ba4b288e092782386a955c6c30a720dac1b78b5c9bbb39242f685e308fa311662285370a7e1b043618c5d98ba055c69d4c459c921b0c62285391baf62846684c45a3ca1b043618cd5188a4aac6ee8dd6a5571b043618c4502fa0d7471751e59c921b04333865d0bda178c58592ab0a0e052caf891e4a55704f4af88e490d8217b42f191e588fa1f4c4638afa921b0f9c48651d38bb217a4226517788b2571c8f2859aa0ff061c9f550759d2205c47d5506f8d160b3c3384fef808e01147f74f159e2a41bc0fb81e920fd41be78a906f03da427278ac1eb03f207d483a4ef984de4a8a726c1ed03f23faa6f5cff503d6405a663c1f92e8129fe9ef802e94471a0430196b7267925b61578978860305d4247848b19150bc618082f102661ac248ac16f02e239da3cac7951e2923de22e88f691470f8422b88f6903311748e94789a2ae3adc21291348a5b247422d84571df113ce40c8ea088c30aa4155860b0882225453b853114d628ec2308a4d134e602c4fc81750556225415489a7076649fc336829b0cd21a540ab82ff0c5617cc110802f0f1214b42a784830fea297499b87e70fae4dac27947f58c56074a296c2ab112a0aa44d3866d0cc619a432d853514ba14b44ef47898fea1fcc3c7922905de4cdc0e781d514ba48fc54447158ee62a4a230c4410a6228ec53b848514d614dc93f8715152605d417f87c514ba1e241dd854f090a14dc20587f70f861f2ca7f84610b86188c050877e8fc7121429b854b0fea1fcc3f79229309e1ac23e2c5370a261f8c450478982ea475c28784c50a3e152c9d387f515024dcc3f7934f15111c564b687148a5b06d4262852c85975044165472d8a72295218dc6bd042a228a165c72d152e072c2208a830f8a0ecc0ba82cb063617dc2aa81d70f121fa4536848f0d7a102c99b89e114be5d844fd88a38c2e5a8cbab431b8c16075c44e86690cda0ecc15482ab054e085418d89fb0c5a501c4d189a7147a127c81b8a4f14da5fb429b8fce85970ecc0eb889d05960aa415588a3042a27ec31694071346269c51e849f206e293c53685372215228e1d98441251e1e6c3c487c58a6228f23c4c80302ea17dc2aa860b03ae227415482ab0cda19a4247975713f6086c3168a6d0be61e244d38615149d1cb630582cb0cb61b9429887c50d2a06e43968a3b05fe24540e58a368f8b1a540dc8a7705fe24540e58a728e5b0ecc0ab86950cc606e4154829b03961f142aa867705fe24548bb89df14d62a24396862514ba5d84b2247c594ce2a044ed82ff0aee17ec52c976113ea085430b828d23e6228c29b8a7f2f8a) (q (ReplayFast.packedGroup 6 0x9541bb827504de40c4742426f9ce600d4a838e7f04de483c973830a83db3de43058bcf050a3b543ff980b08fa46640f68e851abe2dce146827f93d6123c4f941eda00207b417f8e871f823c4a137d00f05d63fc20f6c1d704fe0a342478b7283930494ad9870f0d062f94305976f131a53640e481ed1eae09bc13a95cb166507b631581ed0ffe093468991550442087482e41ed85c6572c84491e483930494ad98f790e1e1a0c2508be52a0e5dbc5e7898d29b21b044ce91ff038a0724a56823503da5734ad6908907df0fbc90741ed9aba5d948d98f15211207b28aac62b29aa53ba844d0011d2e18cc821507b8e1e3b2e341860b0dca023c11991c101591f663ec85f4979f0534acc852287df27444eb89d90aee2752185c74b07de3b2c05b873f0e4e0c2c80947378d06182c37282b50c561b0439b824308362f3a82ec04f07e6268426f503f88265a22818c9d1091e2762814d00f20520e0480e4fe1a95a57541ce94a3082e2b3a6dece8f02e23ea2652c0ef2751322608383292fd90e868c5870e82531a1c2ac84cd074215e2092c1250252133c844448d9912335c6448487194911262ec85eb049d0e860a380fd293a338a122c08d01f205a2094c12502521ca43874129850a45140928dbd02524dd49b9852307424df41e980750d16009c016839f039a112412441299b7a0a148a2812516fa04a40a58141091a40c4122448d848a49ec2464245a00a3f84359824482532df46de8285228a049429183fd1b7604a48188fe90e0640fc0c193ba848b3d948aa41298a460ff45be8dbd050a4514092907b260a0a1493d8b7d1ef212341428129048a417293dd221292941ee8a29305207d36f683d937526e636f41d05221aa7e1c3a8aacf2522a947967b29052a0f7557c1429145024a2df483d84cb21130c84387507ba07e08fc82ed16d0e1d40fe7f0844b1e4a3d94823503b93ba169c4f04449889202b2818cf790d82579c06b95a30de636ec219929682531b04a5881270252008c08086f5015a52b42244129832604a2802c5dd27993e3610f83751f1a142a7f4c5d72fc13b7e4d08ede905b19e441695429fcb625c54a4fe19e425bac7494fdf86ea06527d0c2b50e1d3c967ee9037091628ba74bcf251d2e05b47d84f65ab2e528213fc27f1e393b563038e0f049937961fb83d8848708bc1214957a95a112a432c3fd077109fe7d4816d1d1d0496360870f0d060ad42208285260a09fc1208125099a051c08c892b274a148c8de80fd26ea1bd40c88864824b09fc12082330e1e0a14982860b056a541c34186c1024a1bdc04785f3015a10cc8c884df0d6a12847ef886526ea0e849b94865850a4c146f244a182823d92092c285260a1c947d0812516fa06448ff9489091909fe3878441056a1a0c36084a10dea09fc2c9c147268909fe25086f704fe1c3c14293050c16110415a868312ae21947ef8fe10436501c126830f262a3b548d293750b261cdc26f922105fe404a7f0c70f056a182c142930504fe128434188651fbe541c1bc4fdf8dee1b040c78377264e03124abc4a10dea1bdc3878285260a182c15a86830d8208d41158f570be60ddc137829512ae46046f2cb7d1e31128613f870f050a45149828441056a541c34186c10e4a2df46f284cd028e046449580fd133a112c0c886f3263a501c2504de58e1e1c945be827f050a4c14a83868310ca064490790530b4e379458848658282148c4328e32891b12348294f57a5465e3c291427f8e1e11045f2956704fd2f9630582b52a0e1a0c360977a84ff1c3c6b88285228a4c14a83872516fa2f947ef822f1eae1c94316827e9fbf182c126821b1ead2f96392860b08820ad4a838683046a5aa40b287250d8262ecbcf81952b920a54138826d1c66460c1ed812d061e2f9474b8f25208e405c81f8fe51fea034c8f24f6d857225da5f2c30f1eda404c17d8be4824b0a140a0852326820ff46dd80d70e06064c2f2958b02493e86360808d292a05940b480f901fe3de4bcf862d1c0a5b446dd4f57af3e059235ac08d2b9115ce11996d10ae5164e36096fb2eca4c842c946b38c1a113a033c0670c7118fe359863f0d693c662d790529e234d4caa34f098bee19dca8893e89dbf1a1cb24802e8f6b1a1c3da4ed58c5a0a023ffc5dd2e6919fe1469062897f12fc2ae83b88acb19fc2b298090ffd0c0618081d69cfb0a3441a4db79b6e00ba063d75f0c7102d624f80c7016915feb018687039902d673e92c9208e0974807903b1daa31c47688ff1006604d41f2857f016935c60a095e89abf3e847888ff91fbe069c7f44c71a08a3b5422e903a97cb34fc2458be50b5a2fa25a8cc711ae2357a5a6cb4d0b5a2d42746c5f32da21072742cfe11e3939f6023804500823b7a73cd353208539de202927a9c9b4cf420293309c2f00cc01b80311cf92f3e34396b1038a137c69a89a08abf580ca51855e8e97385c78481311e25191e56c8ade891b063c2d743d797aa122c5e740c79c9a418c818900504b63fd2060c0db23060a5406080c7004e025c1eb94ee814f418482e4001814e3c647848e771e260f9c00040a79c2e043c3a587350c8e0f9c24680a71d19191e3238ce5008a3d5a6aece8501aa03447474035806600d40188e78800f3f9480b90051e4a0ae40034b3388f20fdc7b544a1894216bc8234b2b85fe) (ReplayFast.packedGroup 6 0x249e060891d201a022ca448001271e3794493491d8002247482a505d80024e3c39b49278a5a249a806c43f093d2bbe1469006924f02cc577491d8182037c0a5808b033114b629689271239022e00094d3029a3d5c045414d829a526418a4f518d6a063a045c0010e723a14060900d011652ac00087390c8e4c341ac824105bd191ea6983751ea23f7a045c739201a0004a6980c10d82063c02495a30116191c31584131d75416e0e28578a08f59742fa5035819e0354775500d8182579c0608739050a52540c74f51abbe568a39cd4c101833d4406093c68dc31784a5684c70dc1030600080c11ea240349c78be529a60504093802903c600646b894990a4610041fe84530e0251940c58738a01b59740bf818122361c044cb893a9ea3030481a900d00024e3c5f2932f1ea140d69dd900da9b20004a69938f2932532c84b40c18002403481a8fd12bbe4e3c060840116ed030659982752f1e4a8c0604fd19fa213144c68001271e40345be8f59933a3d6281ac98d000253649c78b7d1ab940b620285b7098a131c0964fcb81a2034c85a46ff9f961bfa806d4d90002534c9c7828516fa4032170c2e1029a4732170d1cd26ae0b8280bc98d166540367ab95b91ab93fc67b290589f9b3f3434183589fc70a14bcf4fd1a9b2000482a4fcd8ac60d627e5c7010cc6509a7e0c5f90bf628fa7d8cfd91e9a05b475b4f198bc252b478c4f9faaf601ea7cacf95212a0bac8754f598b5e0fbc8ae4f518b5e41627a2c53320a93c6633884bd0dc10e862f385d7049a0e84aec4f1582be3c46156802e84af418c12b828d1ff9095e12b835f20c53c3615a81069e1319f44c14ecf9fa23b3c22c8fca9df34cbc73f4ed58c6644ca75dc60d046617ca758d60d099a112a359c60d0d6613142264ead82da05bc7554739a5de1ce249dd88912753a5e7cf8f750c663e52749c63322611b862eb86e09d1f018c49749978bca175c07380df132d3a1e7c48f7105ce3df24cbc99727893a1696c90069d0350942994e7f8b5e45a270bc4cf00e937ae26485f4921b3a8475d86331d611ce670b8e991bd6243439c4e4d9c9a3cc2739d41d0be939367a886331e891f660568247011d1cde5be85f5a2ae42fc31991688acb18b4a034397a0c6095c10a839688431f642fa8737214d0e5e831825707ae1234bd886bd0bee1e6c2b2956907ce10841cb93669abf3d04756816d1f9935768d8900692af255c26384bd098a474c33849579ef2255a689c61104c1338e2268532994b104c93445df9f224394175909280d3177c0344c15882e02725f2ce772c252d460938196969b184430a8a4a95e762ec0b4819095c305942504ad98b3e595c0d991ae94ff0e147fd499f8bb217a42284997898a52f2497c9a3231a36da48ac99712ad237eab68e5114fd1cde13190728c8f19b4335899e8aff05bc7d64489959e47321f7cad90c8e121c577430b85520b7a0eec1ab03b90a3e11e92f0814f029c830905b03e642720d3d2310abd02d6244849315dd001e7908fe31d26404c7d68ff302da069a000c0070e6e3e840008007050a02b40488221004a579c1859499098a12f426384c90d8214cc36a85f3260a1bcc31686f70c4a18ac0ee86711eae2df46f28e4d0496573c78a80b480d717e46cc4001800e12f426386c100d6156c3518625235e1c94000832f0e1e1b54bbc4001800e1cdc1858007099201ac9ba8fb70942148c0a0814d293212f426391af098a263438786d500024a8c931919d07dd000669a9005049235741278fff035e0b2c1108f250afe53bca4f83cd005e03b47ac828f00011e5678e81731d1d12863ca89151d023c320e4c33f069a2b52035c007098a2df44ce830b098e132436082850e1e526498282b50daa01aca65894505b2473433182cb03923d5c3168e052ef21e5448a85af1f610726035830b000e1324a4c870f056a532c16c91cd0596198c4a282b30a62263436a8285260a2df426284c70d823fa4381977909420722035c0070e1e14c44c6830b0daa0a149829499098a2df44ce84bd098e1b04287806b1eae18b410d9263280e09448d281b9182a580c34686f5005a0094143841d017e483c2d790471e122b8239bc5310e1d16a65a88d3f0bf24a1c36643a18bae179c2f0923104990c2e378800684df2b3c0f6c9ad06b107263a58d5d1c2e475496490351cfe010c652407580ea338a096c6072d610496360855b0d4646bc03ac2cd0b2500d61059182800f04943158007006a051cb06852307ee344c23c84132bcd00d636081250c560a140038f7920f5001e092862b000e051c2918d130bd24dd4266863d133a237c26794d90d825dbc8de85930dea064478c4007824a536431586c10a1e3de40e484130c1a003468984510be6148c26583b7075e088410e807500c204b40a681410b8200bcaa483a12df646b457983a70c561b04bb7824304563c54003868d0dea40b4b7d9001006a24bc14683851746169c80b4035851a0e145d38bad2966405a003c03501da1b0408381ed1eca001a0f6d05120023a5c2d48291051a1c5c5a68e7f0ea2047427882fb201907261d0898d024a5364bb781c90ca6198437a86a31b7638cc5be830f235a53bcaea96a91e210726bb7898d1ef20494a6c862b08aa1b04ad9870f179e1a0c5f284a10392101431e80750b821cdc0f68f571df2))) (q (ReplayFast.packedGroup 6 0x138c19580eb08aa001c98286550e1a01c406c894f2d2e263c3528e0509f60f4445c91b30082177c5b98e08800f03ac12b832b035e614c7bc851f0a4212cc32a870d1c361c3c26f86a50dae26dca97807b1dd209e41f9822f2472001a0d7c47909f6063a075c25706563de425980eb041e4c1432a870d0e1e01c402f80d9131e1a9436b84a3032e1c9438181211172179c2f28041013a3c940d78f6521d242cc1c29120835f46040d78ede8947083c38686a51c0a03ac12b832b0a3e14840c084a31abe19fcb6944a39e4a112e7a08e491f21083e0758257065636a4792904281d7095c1958f790a3e12cc225878125fa266407593050e1a1c3c038805f0d4a1b5c2278fe1049903ae12b832b08960ebc26584b313321e047bc80eb00921c3438786a51c0a263c36b844f082e0314567807129461ffa075c51f0a4212cc0c98c1501d61c34352818f06ea263c4db84fb02422b3c31c95d900f658d4107432b9ef2147c259832b1df2128c254807100be03740c7819309f6048432a870d0e1e137c360837522aa263c36b8c0d2baa57644e391809df312749828ee79dce11bc3868ee98d4a56cc0c595bc9dcf063c27d8d550e190cae7bc851f096603041d084a7093e064c02f86550e1a1c3c26f898f0d4a063c37b86d7085a0404bb7832a9dab455c7d88f24848b11e427d819680833acc0208d5f08b6091274fc0e7094d2ede1e888b884af095c82a817d176d382674f8f731e5e26bc7744ddb9d6e3d347818f9b135f376c419493ba1523dd4174909e84af095c0bd818901261c3435295b31c0a1c941d080c5117239e21d0c0dd22890b3635f8355135d095e12b817d029619541d091bd09660b3438686a525690e8612b865502fa05e425984df25661c3212bc257028e5dbc8de425787423de432392d508f219547bc8647191212cc26f825729563824a56425789663de43238c891d6a0e84075870d1c0a1c0c49d825720853b36352870c9d7f0fdc1ea49af9e1a05a2053c9af014d322627e81948cab1b4c38743a19ef2191c1d095f90e19191e386870f0d821a9437b86d30dae32221d0c49f0802343c0ca84fd0742195432d86e10e06191a1d0c19509fa03fc25984011a1e3de475a870d0d821c0c1d0898e9d6b1b0c9fc4d318d860cb469886709d4b3a9429f853916f13a965cb853716fd3a3e7478ea514a614e45224ea58a6e14fc5384e8f94fa291c2a28a649cff44e476a90aa9bf7021c6fd4e7585d20b9c7b740d381a64ca26f5c2d700ea176c2f7824c91cb456c47290c29b773e7487c82e9225d0cae334832b23f906de8c8917b283a06dc7474c81a25e43e41c290c2976f44b487b8385217d253e4cb894e93331a1ca72436993322edc1b48c80976f26645db4d899b12229a697ca192eb2280a68fd015070e408a678ccf11a3e34bc6a24a39a91228e4af38413301536de36b86bf2bce10cc5f28233244e470cad145178a2e063a663c0eb1f3d0a5614b829500f51cde4f089cd2eb2273a195c3af295a0ab4157832b182a00ba396c72d14fa41e4531472da32e41e43964041aabe4c14b1894c101921cdc02082448e6f1cdc6af4041808251bc39f8d5f1b6e05b46638ea49b6f3cbc3198f4a998f00cc0b68135198e3ad2599d4c11d6526763b98a1e8aff3c842bf9020922b0b6416591cc83c71d340f182a905b51cde7dd86331fad191e369870481373de411d8107013652a448a4639809a06cc49744a381ce56e2228d20b0c71091675f8e7502da3b32045c0dd26b50006228808b09921334000938f048a24744ce8e7e88a30004a698f57048b0004122808b099a479c329938f0e72022cb0684a2848b022c59980012ae611446db82451fa24e3c48e932f099239fa122c647048a1cda6dbd4c11667022c26484cd00024e3c228891d2c1a3ac47ac94d31ead26368ab8f9b22ce451c89a84571dcd1cdea69979488a311440458001271e2f9426487371df11146000808b099211449c78b7d0bea100477a473788a2022c00094d32b4655cc39b818f1fbe091239bc08b099e1334000938f0e6e1ce6202812d0b6d1cdeb2e84a3811600046f5445180024e3c5be80010116132422884cf099a4e3c2fa84011cfe4e3c096445180021144251808b0992175c38084c182fa4152251c4510c1a022c26480012ae64e3c251818f0e721cda251c00108a2597404584c9271e17d430385b688a3022c6db85e10002133c26086c108a226341ba86f902fa128c338924d1d09263604580012ae6534c4c68fe288a336dc2f0808b0982133c36084510df22ccc33882c90b25114604584c9099a00049c784cf124e55cca69819708a217d26dbc14d00021c04599c37509460004742898d80024e3c04584cd099e249c2649046924f1014b5885b68947022c000938f1bca128a228c0dd0e72031420b84508e731004b1144a38992133c36e84cd06b2045416b93a7049a1ffc2db8221043a11446db806500be128c2fa40c181ce4512045c001271e022c06095df278e00640c58d55202d0306000808b131a3d5c0008927271e40b400080c10e72249c8068d5c924f00040458927131b534c9e349279eae022c0a095dd124e00049c78be50be9249e04580c1000241742008ef523ce145cafe8dba923b10148f6408b81160304000938f0d82247449391e70cbe50f4599843f1319) (q (ReplayFast.packedGroup 6 0x6360c68fb883ef13cc798418d9d3a05b479640b5800e1bc405a80a7000e063426384c504de07dc353839683ef001c05a818d096607da137d49500e2091c1208579283907de2638eb5011a3804b83418d800e029c26384c50e72001c26380a70a4212cc05a84050d4e3ad40c685330d7e1b6c083977902d2179c313801b0126127c663418d800e1314264853104de0d649d388c68187176c2f6844c816b001c3788007014e0b1405a84c5098e1014780818d018607dc36d82410af107de2998006818719542b940b5800e131429084c7014e10141628f01031a132419d84e30a62111c1cb83a5048202ac0549191088645ec1f780c30b8252bc7ca8ec51da207943a580b503ee1c5c3a888331e4d128e3e98e6c874b38d42199391291214b43e98afb15f22bdc57686130d1e49da137c4c50a42131c202853100d2114c1cb88ed0d4e1acc3068cc70bda025c20a826f12ad0e5e2db8605124d06de62595bc831b029c20280070992168419d82c51e02131c25984c5036e0e94af38533031a3b4412b81af00a21afc36d933106b619c414d8241064e15e4a3685c100e2079410096cd236a60fc307830f1f2a1d2c1cb43a5898a148426384050a62111c4938241015602a48c883ef0b82018c3538191031e56f4af183cf09460d620dbc007014e0b1426285210966101478084c909c6012c71a8121036e3ecc81c90492082579c8bb8ed8836f13142028531086a0e9412080ab046602a40db84a3125e0ab41ac459d94a6293c3b98a1a858b029c202800709920b1429083e79f663c9c7b392f31c910b160538007099213f471a84c5058a401c7d990411e4e406474c903925e603c4023813503ea03441ef8ce4858b52bc12982d1058a1da42ed9422848b48c4aec41f79e163df47c58f691ee20f9c7b641b3a07245dc82041a78fa6415a053c0a72c62001c05381b31af214cc36d86bf093e56e406e8071098a12cc26384011e02091427e8e35034e016c12641b3800e13142638ecb014e10042648f010676138c99785311c9a52ec74681b303ed165e7478a3883671a9c71a85970b3a178c0d98f189d1b029c19d80071d964cbc29884830b53143c2d44e4d8906143ca0f85a98b5241626bcc4c5267a14ca122c0a70802001c78084c91d96131427181f783ee3d9a053c00709923a340538ecb1c9a35740bc818102fe0914a608f2b30e623946bc890c9d1b001c3788ecc814f029ca608ecb1ab9029e7658e970086001c271890d0062131c26284c91c9a04bc4198fcb1cfe1d4c3ab87510e8e38241598e8d03ca4c0c0534e8d9d1a1c5a766c19d1ab93b2e37880069d27604c59f4d7982da3a3a459c833117a1d5a0fbc8b300863a647939059200e40e4097883303ee03446bc4e8dac220fac8ae4e79882653ba71ed2d508f12f96564853715892ede9898b4285770a3415d41b38366478a51ccf4f1c923e7232ad41d0caa16da1f7c92722f648fa003c3ef000e133a463c5b7283a52ec32ac201247d133e0ce905487df0fbc003855b0ab216dc2d78e5e88671a94360982e87df001c4638e3d0e1a39e425986a50d82067432a870f00ea133c26f8da9208628e421983ef08f218ac5db8eca88671b045f284330c4a3aea73cc52109661c3435286c11c7a101400388c70caa01d473c89d3304a59445f2844ba062112a73cc9d913ae122c739c53722a538f6003819d118e39e26c5c9e113ca1dcc4e748c7918e001c71e84b30e1a195436086a500ea362c1e898409c7b100445c8be50951362ea5d849f13325072463c0070966067438686550d821a944c784cf00ea371c46383a713c2362ca0f903b20a5362e241849f13a64cbc30a8d8b13b5231e26f92bb1b511f4e46397990fa62bea685c1831a15078e9e081e29c37057478a41fd83fa487a709c5f930b938260978f968feb10643fa4dfd828658726f5c5ed1bf907ee09e927083bb07ec0ee4d838092360a6eac61727b90e8e19783a29b6f072cb224d5f895a620a687c033274531e633b9476982b14d46ea48478cfa211a496c61112592dce3538c78936733842438cac933f275c4f2853913b1263680c92ed1e4d253e74991228ae70fbc82444cf9d6a0592251c07b159e38f2003c0072832128a266d0412b6e40e2251c0072eee001c2598f7920aa1954386898f058a0c3a195c1952d7203fc01742e38d7e0b8c03a425789fa063a075d30d2bcd001e00394c101d64152092ce8f22b503ae387800704ae1afc36980eb0966147c38686a50946133403a81250655128e38686a50a3e12cc36986d70d7e137c7bc84a301ae36dc315857289473de438686a50966137ca608193035e1bdc1ba808f2ede08cc2ae8e8c81d7001ca6082570802343c77392aa800f001c07584cf099a128c3c48e651cc601d427c84fd1319177e9c792750bae249a251c70f0d7e1334267851f1d9a01d42ad832ba662384a171c657235103ae0038257080203acb1695b9093e017c06e818f09fa03dc27d89b3099e01d413cc5e30bda1202075c007099a03ac81f83a081d7095c00384cd2c62267c267818f09fa37ac495400781d6001c12b82790a3e58b429081a30bea3b5445c83d12d2d09e607580070966266413c930500e239ca13cd63101d5083e12682e3304d03ae003905480831a0c9b286dd09be57542eb83f308ed001e7bc84b304ae) (ReplayFast.packedGroup 6 0x416a1a2c4c703ad094e1a2825288ff11fc1894769879246223a5c4ed11651ce633084d689f33c9427c471792b2297a38ad3c314222a441a28a268bab01ccc3840858b4e0982041c085010617522b9ca2b0ae62a52357c6770d5d17762ee8b3e8de3184c74446e1a09641442a490428dbb347c80146db80ee619233fc21d005d0e0e33f838307023fe233fd00b070e3ff2307c3410c1d195638491128c8f312463492e918a9183e19f8a7a8bbf0f2463445638ac6319a2eec77315a9176e97187028b8317040ba445382ea055c63e40c38186114cbbc45c18e2a289a2ddcfdb1d7205b47a745a9815224ba2cbc15718d115e64ce8a6c8ae71dcc54c45638ee6356227cd037147513de6a9877318c513ce7918e9502da3eba263ca7d09471dcc5104493996e1214675448d9aa261d4631446ba25e0e1487c444f9afa055c641444ba5325862221c169031d10ce024804f08f10f9e4d3847c874b2c4c29b8af4872f0dd4c39432798b24bd45c942e38c02121442542cd8d9a3b6c36542c58d36367a036d7af06c214e46fa864910b6149c38d806c851f0d7cbd84275a4561b2c4249261045745bc41e41af86ae30120d3c2fb1c0d02f66cd83610081029e390989a8137153438e8dec8083216c6fa40358a722c4a003c007006a557c02082b50bc201d6387927480831c346ff4035814e069c04d80bd0082026c05e80072abe069c34185210966147c35f80a70dae1c3435287f52bf2263c03a823b0c8e371ca978da9077200d4219844a806b06bc11a803523fd02f600380a70a3e026c29080bd058a012414a40bd8136001c0d3851f0d061b6c26283a5283e4cf411d86d90992557c1aa80bd02ca0c9a05ec521000e069c1ab881706aa08d4aaf823b0db2029c28f86830db613141d2809b283e132499e931b20923af405e84f909fa11e4a3f91a304561d2c13a40bd800e069c1aa809b0a3e1a0c36d84c5074a507c36c933d04761324aaf80a7051e02f41668326851f4c6c1474041a61a1a0c259851f0dba01042eb85dd05c613e423b4327a5de3fc2162c479009e0a52147c37b1c7909d64c68396813709d4003809b034e1afc22186a51c2e0f9c34184b3131e371c28f835706aa08d43da84be84eb069c34184b30886263c003891d0e4a0c9c31283e70d7e1a9470b8dc701360d5c147917d2dd1026e0d386bf08861a9470b83e70d0612cc4c789b7000e557c290851f014e18241628999013608ec38196251b520c9c13a829506f2063c27d976523c9110e1f381a70d060fbe386856287cf069c26280070a3e1a0c36d83a5267a14c436c955f014e4124180848d0b5a41621d2d625046a15e21cbd0491fee3f9c249897685030f2c01741a7834e029c003955f0e1e08ec7a284130d65095e2649054834f095c003955f0e1e0a041cb9873034d0e5e19491bb24ea0df2140c0072abe1c3c7a28257000e557c38780a7047607b493a90550a42147c26484c705020f9a12bc0070a42147c12b955f0e1e029c7a280db009208ec3598295082e031213ac0db04ea08ec1f780c484af029c38780072abe095c7a2823b2abe12cc1d2868b072e32240ca8eb5024205a41f7c4170d650e5e11d81ed0a42147c194823d0d6617b4bf6801d072d0e962908d7f06b246f4a24832d1912255a12bc0072abe1c3c0c782570326012c7a2870f0a42147c0538007072e1b0c1938e170476255a1cbc23b052a07b493a837a858b08eca5e428189fa128cc12426b872e26cc2458c8e84a717e4211422f88b6115c769422b9dee34fc89841ed8bca175cc44844e814f001c200877516ee104c053860903da57e4abb41ed8d7e094c05ac26b04ee17ca053c22b000e10043ba81ed2bf21c2c05a8b77082603a419d80a708de11c4c438281123a0a3cb5485af1ce1029e20087752bf253d45bb8413045e120c05342818d4e48fcab782710531029e053870b0512019c5db9056845f0f4431384808457001c200877503da02d45bb8413045e58c40ca41ed800e10045bb8775082608ac0f6870a845758c400384010eea03a40fe923f16ee120c115422f88de11c4ade865d051d08ae003891d265e0cec2d440678bf2019a05ac00708022ddc3ba84f709fa13ec11786bf0d0619c4081897909ee1afc27e8671082613ec05a860904560d5c1aa846b2c6245ac0c940b5816a094e1aa81ed06f508beb18800708021dd411795f90e164154003840116ee1dd427d963108aa107c2718437099908be27d800708022ddc3ba8413016a07b41bf800708021dd45bb841309f602d40f6823b09fa13dc0c5848104f20dec19386e10ce107b6360931b0dee0a3a05ac275195d029e3098611166d001e00386f1014e02d465f96311bfd02d605389070b76068c6ff40a7800e1bc400380b50296029c26384b3098a08bca6081a3033a1ce40388dc502f21a9ca0e850d1d6a041c0f685870a661b6cbf642459d4a2dea117c0070992131425984c7016a052c05384e32c6253040d1819d00e203646e288b90bbe5074353867103da14cc36d8579246208bc1299455138e091416286a7080a14342cb85870b1e3524140867e848b048412241ed898e3714338805f2c621314298899700d218148c885f3246207b21cbc48f13650c0e985825b04be3b8a162d09f216a3dd47988eeb21560f5c09788330606259a137c3e11031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a2cbc29d10e10b9603582e506ea075c2cb8d011aa2348c3cf8d47127a5b6c602493d8aae1adc25689172ff5165e03582e506ea24f42cb8d4b2db6075c2d385571a4e1aec68284ad132a30222cbc93d03ae01ac1728375273a17e433a85972db62e822cbc95310a2213c40687ef0b2e302a49ec06b05ca1e7e1ba97d88d731a840ea8363252a1e7a2e5c2fb1ad90b9603582e518ce5ef42e58b9f06ee4e746938155190624f22e5c1d71aa24adcb508d4a85cb01ac2e583772f7a075c62d85f90cea1ae43648851109e20343f78c6518923154256872504c2160c172972698cb4e740eb97d918c91b3e364884924c2055429585290ba6193c3674c658bf219d4364884913522144406884f1cda302c9f998288b9701acbde81d70cea172c6318b5f0bf21b24428880d2d425fcc13045cb83ae19d42e58d0118b6348c256869306b646aa2e5c1d70cea17e4364884924c226a415085ca981717e433a8e6d19fe31dc66c4a79822a042249ec93d14f1172e5db815525ea1b3c5c185d30b952ede97a8b8e97432fc45fd8c7717c5262e30694a7089924f67268d04904b38f462446b98d6e1af4633460f8fde165e2d3950e88231044207801080d7183c0358a7d14ae29dc309882500d6165c53b8a7d0c26183c52b8a0b0e5a299434c86e910b612b435c898b14e637ecbb9460f80d60d122cbc60f0b2e01ac53e8a5714ee184c412ca6518ca5b7a307c06b1442165c53d8a5714fa1cb4532860f06c2192493992d710b628d438d9193176d165e0358a7b141619f40358a7d14ae4ba4532406b80d655dc656406b904a35646568d070b2e1b0c10f860d00d6302c6c883512d8a35145d08d290bfa19ec1a686c910a221244019261114233848e18d532cd23532035ccad0c1a165c10f88251a0e1b0c69486a1095a35641a78d530bf201ac49e91c3300532b62cb8819104a12342cb8d29195a341c2998d59095a354c2fd870b1cc245841a693b3222621241a8926118164b5c274893c94f334146938a7919bd1f3e06787ce99cb104c92348258b2e2064412483db0f6372a412c597091a20f4b6d96df06a20d6c1b8814f030e1c2c672869b2402216c38d88251a025414682482590fa0d345cf88251a4d21f68888f8309d6445241ed7891af220f46828bf106ca347a41ed7890d361c2c2cb86c3107a36041b8887c9af3354459c80a71a4521f643e800d1c8e494243ec53306ca44b241ecce5107a150c93b8d51181235e45cf483d99ca367c69145df8bf621f22cbc597107a31a42ef8c490d32318c30986e910b648a4abb8d3e8b2f165c3b981d68d134e9c26886889cdb33bc690982b199937465c78b8316f62bbe0aa8a78862f197c18b483d8b2e20f40eb46478b4e4c7a2cbc59703ad01ae6ac806b19c11236323800114ee191c2468aef1ba20dd46a44dd195de057c323848d06ea52643928b7d1b8f1a0c1aa821f2db6541c305953f2ada4b1c262960295df191c2468aef0002340469184ad18c6055435e949903ae26cca65971705fe1e647df8dd1122e06ba577c14f0c8e00040eb850f1a02318c3498aef06b60ddc5cd89b327960a8417f87990aea1e3c3f78dc71a8d2bbe323800118c634040eb94d913661db42a88e6d19b618ac3928aef1a8e33c45cd4e6d9a4612b4631814f1cb310342a0852f19071fb494c971e891b191c24683751906087c19c86632f95320e323814f091a0dd46414e4d9c9a349a641c00103ae35446918675069a320ca21448d8c8e00040eb850f091939362a08cde9c7b31542a08c3a9c6b0d8c5af4dc785de073cb7d85a10c7d33c617f85749907000468084ad03ae1a4c287884f10921fbc93096cf19521c945be8d47265e56343564c5b98b634046a88c631a4619d41a382a1095a1c946a396ff2e5d2bbe05f832b2fc638d4901483d8ee63124633893118a9206634196528c8f191ca6c870d20ae1c340eb983f179e202c72d464783ae191c53e8a5714f624c45324705adbe5e22323d4d90e0a4154a6c82850e0a191c4778e47293214cc209881924d610f49234819907a0a6457788188c8f320c0eb85630cea0d1c3234c8383ae320c678883d257e177c33a98c9109245bcc66859699e31c148b34c838e0a075ca4c94d90a6638f46e39057107a4afc2ef9193283a33c42d698471cde39c46414e3d8e0a382e72390569c0f3c9c0b98e989bf714c45328c2d1469371ebce8359204d37166d486d90941367e5c78bfb1af30a347704d4986aa515a69fcc4918524b5c62a4d1f8cfa5742672c61328710c861aa8320998f0d848db925e995f4cbc62f4c898a82336a53fca7f2045320e0068818976f4bec5394b379c8e445253fd0f51d2928e679e89c18992444a113c66f044d26ce19f8c62933b433c7bf82eb2105265e89590bd070a43ca4c6c683284925de319914a92cf3e2486e82eb211d25667518f3302da3efa4a7c94f21511f6675d87d892af032c76c494387f2527c8bd49279342493a48ec36306ba2a72113c9c106710276113809c889311248378248862f195c336866b1cb10b56705824905aa0c5a46cc8c7209d232e8588fcf22163abc7a190e711b251044654907887e31145c248ed81d23722463d0570a9241221c1c383203629fc80448b39bf65544a37483d9672354a40cd18f1741205e38291148feb16b44a144c78c0e) (ReplayFast.packedGroup 6 0x19e434788ab18a20d0c5c5425382ea313c68c82531711301e8b79261180e30d2624c3b72322090481f4c3da136494c87c4c1f870a440260cc38d05fe05d2605c191125637125ffd80b2ada269a407c5a705fe0d8c4074bfb85fe2fea1c4c2fb06920a341b181d525c21e3c3d3838896972d2c17f8bfe98131a743498d7297f70d8c1c54ba197422e5a5f8c1d506c60a7417d969c97c719d433e8bf497872fe42e58b8c9743623c2e58c029733181cb614aef95de34725c1d2251c312d2e183957095df22846764a35a4662184c4d4995a8862652141c629050526ce33a8995983e19f46be4953869230f249ec30f21e5245e9b0972682cf0cfc1b0816691e761fcbab48898e9a1ed201fc155007d07f60fe820b2df521be75b911302e63d3200cd5e7292a006423c40b981725a5c00cc019031d20b633084dc807f0d7401f48258cea1ab209fc13f29911f1e2fc87c68b071a642a184ad1bed160630885a70b0616040e783bb1b4920463478342814f0d3405347cd8ee6322a147c79b051d1e7e19f971a8e0b0d8c14682ff25d51716349867528160bfcc3a85c505420d743c6974e87b3471c1ec46af835a5c7a2a0c29f105914be3b98c96879b320c2a08aee85cb1834479406b80d605dc52b82e5079a28841ba89ff0cc65dc403582e502ee295c1e68a2109cb0dd49ce43cd8d42139453284ad03ae0bfc1ae82a10d7a1b0453b82b50c160f3453a85570b4e4f943e689f314160ddc40843cd83ae29dc17f835d054218ac44486c10d465df44f982150c2e0a34b278da12d3a282c19d81cf1b6e167cb4088fd079a26f41108c1889cb0a8453d81d730ea19d41ae85c5281613943c6896885cb05dc52b806b0d5e291c5328541081a29dc29782e514ea075c4028fdd0d7314c4a8342e594ca150431286a305ca541a297ca77148e29942a0840d095a29ec3cf8a7503ae60ac33a880924521c6c29798c9029e1c12357c177148e295c53b86af14ea075cc1588092452228453246af82ee29dc510806b0c4a1a8c357837713e61ae403586a30c4a05dc5238a5703ae5d645058a650882150417246b984ce29ea172c5311142302c51a426786be37a20bbc06b05ca05dc1ba82670c1f27fc331977084cf01ac172817706ea4a2403582e502ee099c246c35524c5099e246806b05ca05dca8383750db214c41338f8d03ae179c8ed8331061e0a6c3078d0119fe2e0cb6e8bf08c1f0bfc24f860f1736336c35c8d468c1f0bfc307854121b6439c1b190628c1f2dec66c96dd17c51236035972302ed099e6918b8f051a0d8c0eb82ff199a127c64e848721aa58f4852417785ca01ac360817704ce075c2468d01189233fc19f82ff19de254cb8f8377056a1e64408860f17e1123603582e504ce075c0bb86c1091a318c13085a70aae315435d84ad132a2f0c41283772efa197c40848258b4e0bfc71a8b5f101f4f9432296ac891b01ac13382e503ae05dc360848d0d7a203c2ab88251a460a841ae971f095a05543cc803f122e4f8c6548c050cee14c4a9f864d1a81209603586c105ca05dc13381d7101e1a5430885a710de0ddcbbe865f127a0554150835d05fe5c7c3cd87990f3a20343c787ef2466209249ec0bf05fe0034c1d8811193a0a245fd85fb0cf254d2437c5a7067e26cc49e81550f361e643ce880d0f1e1fbc91982a106ba0bfc412c9691abe18fa407c33f1a8e3484256815506ba203c01f82b5001a329a408c60b3016003410d835708365964270d1a5258d099e0bb82e504ce34046248cff19de05540eb833f2e3e0d7417f893f0f3226a44a98cfd0c1e1e8c10d8bf107160d5cc08426782ee0b9427086bb095a099c6318261187620942ab840d03ae169c4028f37132a14c42208bc284cf0b940bb84e1095a05540eb8695067e20441338e5919b5099e2ab8155095a1aec2d387cd04ce0cfc0aa8be306ba24fc01f8cd72326321a408c4ad19b25c5c2a0840d2f49099e2a0840d04cd138662a8d231a420a840eb8e6d0b4e20444068793107e0d7417f896909c213ac31f480f976e2e623e6c6792a5513863498d231a42333473685a7077a203c40687cd107e21bc5b18c9d254e2fea133c52f25a260aa0d7c8212d8d05de0bb8d01189201ac19f82a10e4a0ddc5c18ba103ad05de03582e50d461384392977d03ae0d6c4d984ad02ee318c5af82ff051a0e440eb8b5f18c61a8c31287a90f4e200c3f7859712162f0c2208db718be14c48ff8267185105de0eb89b3067e055449e87990f3a26a491987a32d9e05dc6548597035e54fa0bbc1d702ee2dc42cb953f06ae2d2a0bbc1d7051a05da4d9cc55067e316a270c06b05ca1a8c312848d0d5e0d6c1bb81d709c2209419f8c5b095a15040aa8b7b007e0bfc60446af8e4a01aa270c9b318b612b42708b5f05fe1aba270c93d09c21e749198dd098b731546918bb7171d26ce19d89b3067e30eca9f8d3f1852302e2ef87e889c305541af82152e3613843cd85c7081a336c1468dd48d5f12b4357879b0fd25c6c9468c3a8d5f1a4c60587e70fda1fbc94c971b18c630ec2ef8c290a621abca9f4c0b895a4b2c4508c088d5f302c5b186af1786193462f4c0b8b4216b46574c099876336c643964f0a6211045f14bb785422e8617f8da090e35fa44384953989233fc2ba8b82863f0c7cb89493db18a2eda438c1552c8e)) (q (ReplayFast.packedGroup 6 0x14cc1828c9a82a3054c03580a702a214d469e93d9109e1fbc8ba8d3a84cb1b0c006415182a601ac053834904ca4f64429871d2716204413481530c1a054410f806b014e09949ec86c3058a470c424916f0cfa30241b384ad053a20ba1b3cba11a710b1638593d910a61c742a7884924c223bca6290c3058a22846758b7f0c661352162ccd5091634e2134c15300d605441b88d95043e09949ec88530e3a153428788490cfa4c4438588ef2ad60b1419c865b04d10b1673494310d420a743958f9c84d30ce42dd866f2ab10996053815300d634f40a8834904d22ee41328cbb266e1fb438f96bf2341099610f8d3d0d8618341328ced238635ec6ba869d0711099613288a084d3029c0a98d3d00d609a465d826b1af509a605381531a7a1b0c0358d61001a2bbc132d2610fe24e2c6be415182a601ac053834906b205449628535231234f49ec8849135256bc5cb82c506b2358438582539c5a00320a8c15306b20d2440b40bd86c64ffa053c15300d6094c72d80a7017a05441a6858317a650cc4248167a2de626a0a8cbdb04ca3002053c25302a6396c5fb80a717dd02f60358253017a0d342c18db317f902f634c815300d6094c72d80bd0d86244c4878c01095a4e243f8854d0a9e14544008beb0c1a087c67291c318362d4c1b28e11242a305c378936d10be486c0ea85ab02a2103c3be8268817b0d0c0b38bef017a2efa0b3c1670b060d9c5e041679796059c60043678d320d846d792730b86216c38d94ea86870cfc1a68bca84a7054c0358253199a14f429c8c910a661c2c59c8305a0aa13a444c425384a6087c361815300d6183466685390a7a391c67c8ce5238619f45c08cf316720d9c6ce42538692054c1ac8253058b14cc32a425382a60d241ac8709166e38ac716800d02a601ac384835906920b144b083430a72094a162c53d2229054e0a98176841f1a7c107422b80be3612107c61d17e1074619f80bc834f1a3c183829f06c254dca66415382a6069c60e820f18062fe413586b917b9069e0a9820f034e345c69c85352aee32dc99b87ed24c21c7c3f883490a9e124c0e88bb305f60d8c1c641d1937e36541b8822a834f0d240a9820f034e07445c69577193617ec2478363196507464ba8d9506e208ac1b88d9519f64b14665848b0c2a10342a787f70fe61f2c91484650ca202bc0a78193032e04f409341a78692054c0d3957703a209ac5ba828d0d420bec1c987a70fde1f5465c426b8a6a123c6ec41d1972e328c2fd848f2e8632ca0d3c34902a6083c6ca8371044655dc0e88535034e18bc8fd89010455069e13581a683a30dc46ca898903a24b14115c35517fd0746651848f0692153c3fe871f05f60e4c14491fb034f32a46704153841e069c72d815317e62fbc309822b17be07445a3836718d637d419d8ed72a7e2f420e8d1fb05120e3c5e885fb018d054e0d3820f02a62ff40e88b4f0c4230b435c8bd683a3069c0a98bfd1cb607445eb8265946a4cda0e8c153034e2ff4256820f0c1233941628be682a7069c72d820f0c261ddc42f88610efa1c7418283c90de24db4616854d0a9e054c0a885d3081e144428a84950d72240c47f8b4506ce0a340e8826487931ddc42f88030c262d24635828d0676612ca9f8bd2860b1ddc430871d10be200c30981a71cb6083c1828e57185a4e2c5ec860919ca2fa2182c3710c260d9418291fb0512612c5e9838f8c123392182ce5b17c240bc2458f55223d069e1a483051672069a182ccd70692083c3098ccd0a72391c1c7861306090e3e5c0883108e5031e24780c6860b0a34239420f8852083c5fc8c5319f60d2465a420f885225843098863041e2efc72d8bd117de3b5c377420f86920f241a48613053e39f4182838f19222e04107885f319925865f98c4d19ea2ce41a480bc90c710a43098863177e396c5f7833f1b36216c37748638692218c1e4c3c9034d08ae245854f0fe61fc4914822a90c70d243098429053e39f41828413071e602c5c0438f8a72055466343059cfa0d8414f83490c26391c663925f02aa217c42d886312ca258465e87970e3e0c741c68305071d13a671f9638860b17242e983051cb910a66569577085230745e68bdd1cb6300c19f848f1b36496a214ccad2aee301c656834919b21c3465695771cfa0d2421492c50a6a33bc5cb848f09d110a673e834919c233bc247854f0fee1fcc3cb8d9b08522e5a677c349196a328a670c49f04d6456a656c70d261a335c6564cdf9f9a56fa603d18918fa30d4603848f251513a61ae82fb09d20e3410787a50b9a1e5c18e44e98f221fdc2a984eb09d250b2214d68f041f1f0c2fd848f3016101c214809f1006086c305984b24820a241074ca9893e32a2063c0c70a9d336669c8cb582aa32d266bc53d199b0d240d34cb586ba0becb7b4cafa7125f22656ccaf02ce2f1c6568bba995f2ff45e98cad8a7a3b5c3bb4c85995a32142478cc4995b122ca224ca9a2a61b648854c8f8a76122cc1c47cd991e1f346114ca78b4e60049068e12993b122c3e245c7a40e368c41c85c730d5112e2d083bb2eca09821b6c36d08965ec2242cc8b090a32d2645c49f0a66454a307c3750c1d321e97a92932885320e2568535105d319629a8b4a98b719e4727452f8a5e30925c5c77318b1204665c8d3b1c7235f21a1cc471702204467b425384a6) (q (ReplayFast.packedGroup 6 0xc1636c900482a70f5c5ea40d787ea129a053c70f1be21f7c01c9761298a029c37b818102fa0dd418781530d4a1b0425986832b7a157428383d5029658c4a60855b235e4d1406b84df166609940038bfd17ce14dc60242658d0654fc39484be81af45f436c86d50a6210742f98e0f01ae5e2c19f83d7177a2f0429b88ca81af26744ac8b4b05c614dc59540a7814e00e439287df2ec20784a6286a50e0617842eb81530d8212cc34183c904ca05e40bf80d7060a45b4927800708422d3a182c6a50e061b647f442658d821a9438185e10d060f24259898f0fbe5314ade92b31446137ca5186d92c65054e0a9837502fa06043878df100720c3c35286c109661a0cade85070aba53041ea855b0792099436c82c5800e0b12132c34905f625620a9c0390d4a1c0c2f3830f02a6029c13281791256035c19a86d909090b160ba83071e69099601c87250fbe37c42df86a50972052c8bf815f1b8d054e18780390d4a1c0c2f086c1014e1f7c13286d90da60f240a9817901ae1212132c0392ec21f7ca6286a50e06179c2eb826502f2035c12742658d06054e35287030bc21b0425995bd0a0e45c40a583f722fd029e01c86a52f9500e603580a704ca00e418781530a2a4062053c06b014e099401c8d4f016611940ba82ff21f109961628265067e0cec0bb8039014e1c3c187953f062e0dd43078444858b029c0bb87df058a099419f833b00721b04182831724c653141ba9457056a5fac10f860b1fd240142f9431797922efc5e08bbb0aee2f1a182c7df058a542413242c584ca0d3419d81770072029c1a18bf706ea55b49318c010e4a076c5a98535211a305a132c2c50e1e0d9c36c817700720c3c29282650a290b1616281770e1e53646a783670db200e41828515169614d4328915e858b029c0bb870f06ce1b64a6c822b0dae1b4c01c86c1062e135423983770dea060c37b94c507920b14b0584d91d66249c1da83af08ca0874a268d550ed60a34b694473885211ca1b3c17700720d9c910870f02ee00e46a794d9060a14545a58535221e19462898bd90b5709ac0ba436786ce0c3c28a90088b0741c4772451585fe2fd2232cbfd0a6a2fca06bc0df01ae068c223c13d032d111624f902907af0f5ca0042e385fe2fa2116c22d17090b161628447088a136201cc0a700720c3c171806b01661194405817488cb02cca69938f02fa05ec3ef95df03c205d4a6283071902427c181876a80731c3c01c8349061e0bec2924039814e00e417194d908ca1c3c36c84d58c1253440be87df249e536c26c8e050e060edca6285e706aa1db435a92f685c701ac05382e3061e00e426a858306ea14522c1c6ff0a2b4c341ac44d581660d246d3817485c70c3c1a4817705c6124c38786d9092b0bec809449385f640221c4c19301ae302a171c30f0072029c36094d907120dd437a86f708ca0d6415a86d90da60f2424280df1d76068c20982e2871308aca6c830f0072029c360842908ca0e2436c848501be068c09e82e3032e104c3158d031d75121617d8f3485c70bec95082e288e71b043a194db072656cc38181970bca035c4694389af961bcc1c44465a44200e2214c92b028638bc0cb440f9e723f0c0b68ea6858b556404782c48793050c9a24393827a5322162c9a1043a0b142f9438986b25e1cb49866d055e48da162c743086a5b4426c4039807205da0a8c38f09061b8436c90230a92407a01cc2c50072054424f8c850712353c17d90ea82a300e416281510692127c642838f1a9e0bec3b3438fa0861b6480e4039814e00e40a88349071e353c17d8304871f0d9c36c82648713127c6429048858b05441a480a7061e0b1417d83050166577c9c794d31a1a0dd45c3857518990c1629294d909d20b8c36c90cf1a66432a171d0f321da152487242c5814e05441a482c500730c3c059815302ea53641838038858b0b8c1b394d9060a0c3ca6282c503020e2417d90ce87130c3c29a8b4b219613ac7bb42c5861e0b1429a90a1183e433a162c30f1696431c16290ca86cf0c3c8118c6520110b8e36c826529b20b8c182d77d06ee02fc51286a3034637c471f8f6a85c70c3ca6282e3030234941878535169643b42758f7a85c70c3c4cb85351696436487682c58a260d8c5ca4265861e4144632901282a70c3c82b8c6520310546035815102a614cc24f826519f232147398cc884cb62cc2428cd319d209ac646415380d614cc0a8849f02a63214387915684a71b6cb1c415380d614cc9ec8849109e1fbc33e8151069245d4187829d05f61a8470e84ad1942094c6684151814e4e741ba8359069214cc81082fb1a9e4332053c151014e09945e6815318420d3472d8c03136621c2132c153014e0544610834d17f209945f68c03114248cc42989950d9509960a9806b014e05445fc8c21069a09943618d61183a372c42a871f04d200345aa4269851a5bba132cc2117ba38e460142538a760b8a0a8c0a702a601ac1a4815119f634749ec867d10a2214c42a88030e3a1c7c12988710a9e314c1328c9b1a2e122c66586c31ac2087c006860d23862e3468897211a35099668e82e319960bec05e839310622e32129c15300d6029c0a88d1d27b221244d483491ac24b14132835918a656bc5c6870b04a609a2132c0a702a601ac96281511a3a358468b826904ca2f0a134cd170e16) (ReplayFast.packedGroup 6 0x438a053c01900f200e4c3980a701d703acadd811f032d04b60d98df10fbe00e400c807902fa515415a86bf0966337c34181a52636271c1bd980b1bd607840a1956b09a2477c014812d039a1ffa0d2c0790d06006498681b302fa515466f8039096637c40c086bf04a608f40d286a5271e4d7428641a580f2182c00c90c9036605f4a2a8cdf0306060415a86bf0072138c1bd80a701be08ec6f587d904f6069211ec4950d3906ce03c860b003206cc1aa90c8836706cc00c8039263611aa0d9c079056a204401c8019271e5d8435280790d7e138c2598cdf261a1a0c2ae9171076a127c0dd92ef2092147c26295a307aa06ca0dec2ed210102dec0a8fb2814f103c23d85ba80f302dc03c803900320d641cb80a7023e477c23540b78072006403c80a7023e477c12240a780f2029c11e803906b200641cb882f08fa5314aaf81bd097e141429984b309ba3394c1940a7905e01e401c80a7298a557c1b8973b2ada4d240af80b6814f029c03c882f003200e4a62933505c511f603c882f01ca1c8a235d0570d6a4062122c2452636406435a88ee848b006401c846b072e406412297890da623ba235c0a7048b006481341e1803216ec35a840e837b43dcb608b4b165614e48b341a59f2a30f481a847b1f863df40de8eec816f198c26f4079803200e441780b72ec24e3c98d9873072e06040c1835900f102de4178df1003200e427181a502f205f4a68817b03c243e484f8f7d21ba3ce47768833019a097c3ab8741016e590422a8e9f21d507860d2882f02fa0064b608b2b169614e464041a5848a0d644178df10fbe08ac00c8039034a43e47e1909f03c210a4bc3840f0cc619bc40541e19c4e37c4271818103063df477680cd037a43ac27496311d3e11f491e41bd81ea116ca37873f0eaa0c4c41990f11e72132487b41a5848a00e41ac8d7f105e1f7c00c86b521863f6c2358e6b09c606041b88f9d187a04c407a81db03c21d3408e81a50d4e41ac3ac86d70ee206f47a74245905e1f7c11580190072205c053880702f205f40bd815f02ba55b48bc8d870cc609f432a8244900f205c053821f00721b0c41787df00325cec4039457066e12cc0ed81810cb6198c3368507187a0f24a6086b502e5205e00c82e3902e1ad48694079814e3e0c77790d3222a0bac171908708ba01e4884482f803200e4408839706b2029c813481180322044b608b2b169614e482b481180324062405d4c1314656ea3fed6370fa91fc60b78fb28fab381c813479592ae3a623bec4b307ea0fec281865324311dae89791290a92448a3b3c3b70d0e1372395d2a102311bfe2a486f38c664592378cf4d1fb205bc88946ef8dde42d224ac55b0d4e0f22029c053092906ce7d981b31db10c0e2368630848b36ec1228303215241dc1318eea8ddf42b477590ab22ee3ef2372c6bf056a08b6070822c876b12cc1da41738dca05c40b98f0e8dcb39ec0b78e82845b08b4b6646d79c2e499a36ad07d1cea3dea122c2451d4a525a1e1c39507be56d41e1443181c610c2369d6c10a7e0b8a35acb4b2d8214e45954117884a045a34ec92b099255ac9aa85048cb3501c8e2837a86d30d941b4836302ae2daa284d6e11e250c5e259850884b7096c18b42c5a03e0b14811438f871e0d0a32ac02f097657d2140c433050211e2328c54900a9137e282804f1375135632986590a0512fe32986590a0d12e6067845b28dd125610d83d7049912165a596c117060b8a23dc47b169511f6236850488f70b8c2a296c085c70bec17144739fe63d841759012845f08bc63840d781ba035a222c1711d2910864a1858f117102e605c901c87af50248f0827c836f1a9c0db40d788de035a1c7ca7f02a2152474881731e3d0e261b2869b257a20521b3cf5f1eb50d0e3ca838e862f097c76e42659f8a3cec0b68ea88033006438641539b7a0e3a05ccfa902de3c72053c34906850066387803902a6029c35286c109661a0c18b80191256141c15a8592803300e436086a513fe12cc34189c70c56493c7bc8e3309be45c41328da904664aecb6880b900310c5e3878683007212cc0a986a513fe1b041da83890a621b5436c8683007212cc352815313fe18ac05386c11b8a0c5cad095e7056a063c23e867102425764a5843058a6e4a1216ec5a70b5a2e8a0ddc4b330625d4a0a9c36700721a9436084b30e1e1a0c0a9892b2b7a141c264859305ba35a472f41538e1e1a0c01c84b306ce5d8435286c1060a0d6c1ba815309b638cc26f82650676001c5a78175178e06ec97a4153860a1bdc1ba870f061e1a0c1b380a700721a9436086d90daa14c424f815307ae37140c397792b7a0b746b48e4a87af054c24f83171ffd0c16387830f0d0600e435284b306ce029c38183050bc2108436c8531093e054c814436786ce029c1eb44218d4a26dc36087030bae45c469886e487af0c3c24a43b592560ebe264850687130ad48b843678e1e1b6418780a70692124a18bc0e1056a5b32182c0390d4a0e2202ac3ed00a90b162a4901c814f00e4bb086a5014e57e431589ff03060604162870f062e531425996510a0e58c4a60847d060a45b419d8007169e304c0ba8cf1178d0b1601c80a72bf205f40c081832ec20b1438743178c1213a477e42c5a98a0c3c31586a50d8212cc34185072c62530423d8efd08fa0f2418282c50dc9)))) (q (q (ReplayFast.packedGroup 6 0x2dbc316837706ba210a49ecc9906822edc64a4843868219d417f86950542502c3c687a504364a4417745158d221452252c9fb04fe055c4f4427f93f609fc4f786a113d20a844f986bd094a144c9fd89f9107200044f884ad0a6a394a13fc6a504fe27e4ad989ed13e627c429b89e906ba122c88f849f30e6263c387427f93f627e44f889f3132a24f429b89ed06b61a944f482a1094a0bfc38784b30c16263c4f5827f0816210c4b4811b2b7a59441dd85db13ed210e2fd84a50f221e4c3e18843084e54c448583a70b424cfc4fa4995aa3227ca49ec9fb13f21bdc36082ff0e1e12cc341860b0fe2263c13f893d0db22654165899d28be58f44188248933b439c48a95d30dba265ebc78b76932b27a44f3830f164124f6220893c931f12cc352953f0a620d5c12d926d249d262e2fc8982931308ac00c97bf23be53140a1862f05b247343348c0d045125ae13e8368821303f408449658cde130c8e64961867e3cda45ec69b0d42298a075c679060e0d9407542dd85ba52cc5d585ad17590b765d382dd174919fe110867e88b3033c22c88bc92b30d7451649578d165a120e9c9a703a600ba4a6c69528551de635d8175147a2a2c146840b0bf61de24a1ca271452203c130492d82ae284a493c5a10b4e330232fc65f1431247e5098365286d245e18a8944922760fc00c479f8fda4a643cf490f867e3e92483c3552cfe182c10f94552d921b7c481c07104066252480c30f0a491ff63fe82e28f0b27f44f789e9094a1e144f848ff812658ba47ec9e10b8a2752477c80f1495237e259975291af3644533443182aa2b52005c00b0861125600584948cb3002c32c422d801608b21e4c00b07910e4e0058392827f002c09f48d380164d12465c00b131523160058906914b002c83740c38016030a05ac00b0169218e0058eb49063002cb66482f80165322416c00b294d090e0058242902f002cbbc45938016164a04cc00b01312046005923687ff002c1ff480b80165fb20dac00b0369201e0058dea8f5f002c3d747ff80162292114c00b04511fc6005898e8fb3002c91e47d1801649ba006c00b00191df600587d0811f002c047426d801609b23b8c00b2b89041e005810689ff002c27f47678016508a081c00b02051d6600588fc8e9b002c94b4743801652b21d1c00b074503f600580fc8e47002c90446fb801647122f9c00b0be519c600586708de7002c315923c8daf5b6c00c46d3b14e0062367c1d51fed124624881748cdb34ac6c88bfc8cd70d1c36746658bf2180451d465f8ee628f232bc36b1f2506ee39295f903750f9e31583e68bd74d3c59845e9ae3222820d2d56d034917864b4843b27f512465c58d3883d331f49168c3e80ab51a49a640458cea600442787ef10a2200c2fc891f129a24b4b6b9727008a07a424880548bb7245c2ecc6910a81156e9248260876b196c33183b52611015609c80548ab348ec4e545418c225fc228ac5570b4e1502251c3772ced125e4e6834b13c50fae9d385d487b7184c30f8a4c87b30d34b7143a985f614520d3c33d034d07f603881fc86db14f498b432b8c420db2178c3db07b10b4635285da8043009c010413b825604ea0f0c0ab03c10ad6200877c80db0d0403642058d2a0bc20b6c5fb23e501661958192804300846dc40378946075a005cfa11cc600dc115800a806f002c02c804f009a012c32f866b0ab626dc6a18dc31ade25aa005c2b500161b5cae985e9001656c436b400b8cca002caaf874280170ad400585eb0bb2093c575957d0e1e178432f85590ab61bec65f8d6102ea067c7358e6f2b1e169429c8d2a80170ad4332865f0bc20b44abe800b2b2a1b4c0ce400b801600dc32f85e10cd619b432b86fb2b3608146b08e6b1c2a36fc7378d8d1c4e0fac24b83a901a205b409a853f0a7a37849df8e0d008a1c9c93e873f0eae57ac4198dab1b063732168c65f0bc215642ad97bb15d655f438786fb197e0b446b08175033e143c30c8e6f2b1e46542d28d2a8daf1c3c6ff46659f4237fa102c2052ae90d861b08a288abf05fc9f541c98392278c1a089ce85a315642ad85b7197e561c0ba420580160e9c32f866b0cca156432b820505a2157a369cd0b0e051ad629e853f128d1ac6032805f0951016603280588bd3002c1d385e90bb2338a34ec35d1e6d0c2e3a6830b03b5160e3ab83128ad3513c704455d8cea329a0dece8705d206f2284c1750a262c1226fcad72065125633481052fd9121623d90f688fb0d8c552447b85f60bfc55e4429a0160bac7f6427b87ea09ea207c01902c90b8e81387f11e4d09ee21f8ef484df23142b488d6836706cc569425b800e0002129d075203d02de05b9026848b194c416423d93421d9a0f0c60d093a54bc26897828367055458a417382e625620d2c8df02be00ba096c25b0b0503ae347952d0d61029e379915080330c3c00c40798a12402201cc54921d5006601c801900f204b494498730d7e138c259930d0d0606cc3ef80a708aa271c0d280eb02f205ecbf5876d03be078479c8ea71efa26bc77641e18d6a30f2075c1a5045637c43ef8019007261cc03c80eb03c10696a688428814f06cc1158df10fbe006403c812d2512337c341930d007212ccc3982b50d7e094c11e80a7029e05e40bd97eb0aa245c434686a7090a0f5487c8f391d4e3df48758eed04de) (q (ReplayFast.packedGroup 6 0x30bc3158a27069a24fc71c8075189924fe40984e518c5230e272881310b2230c51391930031230e272881310b22d9463681750e1e59bc92c48599026216449e817490b3204c4fc8b930bab0d7415083412e3e05542ea45e18826230a2d8c2a1068217e433a85c528164dec3c688392a6216c42f0438b868236841c5864510b21e9249dcdf325be09a20fec1fd053124e63458acf0ce123ce306821d0be523a629984d68867012402784331aaa1ac2473c48f08160c6a461c60d0be5204ec5588128ef70eec2418e7916ad06be34f828d25fe1dec8fa85c9035d22ceb2a87fb1271161634f81d50b090c461bb831090271c3c98d806a8feb1c442cb884e8f9f34b462d47b98a6a3162188c58123ea208405f83112dae0844c4647b78c0a5ac2188c5570c22169c2c0880923ea0c44410840723d51ce629a89b68e6f14d499646ef91e656ba063c5fb018d19460ce93f6818f185c14680c68baf2af400c8a128bab4de432181ac897f141425f84b330664dc22c9d3eb0b26141a2d1c6a52b663034c05837888fb2d2c8c244678e6e277a1dfc9e1060e273215dd23f283e17548bd4037823a07cc1df8037072e4e3c93a97611442175c15d833b219100de1df868314fa467c01b43bf862a1c321a9c0bf06e23654ab681a507964c8a18ac31503e654fc53b81d700d65d8442184a506a628841d983750fea0c3c5958fdd093e0d8c86a435380d65d8425288430d7e5d6450582cb05560aa44078a750c1618945b9808f0442094218ac355144207cc36c806b0882282c53b870d2ec21294595964e861714c47d6426386a659fc30596db2dbe4b941d141f78b4613f49e341f3963e276446181f703e6182c1aa967f03ae1a0c86491ef24c62a9423e828d101e2c7439283a32dbe2ae43d3895283e707dc58f89d916460d342fc93b3109221548b7871f10ae2c940f98aa5051a2fec0eb41f7963e2764565833f03ee2c94bcd90671ca907de5658b1f13b2075c0fb8b2304c6138c4c78adf161a0ba6150835d2e3e00fc3cc864309621e3c3f7953127f625a42d892d284c72b2c0fb8b230d06182c58f81d713b20cfc57f8b0d20ce5c7c256893f0f3200fc58d8adf23265b0c55c41f793b20cfc58f81d7176e2a9436285c50e1e4cd457f41f38e1e49e20f3c30f21b5047603589d88193194c39c40a380c2018c18a407f853200c680380310339010e9cc946e8063401c01890c2807b006425240318f9e3dd44f880312176052c01e8eeb00920364009846700f642d485683fd09e242acaf287bd0eb620cc4e5403d807a3ef401890bb02961f3c7ba89f10086138c27890ad009e0fdc2339607019201ac29a853b217e22cc26481f6808702bc01e80312176010c20083fd07ee1bba021c7cf1eea00f47de80312176052c4f8804300f658c406490b508b651bc39f90bf0eaa20cca5f4043807a1f3c7ba8fbd01ea013c02f90ad08ba010c3ab811d11ce427a021c7410f7257acae3859b13d63a8201ec0312176272c0bd8eeb007a42d422d903502fa42a401890bb02961f3c7ba89f1025e03bc45190ad009e0fdc23396071d4257ac39f874905d2427cb049466807b05f485480312176052c3e78f7513e2039c2008fef05da41da018c7cf1eea13ac0f98fbd02f605f47758031028605247988833007a1d4c3ab90b50e621d0402189e71d41010e8548f7513e201fc06595eb12920bb422a825520ee1b6c20f80a306160062018cdf1045607cc7de87cf1eea13ac099804313e2098c0f381a32b76574c0648ea1216a00c432841f38f9e3dd427581f3216a1f3c7ba80f506261d4c3a3814f1be2574c3db94a51e6107ce2758549237d079e0be87cf1276098c28787cf1026417c0f981e7218a41dc02688c1216a152403584210a09098e0be90a902f63bac3e78f7509d6143c4f88f3101de00f485a80e7077e01ec7f789af20ee09f413188e882630acc2b4411d8f9e3dd4098811d09e2430a4f8c7df200d27ae85a92bb2155272e4f58f308f6f272c0fb43bf9e620f7420083fb07ea42ec85590ad026e0e5422e84e7077e1edc3a3810f022227be15980188f9f27bc775813d033a068c3e78f3102f23ef486180c901be039c75081f7216a116caf6946f217e42ac39f84c50e9242ec09b949a93df04f4abf47cf80063ef409e90bf0992134485d93eb215605fc86183e91dd6068cae980df216a3a8422d84250a921f3a4f6d60f25b903fe07f8179275527ae26490be93d3041cb8649e780ee272e78090be937703e404696db02d1266e106899a91c7238c76342b7a1de0adc7a349b782aa53824d9c40500f60834c36477b8c3a07543bd45a382064b0211fc5a70b4631ba116c23f045915a62b48832935f012c987484389661a0c3f8447789024a6c23b42bb84fe29dc15d8a748c830dd400c884302ed0a3e1a082151bce19043228929051d210e3528c748feb18acbc2806a8e430d1c39047098a961fdc3f98803245236c4bab45b38fea16ca297cc9715b6210c64d852f1462006438497b30a651c2600c8e671936324c38491670a72324249ac935206526760be96de83a314e40e849958a7232ba421c84315b51e9e2cb87a6927b0d0464348439462006442198a71849210e64a8843067e2edc5b74843908618b41bb82ff06ba182c5188019067e0d5c80d90c72f7e5aea421cc99127a) (ReplayFast.packedGroup 6 0x74024804f001611e4051801f122622da00fc01b014621b4026801b00c614ec00f800100bd018e00e801b0146244c45d404d80360134024804f001611e44ba86b500360124027800b08f2251c11588e0809b0124027800b08f201344af8049009e002c23c801b0d6a019c00d806280cf006c6a1404d80fe26fc051801b10da019c026407fa42e216c914807f114225fa03fc547009b006c051806100ca21b4291805e803b006c051886d003a0134024804f001611e400d807f128e122c1158c7080ff0124027800b08f201fc29a853b129501fe00d800100c70124027800b08f208ac43a405f8016013c024804b09160bec471404d803a006c051806100be018c032804d003222b445d88db11ba19f4422404d809a019e024804f001611e400d86b512ea14ec4af404d803a0124027800b08f2006c051804d128e257c4ae86a1115636cc33d834712a2364448d404d8016013c024870b0a590076024804f001611e400d896f12aa14b400e853b0e16007e024804f001611e44aa804b11c6234400d804d1a6a18dc4d5909105da0754779837711e9007605188d102ee006e115800b0146018402f804f003a006c024804b00c6019400f8d352586019c0b4818f11a2235446688bf1162169c0aa8ecf0c8d019e030805f00c6019400f92c31a6a08ac024804b0dbe3f7c02688d111aa233445485a703aa3fd200fc70d0016013c00e801b003e01240338281135e001c296895480cf08ac03380a300c2017c031806500fe3bc4171407f80160124027898d08f201fc296895c80ff028c03389af123213241a3911280cf01fc115804f0096019c82a407f80fe0184031891680ff002c051804f003a006c00f804900320a0429688b680cf1324282400b80c2017c0d180670d62182403f800b0d065ae44d788d1000e32c203fc0670d6214c403f86b100be0194253841300ce182421987ff115222ec468806100c6108c46e80a310da14f4005961b130e22b2219c07f11762344030806300be019421188dd014621b43bb885b245222c439c88be8847017c0328433094d01fe00580a300c2017c031806500325584b6d8ef080cf018402f806300ca01fc03388d11de2108a033c07f00ce007400d81690847002cab0406780be0194253807f0866002c24180a300c20134024806311b6237445885f90c260d1c2118067132222a203fc6b100be019425386f300165b6c02f8065094e1c2c05186c30d620064468800d00fd002e030805f009e01240318065001615fc25386b1082621e4c31843309023bc4194829911021c2c82a96371fd11ff63fe90549103017c0318065094e002c43c806101463bc484c84332f6a006243cd2e5001515fe005806100be5c2a005c22b0036028c44095ab001621e402f804d0096019425386b10afe4bbc05b92ad11f12206005805f00ca129c35890550aff013c0248d550e15002e005805f00ca110429884a880171afc43c80a300c2007408c80190afe182c4408da9046646ec00548818afe028c00d95ab0db24bba43cc35b10f115fe05184a10afe10fcac448798092012c0c784830146018400e80652dbe0464456887928aa32ac7808dc490f3028c1a488d100c2017c031806511b61c442fc867d10a2200cbab88a90dbe574446e407f80fe22a231bc96f0c6e255243ac04f009640f47b1904d11c24b3a35ac0a30d6a21b60bb81f28fa30d5419b44518c261142383d16309324522371c6992f591b7e1b98d971dfe1f42323c049009e11e445b4637877a26aa17dc8eb22750a1e030805f00c60194961853705f625fc4c2848b0b4e0a1a17dcd3512f50a1e0278049227a117477d40a380c2017c0d18637050e227c35f805f003e018c17d860b0146191c36f86e31d0a092c14c4647912a227432384a5101e224469a870c8c8f18dc4f58d8906e221b2125c21b0496094413b822c85f721b4323888106760a1c44f806100be018c032835710ea0bec6c486371a6a0ddc44885750949191e1438355113d18de11596b910d90a1e4368287112a1b1431b84a50e0e01fa31bc6371102221444a85f9050e229c02688b5245a220a31bc895050e229c42b885b0e361c4443c879710be200c2fc805f00360d044b1928f111e084430385950396464c2d080ad2e9218da143c895113a34d44488287101e1292143c89d1a6a2244308804d009218b410d9819050e0a241b98647068222024f5c04d009218b476189eb10d901fe02f806304aa0a3403f49eb80c2017c024804b00c60194778818e93cf1854c2649c78a6e4a323d9d4db27721364281868707e509e689d8de5229d058634f87b28177041478881608027507c202923f04021a9c3139737096659440a0807b002611e4b4b80bb1265004e25996510282507c35386272e6e101491f820100f61274009941d29aa09e43438419083619c40818939005e0ab44e349d986c60d745b3473796be2d6c5ae873716ad272e7f2834d067e31fa4dbc2ff05f6175a492c5130a6a12b462d8e2112491e9e3d38bfa92a71a8c56c493fa16642e42a490c0918719c449c82a926dd21661b184a48fd71b640594477a35a11da3accdb706ae1d623d1c4b3098a141a30ec50f0c7d01d603a870f29a501d640980751762139463d8a911be626a43d1833f0fd6306203ac859118601d22c2c61d0b0901d6272881318b2))) (q (ReplayFast.packedGroup 6 0x274c29f82b1139e0d5412e814f2a7e02ec4e842b1853e0cf4195425d86fe3522111c9e100de279410c84a50c42088c0f9836f24be21743f781fd139a1a3c5b191750b422754a0f806f13ca277410c84a503fa27341b7924310ba1e3c4574219843201bc6c5422380de267a10cc06f06aa356c4ed89df06aa01bc4f283650c16088ca1089e0840b0d6cbb841fdb07e01bc38640bb92fa275a044c0890176274430081fd29c6273a0fec0bb13a2364417a89da81774e6c4ed919301131b144e6849727ad01be044806f13c6125c0fe81c8811301bc4f18089017607f615383511b225da44ed84a513be5a544f040bb93c227340fe829d017507f6037944313c502ee4e6830700de278c33e884f0f0e1fbc15e81b913be54c42d085ad0f6a276a044c9cf017612940fe808913c201bc4f189cd0cfa273c0fe835d0d2a1714c3a940b13aa143c3c684b30a0e046ca1541fd80de278c35288fc81132784360868b011219c4255806f1246278a044c9d70c5a01bc4f186c110ce21ac14d82ab055249fc0dd89d10c022784a2186750b8a248c427980526f612bc258878f0fde022410c871312d2081495841bb81461d3205dc9cf00de278c49e89e0812f19d42e3407f8fde224a037c9df03e6278405d851313aa210c352850f0d06182c03f80b3033a1b044c7850723ae40c49f58103077649940dd8dd30db21bdc18e839b07e626e44e683bf0562048c01786790bb61bec1b9806f1c7e025c4ee84a503fa390c12e40bb85fa1a8c05d89dc85fb1a0c0f989e100fe1b04338829b01762774392835b063a27341df82fd0b425bec0e786950f9d0c7630586c1054e11041ab82cb04960de217ec0bb13ba1c941ad89e1139a0efc31f883f1072200c3cb82fd2062274431d85fb051a18d425285cd280a0c744e742fd83e60c3c1df898f13aa00044eb853521dd02ee0f989e10b4e02ec41f88031c7627444c7853113aa541c22089d7095a273c4e686bb0a2902ee17f863e80ff01fc4f089d7094a12cc4ea857713a214c4a83844108cd01fe4eb86bb13c219842559405139e0bfc34a82a10966275400085130aee14d463c89d121de276c298953f0c9a0c3a033c30f28be11041ab85311062093a032c06500fe215438f80bc80cb019c1a58a9f03e601fc42787ef18b6543c8ba850f0b422b6c259806515c6169c572406585fa1a9cc0b81cf00c9002e00580ba8afb002c4614553801624e22a3c00b0b45138600589b286a7002c1a944bb80161902244c00b0cfd074e00581d2834b002c0d243e780160f9a240c00b118108f6005823c8867002c32a42278016089a214c00b23a1108e00585a8852b002c14a43b1801612221d1c00b1c350e66005892e871b002c40841b5801606d2172c00b05c9076600581d88013002c004436780160ec218fc00b18e50bee0058c0c85e7002c56742ed801656ea16ec00b13910a1e00589c484df002c4de422b80161d8a0dfc00b097506a600583a282ef002c4d84151801626b2079c00b134d028e00589a28107002c4d0402f801600ba03dc00b00f5019e0f993cf109e1fbc62d851300ce020c0518b00810707cc9e7884f0fde543c62d85130b5a2c12033d3cf109e1fbca8785a105fa12cc0518067283e16bc2f593cf109e1fbca8785a1283e0d2c3008679164e020c3529245165d020e9e7884f0fde543c2d0941f164e0d2c62d850f05fa21248b7878f00ca15f440a8b2f2bf2141c1ad811b1299019e0f9829d05fa180425980a30696211c08593cf109e1e1c33c82bd04de1fbc62d850f2a1e21443e186b70566054457884090efe61841d38ec92612232459386530aae503430d971500ce03cc1cc8083035206fc38c4151a79e213c3f7950f0b420bf43538067039e605c5559667154d028e34393cf109e0d2c5cc406780ce143c62d88390e3601fe1a5944280cf0d2c032c679053a1a54365884f0f1e5f1c179406380c63fac214406386ce3d72030c00b09a2045494e405f85fe297a027d5790a56102c297404d82aa17e49d9884924c226a418f401f8e1e007600e872506b60dd41bb86250d460064360800b0c160d5c6db8759003e013cb31804d1379013e0058413238623cc026d36f0cfd007e220801f16b2310461d8617051a0bfc1c887a91006612c2988c22803f0d5c30584410d160cfc00d8b7b0a62205c5bc849f16da05547e2401d803e0072025c7df1be216fa00fc6d30032007c220860b06ae078cb40804d067e006c1ae804f00be16dc02584d1274d017e8429103204a1f7c0c093b51f020bac868404f8b42165416e404d803201344ec8b67035e16842ca823e809b002c34f80190d161b0440782ff16b22d7c315804d0a1e144c5ad86a5102e1d8c110808f260d01362d3863f107e210440688030e3a150471d877b0aa5007e36986c106ee18b4bb0800110da00643058357280e101c024801f188230dc2d382ff0a2618fc41c9229104630e2025c5b700aa4fb2024c21b2cb2003420d84e0803b1b4c130801d06ee18b4bb09407000221b400fc33f06ba00642208357126a440487f8df1100e152480290fd13121dd200ec6d304c200745d6833f06ba0bfc1c687a50f2e5c7c5c8401d8da6098400dc33f1275002e032804b0092013c03080a30016006c23c801d009a007c291822b10da054443a833f050e246c7ef88b6803f) (q (ReplayFast.packedGroup 6 0x69629a8a44827f107c79240858c0a0212037c03714f5017e52e805f0e2e156202fca5f0e2e298c52e86c1143a1af452b8695034a18b402f800d0ade14bc35185fb14b60c44037405f94ae297438b8a63143a06942b2835d00be0004521848b027e10a4298930d0882032437a830f085a4352214ca4314ae0c6c297413f94ae2974521848b0e2e298c50e81a50c5a086c305868306ba017c3608475093e01bc1bb90d528d2019c187813f28be10a41598f8519863cfa23ac5650d060004360853108820c3c037837721aa4a84216826791a6136210bca5d14ae085c531854d0a7d085e52e8a5704aa069625286e714be11d40d28a0706ae085ca9f852e842f12943738475034a281c10c8a1d06be17ec10b8a5b0aae239c52a41a58dce11d414686172eb228741aa880f2b4a296c52c862504ce47e4401984b0a5e01bc20a81a48ab3297c23aca6114c619d423a884f0f1e1fbc2ac8a1d00be54c4150835d0d2a5c9c2d082ef2de6296a2acca6108ea213c3f7867500be242cb938a5914b636443518a070b961c3c2ac44758bf21c4423a8a0706760d0450e83b31b225da452c9695094915bebbe8088834b0dd472881a484cf0a343d48bfb107e242c52c885104ce29841a08711143a364450342678f520a341b18bfb0676095431286a300de54fc29785fb042e142c50e42178c4a1a8c36084a5051a185cbac821504ce281c6ea8a61107e0d5c305805f0eb21a54150890b2d3a54fc52c81cf13724e9c2cf821726f9156e3518e050111153638b8d9114b217dcb6d835b06a20a9c3738a5f117a16ca29fca070a8e14fc530454790ae555c42d453f8a8e14fc29745478dce55da29fc3650822295218dc08914ba17ec204848b0a7e1a8c3128e050a1609fc50e97570636207c3259229138e295229fca5b14ba185452f85a7091617ec31a88270e3a2954293c5370a9d112e25984bf12561eca182c0132a790af60cb819101b20312145c4b7055e19c213cc3551a920dd4a7b423f843e5b24b3f8903039905ae10c97b2812f5d84037408588261ffa02ac01914d500d602a80351a45015629c81f280930af47ea401d860a112c00e805518a201242898c7e809331ec0008c510516012202ac01d0a4d012656a80751885007622580850092025c2478055189e14ec569801d1451015602a80850896012404b85fb06ee3814392868d04c218442d386351042207c8fa87ef2452160417f95310c7e190c2898c37138e311a04bc7b918990156225808515a22b1c2bb8ac880930214225841f00923cdc24f80550d463814569816b229e144c04b8c4682d7112c042841f00923cdc24f80550d4638140b5405584c201540ba8c4f188257bc2dc913b0b4208fc9be933c80ab098413c8c4d05fe169c873805522b109e61308513229e09e400083bd187d0126042844b0d8214fc1bb87250c161594024835700320c3c50089b7143e28745148e23124914fe22580851592025e5698ad10aee2b1a042c0972ec2021456982ff108606744e7854709622402042d76108962f9420f8f370d4a5d84225862d15a22b4c56280852869149ebb0830515a9112e225851580d607ca225d76103e50c16362870f012f534c04b416b80022b4204bc09709c6107c0b5819d03e60c149c78b7d1172372446c416b82d64e3c13085a715a10c160ce905882d7534c5694097a66a534c56340858bf6200c2ef80852e1d025604a8b5b16be2d7429a84ad16ce1a4c0b58b690cea1cdc04b88fb0b422dac9978b610bfa47745ac8075153905ae252809516b62d7c29a84ad16ce144c349854d132a2a743f98b6b2452271c00e8b64812b2d7c04a8b6b0d4a0c145b4816b16ca2a7400e861509162d7428a8537286905ae04a827f16d502565b38b650a4e09842d38095060a2da45af816b10be200c71d970509661a0c2258b568a4f02545b2861316ce1a9c5af816b10be2d7428ac30516d22d9c5af88032e0a2d8434086bf05622d5c25985312a7e0edc33880070add02565b2809516be2d9c28a885f10d22d7228ac30516d21a0c2598b670b4e2d7c271873b101a200cc0695272b6e2d5ca7c844b8a6254fc5b08007268502565af8b5916ce2d941828b690d7e138c13097250d4e189c1e8923f0b422d74100886910be200ca9384b30d062d5c3389549082623c404a8638860b2d7c5b285f916ce19d436284b316ba1b1c428884f1092203440187ef22de21a45b5830516b201d428a89331a250c1633a83050aba112c70945158d4a01d4499855a896300641a4833f156112be1198780895728241838a6c892f3e9c0b78f1688cf175cad78a28883718bc71b426f843a5bb210bc217091209ba10bc62726dd082e34585950396460410582488427088420d85f282db03ccc0540118bf6123cbab881f24520a3430b840b02da4b2c2958213042e12bc25880108823184c29c848f28b50efe208852686df0c1c5f942b7856e443a195d011201e152480a431d967234e429a8d1685fb4aa441042f589161eec29b89a4857b006439642b18816123c920426386ea45e212ed6db19b9088e2fc867530560ef440491f50bb61c6c41098c9070e5b5a10cc68b2db660fc1ba826283fb44b41c290f681770d6c3fa401387a2004a044c9df0176278c044884922de01bc42b89e4817701bc4f281fd139a07cc10c84a50446) (ReplayFast.packedGroup 6 0x1d740ac831901a500ce043873f0ebe57ac29b815a801f15240354009827a049c004800f02424b6a007c0090802304407f8fc9024e13ec271813d222a048c0bf81811dde44140d78a391dde021c07384012212042c019803104be0334058800f0e7e0f943a491170902138410390d300320434832403384123c6c86982e7210d003e0198eef010e079402392dd00861cfc0078727026a434c106820903fe445c096856b210d002607f8fc9024e13ec88484e3221a00240bf8eef22ee441c26291128013445409384fb2212443422b83e101fe011c27e84e31c5a4b040fb93eb02021a2c79e8033027e07ec01880d50e86441c2cd87bd2de2434c004813500b904fe88a9109221a115c8829873066604fcaf98478827f2bec1b58ac4824f04f409393c728623f2409f8eab010203dc79e8ead01da44540bf81811ca23bbc06581aa835f445422a845d173a44220d5c03700be14ec29a89ec827f037c09e81a281a7056c01b853500bd002686981eb03ea07e40f880d3210e428c88b90650012441a098c0ff1f91034e86981f101a64192072c0a32e89034e8698e2d03d607d40fc90872146445cb1d83ff055604548e640098ada080c71680e50012444409f8f3d01a6434c0a4899b221216340818f8309da04c4186413f801244440728203028603dc07c8baf05ba3e0c7e495492212443413884ed22ee3bba069c009222204e417c83e901da008c01581ab04e6080c7168f3d0762073411b82290ac23aac069910d027e107c476413f875a1ec43d087330e9e5e5c0878eef00324c62069ceab1e7a15b4716842501a63f242c6810681a7034ca4d412580322b8208ec403093a01ea05dc39b2c5610e4b02858f036211a42f9404388ba010a037c01b03e5011625993eb075d006e01b80192ec21a9400d8b9b008a0254259877c808b075c01b976106ba138c2d88b9f131e2dc41748b8e8037006c02280bb18c60d7c01b80190d4a37cc15087990f1e05d417f893d0d2a25a4259857505de354408d8d47039e0d5c22085070f465bec29084c907d61382022c037069a0cfc08e84bb18c5006e01b80190d165d8435286c1003601bc19d834d023a12ec0eb860b101e098425987670c4a254c15582a91b6e0f3c01784890089047619d803700324e5c633406f806e006400d806f003e0a3405d870f0882075c5fd87a90a62200c8f88c2881771b4c01b406fa71e0e5cc39826106b606bc45985a10b2a317a022c08f04a1006e00d803780de00dc53b85f9008a288408e80bb094a022403a8a47051e299205dc0bb023b01141a240bb83e65d8408e404594ee00dc03781d70cea1c3c17f80451416172c3888547094a213c53e87ef06e65c9c37e8a74808b011425281d705fe29dcb6d8d9106b60dcc539891114f901160eb8a7700de5a546c88a72802f04fc05d8017008a09fc09286150bf648bc53686750d1e339c2a3989f0b5a282446b8a1e84ff2a6453785fb0c2a2a54347854508a2359c42f880310ba1e3c20487cb08be0eec4b88a850c6a169c54686350b420a3425285950a360d94b728a14824b011454b8675017617ec2258a970b4216b454386870c0e165450b871106965b0c4274045802e5a8413f8017027e02ec02298ab03ad0116271812500de221c0228a74824b12cc35286c10bf60ac428782fd0aae169c34881252e1e0eec410881d0a1a1fbc41286ad0ce619e43f88103142a0ecc4bc97e508510bf65468d6314d10ac6204861511be0eec0928a8d279e21443e5845f0a6e29a2092c691024909fe20f849f002e02ec204813f000209fcb5082b10636295a158c2b10a760472158c805229e144c53a427f883e005c05d813f14be075c29d8c8a824b17ec2d385410ff65c3a00bc0bb027e107c362812507de09fc24f806f05fa1b1403780170aee1b1403785370bf60ac4445888d14b239140449761094a239c00842b18d8a01bc30a82b10fee1b14293806e802f1b1403784090c2a299c34186030e5249043fb883f191e022452a88432ec2129462b881f0f82005c1d3975d0ae20b2c2d083b509561872225d6ab2e1d09fe1f781250d8a02ec2048615027e107c24f806f04fe2a0c92087f70a4e29b213fc6c500de1afc30a85fb0ac211d440189e70c6a5d5c22582891eca09fc0ce86250c16086c0338ffe88eb1b1403787e90ac2155444d88970bf60224225881d08ea5d842528a6d2fca14dc008447594be4cdc536444b8c2a17ec20f89e70c6a5d5c1448f6504fe18941bb860b2d750fbe09294f685fb0bf4b8241258d060fbc36c813f083e127c09286c50fd601ba1f7c6c500de11d41f7825b08820c8420f849f027e4534289844b00bd11d6362806f083e127c05d813f1ce629b2188c14f04f102ee52783110b3a0c4405d881914a10c4605d8a51027e17ec20f831105fe0864502830f08ea0d6c1b984a52eae203c4108597149511d61aa97710cc6127c86a902906c60674214ce0504fd0c4618884a5143604fc2fd975710521c7c1af951a8623286c09f841f093e291c044976106ee290c000851306ba447205dc5fb149e0c4452980bb0c2e2d342ad827e8177293c21485ad01762922214c13f149e19d42fd96ab0c6902ee52785fb0622294c2d085a70b2a292c50280bb0e490c4633a86130d1e339c42b8547313e16b442f8a05143629241a8821f2a41))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc0428a0c82c304c450b8a09015e281c0ad862126da102c501853102fe2852057c089015e058450784b3060905860988a17006e282429c81ab077605840cd8a00835704c450b819b0262285c50480370a724a0c42d922910ba1e3c08f892b023621cc43b8a01035602fc8fd88b508f203a415a8f1a83571a6c29c84a50cae075417b864f054a0a8c1df8df8815f00dc0988a17141214e40d58a0f0d2e4a0c09f886114021c740b083bb0a0a143c2a5848308f202bc05f84a50cae486c0ea884d0c6628420b0d28310be20347cc8161039e22d425241ab87a2004c282419b8ee6175a0bfc9310bad056e0988a17142204fc500815b142a182cbb9821f06aa0c8450685d70cb60814a10415b82b619d42eb415b942204c4c3e8a16827f04c4496413390ae47dca7141318bae049e5088089026604fc18a8a150262281c03a8a050446283c35186250e4a3814285835b094a28044db8126827f04fc0988a070a2600040a2c9b7061e43ba09fc131140e14d450441379b82000a099c0891422534c9c784a5141e203c2eb4131806e04c40598a1082631c3c5088131002e263c50141318266284409b8a030bf62824205931b08aa1a9427186e7062a175c098848f09660c1450786111c76208440f91f50fde1f042ec9249084e0f7c1ca86770756166a09bc133131e2842099c075011104c650b85d70b4216b42d38a0d141e1a8c09884a5265e280c2b780168263168450b85d70b4e283c35186250b3216b45068255111104be51f8017152104b600d81f2809b0d1c0264127851a0e2a091c60b0dc9048624b901a822f00641ec401b803601aa088c6c30515043e0c28c60821b183c27241018bde06d207bc34d10e103be0a282d481ab19a412140d38a3e12cc1e383fb093623a2067c1bd12cd032e32d8db48177005c32f40b185e61d9a02bd19b1625010e32e86670a0d00ce01986d5211500ce36a8f8705d64362007c431162d002636c8d768007409c00780431dde033485180cb1d5600cc0018f8300123cf443e82372f7e4be42b44043801e015c019911100063e0c71680430f5e579c7e4911510fa444c21f910d0a9210ea021c03300063e0c0048f3d10fa06740bd80d4801f00cc888800f0162010c88640b181623bbc019911100063e0c0048f3d01de04bc05d80d3221221f4189902722261d4c3ab875b01ce09ec3a387e11c8215a475580cf0a3a0acc6c983090032469c86940d381623bbc019911100063e0c0048f3d07c623dc88a40bb81623bbc019911100063e0c0048f3d08aa02ec069874b2211034e22a80b11dde00cc88880031f06002479e80ef07ea21f418991130eae1d04af58f011d5502ee00780332222002479e80031f06144405d8e408163003c0199111222a152488680d307ba0f8c05888ce81a700cc888800f222a152488680d32632444c813800310fa03dc22a846f08e244242828101078a166c2bd9107086e11da080c033000621f48888f8300123cf4077847e81ef002479e80031f064ceca4480d59f923ab472040d380664444001887d1f06002479e80ef025e0c4c3a987472cbe27bc08740cf80063e0c0048f3d01de04bc05d810e801f00cc001887d001e00cc88880031f06002479e80ef25a602ee019911100120fb41f483f107c64434883911722121ff424090d300063e0c71682eb0176421a007c00f0066000c43e403380063e0c0048f3d01de04bc0198fc901a6409c067810f05263ab2067d11500063e0c813814b00123cf43a28751019e20ca069c0031f0644540048f3d204e052c0698019019e3902069c14b00063e0c88a80091e7a0acc2b480cf89c613c488483f70a4500ce88a8033221a002479e80031f06034c813814b02f63bbc06788a322120fdc06a8019056615a4271852281ab002479e80031f0600cc88680d3222a409c0bd8eef019e228c88483f702963922069d0272be64454019910d1dde116c81391130296587475595eb0e7a131439895c1220d01761f08458806758c4813400f80063e0c0048e411e790026813800f222600242649111006601ac021c549222900ce264800310fa409c0a1819b01b23bbc26891071bfa3aac0018f8309924444099805d22290026813819d204e00cc00489c100863aac0018f83222204cc88384e302f64454777800f00bb032c2a4845b022d010e07c94d1289605f44dd40338012441c4e0911107d2000c7c18fc9222a16f44e09111222a409c2a4800faba64432004c4d12225000e813911500664434021800308b6157c777400380864fac716804300063f2407b8009222200cc88683ed222a152400784e302fe3bbc067946f0e7e1eb43ee911309a655ac26891070a3257dc09c910921a60b2427f404380124444019910d222a3cf409b804300ba3bbc067845b01a605e400c8fc9056603c4a37873f0e92044202ec0431e7a38b43b8805c81a7010c79e813d0332037c02ecead0261010e004800f09c64444019910d07da44542a48f3d01fe3f2407887da8067574c00780431f9200248888f3d056a04dc078911300ba043c01b8749006502c623791088067010c7e4813d222a4b6c780817f1d5600cc777405d9e023ab2021c0e712b5003ea2894311f920024888911502fe3bbcab98f3d2226003c88680431d5a006421f868b1d01010e79e80f1222204dc043810f0e8a) (q (ReplayFast.packedGroup 6 0x59c0758a4282cf5d8439288ef094903ae35d805b04fe006c8ba8513095a20e491488230b9e250205dc05b04fe006c0198375060e0acc00c830f02ce03ac8ba853b107248a405d805b04fe006c1598019060e00cc1ba830f02ce03ac8ba88410e3a323c535416780365d8439284a502ce14dc534880f14d5059e252814586c6436a075c45500b609fc01982b30032297410b8017094a0c7c29740bb881a0c44aae403385de0acc13f80190176017c2898033144e016c00081450a6a287a05dc033056609fc00c8a27060e016c33c9761012a0a3430b80bb1436249c4a1829d0d2a0d8ca9a923f0b923b0205dd761012a006422a898f05d100ce159827f003200dc183829f00b60acc13f801901d61a4c8ba8839106e1e5c3c595af094a0ddc187835d01764b84b3b90dd0236073c36c803281d70c1c14f831900b60acc13f80190cf2017cbb084a506be1e0cad781cd246a1e6205dc35d12d1016e159827f003226dc01b82fd0d1e19e402d8b63106e45bcbe184a5017603ac747872d2b520612075c2fd0d1e016c5b18167106d02ee1018271286d016e0ab85a1056609fc00c89b7006e0bf4347805b0c32188430f84a5017603ac1ed818583b20d4c8fd8a6906760a241b28539056903ae130941f0b3902ee159827f003200dc17e8679009202ec02f851327a902ee159827f00320bf41878621094a0dc4386933880b70acc13f8019136e00dc17e868f0cf203ac02d851300921c5c52a86e904f20a7442e814f07121e1c4be81cd0a5e542415f405b856609fc00c85a10176016c13085a7144d016e13f82fd01d6143c35f827902be1a0c259830900b619c4156822a80b70c2413f827902ba057c27182b305fa03ac28789b70cf2198c02d83cb005e089414e8815071221740e687870f1e0b044da8a8e80b7198c4db830f0a0a061c0c2805b06620d94bdc430984fe09e40ae82b3003226dc187803705fa1a3c74786e910ba1fbc8b9850f06120c34159827f00323a3c13c89b7061e14140bc9014861b1a0c2808589097e4c24298956b237a1b6c19543098966168400c85030b124cf40da40bb856609fc00c82fd0d1e1afca0f86a71d1e1ba442e87ef22e6143c05d82790d0612cc3388503079e0e8a05dd41f056609fc00c870d261a02ea17ec27f056600640ab881914590bbe159827f003200da13fc08905660c3c0ce8307069217420d3c1a704fe287c00c8ac884ff0bbc373835504fe0bf400c8a6705aa29aa17ec2ef0dce02241aa834905ef1c34001427f83ae29b400c834904fe0f0481142ef85de006453883750e4a299c5368a690b4a3c1c24684a485df2d2c1878089033a0d24292847c85d70c3c5a59014834f069c587801914cd069e175835d034d0bae53680191629069e17581a714e2006458c42eb860e0bac00d801914d65d642d684a52ec20ddc0008a550a26435cb3c912685d70cf40ce81f31626240405942e985ba005c69742e789b203241e442dd802e28f216ac2ff06ca244215ad2a50dd90ac61528b3f05622d043e380888563075cc5582a5833a0a9415885d706ae0ad2158d21d054b067404481d7054a2b9c247835502d6175c1a48003203a0ac438680e916ee498ca5b42b1833a000c7fd870d051a498c55642a581120674abb82b1155a0b541469001054a3fec15a83490432175a16ac2b1155a0a2416a835706aa175c41a8ad285ab0ac4abb819d162a075c15a86f315ee52e4245853720890ad60448ad302ca06cc48742b1811255dc58a86bf03ae0c7c0068ad305ea2bda152c1d70db2415c05983c085470d4400142938c5a4ff400a41ad8d961b3432186450b9206b419141ff86826202026c04d0111007600e809483870aa4b4081c305b607fc4ab427b8bfa2a0200fc2ff02ea007c527423f870240520cdc18f011102e616280b9047e05bc7d585491f5d058e0b1827b2376066a13dc163035f2b5c316891c82c7179c37088d90db20b1413d83350336476c1988381055e0cac0b181af011a0e3a13dc28b11b1054e46c825302a6152413d428b8dee1c3213fc19d003209fca23817d2a9909fe0ce93690dae067213dc2c5088a3eba139c4f9006d0816519801714d502ee05d82050b8109c629c8578834b14ec0d2425f961e0554566423f9e46152478f4223ae1224fa106c2091bdd02ee05d85c0840b005c520413786b204da101c36512b107ee3058cab06aa5dcc11f41f9b16a5d920f5c5370916153a0d0cd91022d05260a481a083cb006405741cd8ad227bc72041bdaa7e0ee20d0c019034100e6878803921f106d67b2958302e906c6b6a9178835f46e49a580fb066506aea6582d8833740ac3b2902e8333066466785351989066629d853719e905fe4dd94d082c305fc0b096f1090905fe26c816102fe05941498fb082ff13640b0814b0332037c1a8886e82c3006415984d92c625304982878901b23c0c7a68fb11d6e5e5c0bc87331f361d24704415b8326022204bc097094904fe1b582a10d362422057c085027e2802042c5d7142202bc50a8a09010a28140988fb5142d02be5048131142e1a3c0428a051ace21743f78a112ca61a044858a0c810b28240578a07095a00dc0988a170a72056c0b084a5010a28542988a03259648a442d891e810b04fc5008131142e282401b8539015e281c256815b0d324e2442486c52736) (ReplayFast.packedGroup 6 0x152401780211b8a054c08a849f02da265c1bc80ef07050086005860b06ae110435f808f2b5602b4a2f80e11ffd007e0b2819d0c160d5cc2484410d7e094c80f95e7067e05bc5f28f1f0c56084c08a95ab07cd005600c819d002a007c01084b1209e407c36c904a8043002400c801f00423f540b2819d179e00040228fa300922c1c29a92ae809300240198464808b002400c801f00423f540008056804300640b2819d1f5e06cc019806e803f005400c819d001600241aa81fb003e4134811828509923c8c53f816f292a3eba00fc00b120e07ec36883552cfe0674004860b0d7e3f5400f862b04261bec0d8808301e61bd40d482af0206042200fc30f1faa11ec1d280012021005600c819d0016182c2878015043e0d54483967f0042053c00f8335055e0c3c14586fb01e611ec24f832a8043002c00c8015120e07ec368850f00420114048835b001201240ce860b061e495c175828b0cb240547b1840707525b04277939e812306741aa80090092408c817830f047d01161aa967f120e067430581a9036200be315849f02c500860ce8009003e3ebc095830f1ea63e8c27583a8802b00640ce800902ca024402284b11f49002e004800b002a54fc1ab8019033a00840174091803206cc019851315690116be78fb2805f54fc1aa800b06ae00640b2819d0012419c09680491f5d008600c8021034e2ada010c0191aae14d4583803315690056a9f800b254e00641aa8165033a00540d9830a802b4a9c340800b001200cc0f2819d2a7e0d540b2853123220edc12081c51b520b9475884d68017002c01992a7015d002e95386830a620c84514835d002a1a0c0058a970a6200240ba800114be293c1908a29004212942b2802f006e122c35f86e1033a37c4173837723960edc88c9373077a2a2a017c5310d061afc21692a10192099a010c0af136e593a00ac00b152e1afc31586f3001a178451484a5254e02bc298953f189212bc5418175090617dc377400b8012297c01b8a6d0a6a1afc373800b149e0034252941310b61e5c35c97b308cd002e0048a6d1002297a004c009002a002c00c802080170024005801503ca00cc022829b00325d8425281e5145205d419e89b71b41002e00a800903ca00cc00c803700165d840868375094a293c53689b7061e14dc0a2400b808a196cb2940098112011433786630cb6182c004816524465994082832f10c6087c005808d049e00bc93180992bf25e3c1ea896c805f011432d80092ca60592004c19d002a011432d86630cde024400484a1284a182c35f80b1043e0abc156833512da0a2c37d808f073e00ba058c015001206740a084b100663e94037cab102aa2ada004c009016201bc1aa80c10166015a060c19d1f6502c61aa819d06fa137a048c6bf0b2500261aa8015008a19bc331865b0d7e164c36c819d0012001c02b8fac808b210c02280150041011600a8019002a0674016c30f0e1a11aa010c037015e00cc54b8a6d06ca05d43868411261a28f200fc21f0fa10056bd98843002a06741ab84410cc60a9c0b297b3003e1c0c0228089035e048200fc01505560aa415397b3003e05940ce83570882182c35f8379237625e42b2824b03760e7c16782cb083a0244250401fabf205b41bc40158d7e182c01680150be6087411081bf02d660fc1ab84410d161c3435293ad0fe2205c05882ab003e00843ef93b503020b44a3084330736132406094c100d224540b9807980f209941c3818c80f30bfc1804021803e182c01686bf002a17cc10e8221037e1a2cc1f870d0fe20aac0b586a5102e110403c80212b56074a010c02d002a501c0b5860b0d7e17cc10e8221037e60fc38686a50d161fc440b801f00f220b41ab82ab16e602c400d8441201a008406182d928be54fc41840c386ae110416484c92a7e0b144b08ffe80431104806860b06ae1a2c06182c909a2132401094f306564a7c0da82228187182c1ab84410d7e0b64a2f8531106101e6c1f83570d7e11241248dc50595007e305802d0d7e00542f98221043a06fca03868b307e1c343f882ab16e605ac352881700360d5c220822d04525e3ca62963d23da082c16c84c92a7e040424f8153065609cc10281b5003e14dc8ac4015802a00b4c1f83570e1a18ac2b286f700f23fa4b1995a3038e065c0c9813d1be20bb203cc62b298a064cad180db052500560b5802d307e0d5c345860b0d7e1544386862b0aca1a9431286f713d200547f4820b2f1e52e4a6281bd018612cc3b388a5059603fc34e8342805b05ac01686a52f65019e22083570cc61a242f285f10c161afc8e6806728d20824a6595d5048900b62f285f1307e0d5c345860b0d7e205c0168091082e401412881cb09661d9c45282cb1b8a37c4aaf95d509b900b6305868b0bca1afc40b8357005a17c4c1f80b1037e10641ce8415073e19c496382c705960b3c90c81c70196148403d8079200a05dc6e24079b07e0d5c220880701c608dcaf380790e1a1b74117801e805b00b401280b0839f0b740ba418586ee18b4b5d416786ae37c4a6282952f7e050c48a4141854a05d207fc12131223a2a075c141105d02ee08f835b30e6415407f80bb03fa477c01840bb861e0b4c342800327c25be202dc30f0bae56bc02d80190946129202dc30f033a124a019c27f00b600cc08683750566006405d8a45149a))) (q (ReplayFast.packedGroup 6 0x1760048b2c80b700245d4404f80122a12024c00906b100162768004808b0024299403386ca02ea017c009167500ae158817480532aec6c88b28800b01740028582804b600442888030f9617e429b848b23ba09643258928804700243874021945e005c526401f895256e41fa84d5017e002406984a8803b1a2c31781d9017e01c414b80e7230e106c8fd89212366077c27f80250052110a00ac00900e900464b58966801703f4aec867080130024305800b002a00dc00e819d1be23edc00f801114da29545198033024e144c1ab816709d229ac0c2848f094a0a348574011803e00740ce8015006e002c004860b004202bc1ab98490432017c0b38535030a12940158a1910fe21ec0088a268043005401b800b001200cc52f85ab1479007e00e819d002a00dc004802f00425ecc057803314be2a5c00f9337029e48cc13c83611bd9008600a802314d90076010801d013e005401b800b0012182cbd991ef015e0d54019804500bd00be00a800b004628f2010c01d013e005401b800b0012182c35f802f08820d5c10c805f008a008451d8a33193a14d4517862b1062048ca2f86dc804300bc00e8015006e002c0248a6b040a123c31580208093005401b8009005e086402f800b003a027c02285130d260124af38535095a4cdc3f387d7011213d408d818e808b29b451e81750a6a12b42fd848f0f7d00be00a803700160024057803314be29b451e8535266e1fb494c802f145256bc04484a506ee26dc1ae81e6805f0054019800b039e0434044401d802a00dc0058009005e007410c80af006605d452f8a6d04d628f200ec02f003a053c00a80370016002402f804514da28a429a804f0fda4a6402480af067a5c5a024c00b029e005401b80450012017c5368535009e1fa43e18a3d0816182c35f8175039e00042fd848f0c56109c40583a728f50116004801500be053c01b800b0c161afc01981270d1611041ab8049000201140d2862b1016205c07c947b0d46019c23b4045800205940a780450aee327402d8a2f0d1218ac24a40458a26287c02284a506ba0ddc892405b809e15dc3f3807f146d01260198015024e002c22083570d2600dc004846114d628ec3448535009e2a043f385ff0ace1f5c2d081f9036900be00a801d029e007c011c0332f6602ba00fc0150012297c5368a9706ca1b8a00ec015006e002c004801d04f2017c00f833b06ae02bc0198a6d147a28a4256933710761fb454b92992b5e129401181ce803f002c0048015003a09e402f8037003e28a450c8a1f0aee289a00fc60b0016005400e82790012017c00f826f23de002c13c80150012017c305801f005e00ac2528565030a38140339573233900ae0058015006e00ac0e78273040a144c3e284ad0e122932015c21506be095434180150016182c35f862b04260a84041804914da00ac3bc4049a3161a0c00a80370012144c17f804908c21a248d78a81126e2a22024c25500020a34877963d216d01165358a330bf6123cc5b9838805f1a0c004801504f2017c01b860b0d7e1cb40d285350c56084c5368a6b0106008c252880f14d200ae351857c80470ddc05f815a803f00dc057803314da28f45148535266e0cf43f686492532016c54b401d81120056004886d001200542208357307e007c01594d9050a132400e8dc50aa200bc011814d076100be2a883570c161afc031401d802a002c0158009050a536400e86bf2bce525405680230d16063c28b80ea8057007c00e800b005e011401595e7032641b40ca402b802a01240158073008a007c00a983f06ae182c35f8dc50aa20e3c1fd947b00c7202c14382932f6500ae022802f003e0054c1f835700c637142a8838f2f66002c1ab860b0e4a2ddc105802b050d018e00a8049822a0114017801f003a0024ab98af2808b00bc00f801d001600541ab80090c161afc6f887df009201140a1811523be068c7f480d910162d42024d5e72fd6111c17640458016007400a83571be200bc00f868b0c165ecc2748725041600ac02280cb09ba473425a97bf050d01166f8800b06ae1a2c00486bf077257541cd80270aa21594a77968d057a198c1c9402b805606f4a3d402f802a0d5c220802f0cde130cb46801508820d5c005802f098612d425b8661003e60fc345860b0d7e01146e28287102e09dc4cb838e808b002c00a8441005e12dc004835712ca5fd400f801d2bce3d42017c01f003a002c00a83570d161afc0178663055601140248dd300c627a495d80b880c760fc1ab860b1b8a154414391c9071d0126331983f06ae1104004860b0d7e2294ab9824b06f61bdc24a818f2bce054c4cb8448808b00bc331801506ae1afc02295b10286477c22440458016005422083570fbe4ed4a79801d02fa37c4c1f86bf1ba60b641f983b92baa009caff81732f6613a437b94ef045201e2017c015307e1a2c35f86710dea5eca00fc16b0029007600a816b033a00541ab84410016002430586bf02ca007414284c9094220c405680231c3e5ecc1ab80092932110426481ab033a60fc0a681dd0dee018a00ec165033a00541ab8009003a05047d5801f1f4900760ce801506ae00240d9801d16164134811801f8a260cfc563401d83660674005800900ae007c00e85132099007629780c7003a055457e401f802a05940ce800b0c160d5cc24983f003e) (q (ReplayFast.packedGroup 6 0xbd40614109807e0222026c1330212046c04b8af53192215438f804d01c609a45504137896601340998065026e1df4559413782662bd402681090b96038c550413395ea046c0849801109245bc57d87d324a9046e084867515ed04062ea8088809b2b141ae810915ea013457640c986ca0322036c0970a720694036885b1ad5010604b81a5008102e6081806f041e02e2073cb050a6a2c4a06dc7ed10aa0b32069c0232635032604b9478815f00640274097812e0d2c1a68341015e02141d9804506765b7cb6d80c90246130426740c984c606ea057c097069a0cec05780c90246034c06d819d133e415a06dd6db2dbe5b140af815d0312070c1c683990b220c0c35482810c61034eb6f877d0112057c0e1808281930a9c1318088815f0d2c1a680ae812f0d34027407382aa626402fd1e90359013e00e8133009e039c01b801d01a614dc08080af060e03840c98049061e433a027c037003a04cc06980970d820404070813700be1a9403980e70a6e013c28784b30ece0a6c15482ab0282237c28383bb023625a43c887cb01125d840c3818b094a188c2c294ff01b60324b058c4a809f00dc080869505fe1f8c0649193009e54cc0634137803a040401b8137009e19dc2aa851301c225cc0734137803a04cc8c9812e8267025c00a8088812f00740c7407386be025a00fc5f904f5007601b81b1003a06f40708123068217e40998dcb00e6214c3d5871d003e07ac529401f894a086c044800d0c5e02fc7328dad014223146c7401d837a038409181370bf20d040228e65026601cc52087ab002e226471c84a50112017c00e801e837b02240de80e10682372c424885324c21c740df87ab094906fe0d186c10c5a5d843a6805f080e208c5228c8f14d906f60708341008a372c429871d0376068c01081eb040906ee0ce8134836b0d0497a828f2ce61e749198eda836303840d7c1ff02e906a60ce902081c300dc51380e1035206bc51640e19452286c0d48a2d01c2289c0ad855d04c106a6514868f01c219d40d48a26835f068c04441a98352287a0d5c687076e131c17284d681ff297c0eb8b07035603fc3698b0681ff33dc07f85d5189d06ae07f8d1b0356313c09fc347027d06ae00c80ff0356216c38d939b1b2234220d5c2a71a3603fc9258b892d4a053c67b869b06ca1fe20d2d2290e360b320c2c19d008a410a066c0230e0101963528515030a1adc03286a30d4a033428981ab035e0dd408681a52db60c3c4db80af124a43bc5348a451bca43820d7c0890357019406681ab030a3894a8a40cd83560614032868d035e1b4c1a697a9019a175c14e8c83162906be0d781ab030a01940228a6d0de6293c4c58174835f06ac0c281af14da1a8c54580650d4a14d49958a3d0de618341789301149d06be0c286d3069a0674066830f136e404a0d5c1850cea19f42eb96db06a21bd41ba86510111061603286a3030a031c08080db0a26022408680e70f92034a0c2c0230da602cc017406580ca1a9428a40e386e6008c99940658d4a019407198a70241038e3528065030a006407141858d4a0484032c6a30d4a194c0c28be303560d2c0d78089160e2c0c03297a9259a183442796c3160106be352818503560d2c10f866306ea043400c8a550672290c52f9443029e103429b93b68357079455a41858d461a9433183512ed2078c0d596db04c61bd40c28a5b033a1b3a0d5c34d0199052e0118002819b5b6c1a886f50005018e0a58c3500c630bc0669885185503360668c30835314e445541998cea6004bfb9210819b0334031814b186a16542d08ce7185d03360a58c3500c619d434d8bbb185e17e43098199019a4dfa0ccc14b06ca30d20b0c2ab14f1052e5618149984e018c6188675185e00542fc8c23029231dc297414980c619d4bb08095004a30a2066c34f143101ce538802316320064039834d019904d6011905481bf2674b6d40cd80060d4462e40ad8332348c6448d00804f1bc482a8fb10476037caf380310482091c0568051004e05847328fd91e9a3c0c834883101e203340f781490352052c43284cb07fa0bb42b09591038243dc3b7813526b106a67a691611a1e0fb41f1915723b2451a0a4c2b30572052487b411f846a0f5a019cf9b006644b40c090548067047c00c868b096600cc26d411f806e047c8b0905522ce1524b1c9156834f01d461f8c4d18b219ec2fe898283430a8403a40eb869a0cfc07540098012068209bc009026d003e004800e825f00240974065801201920d1c0091025064e0048dc0831f00242b9418d8012272a0c2c0090f09045e004811682ef0024227417380123f020b7c009039105b6004856282d700242ee416780121c520b1c0091d25056e00496a082a70024b7c414d801226020a2c0092a19050600497ca82570024b73412780125aba091c0090e1504860048b08822b0024664410980122be2081c009155d04060048a9481ff002468c40f380122cfa077c0091aa103ae0048c5081cf002453740e380122982070c0091455036e0048a8c81a7002452840c9801228fa063c0091521030e0048b16818300245a140bb80122b5205cc009166902c60048bb4813300245dc409180123452047c00919d101fe0048bb080f300246bd4075801231ea039c0091a7901c60048d3680df002455f406780122ba2031c0091865) (ReplayFast.packedGroup 6 0x1c943168b311556075434f81b506c62b44970877d1575007eafc989b1679000e0018b0503e6007c0448ad1005e01548cd834700e1007e0178055000607cc582801f167a4d8c33e867b0051007e0018b0503e600bc02a81031c722b940058b290bfa366408d4003805e01ac03b800306ea019402a8015015a025c369801f0d9a21249308025029e089c3be8055005e04c452e8f091499007e0018375002a00bcb6d801f0016199203bc05500060054056802f00d6013c1a681a50fe6153c03a81a700d23cda03ac0f702aa190c02f852880e3017c39c4069801631b2001c06b00aa0c7401780711526345c00c8123012e38e400180690bfa19ec335835118f901c60358055063a00bc1b2804080d332dc0058d6480ab01a462c805519ea05d42e2802e80d300bc0ba8023019234e4032978d1625015658980751a7201c4017809700aa2e4c925885b0e3601a497d867d0cd9015603883712db6015203ac07109661a943be805480e33164038802f068e29aa038c071109226a45358c59005e0d1c24883272ec22c4a034c02f25f61b24695860100d101c601792fb286634ac034c00b193d015e5eb800b181d007e017801f010a297401b8a4d0cfa29ac4c1802e804b14aca70840d1989002e3029191265e0edc0059193004a015c0e280ad00e212dc04180a30152113424184031d3e129c06e80692282057c5828af5162630540f94069809e01a42794071a65e0edc012868709ba101402b800b015a464473b8fb700e21a8c091905680e3015c0128075265e0edc34384dd001618f495084051bba0a147db91911cee02b40e280770d6601c412080a90bc6189431485870ce2048c0628399020a0b8c0cd40778bda028c21a8107022213cc027407180ae4cbc005863d2542464c1db91910d66232c391824100e101d68c881c505ca266202bc00b082600948c99191265e081c3028687038a01ec03b85bf0c4e1f640b3804f00d201fc00c805700ea20b41098243047a3edc09240758cce19a403a407ba32207149978207076e181431e811d047a02a4bc14069881e013a012c069265e464410380250b7e189c20991930fb2059c027801900fe059403d407f8cba1a8c12182f680f7464c034932f2322081c01285bf0c4e002c209868703c21f6403d8167009e051c00c81ab00ae130c03a80d51f8e039c4364075a35e19c40918de2804b01a48c983b7265e4644302868700ee100c6529783048208c408c91bd01f6009419b88d300e3059c03840698216464c005932f0b420edc8c88687012201dc202840307f216d40d580ad00fe24ac8de80fb011e009403480ad02ea06e403a806502461c1c19b935106de030203ac075005e013c16180ba804b19741208435105a08c419b8167009e0bdc00c86f924ba0092048d32f2322081c2df81c50016464c1db8687015a024404780a300fe161c08c838d2542059c07288cb048238a2048d32f2322081c2df857b076e107c351858b2ae6048c03f9149226e044c1e185230e0d023e07c80fd0222013c00c80571bbd01fe8c881c5076e108c39580e480f3025c017407597e62ff460985e917cd01c636082f68017464c00584b323224cbc10383b70d0e01c426e892b00ea1a9c2df83f90a0901d61db84b30d0e01c426e892b0d864cbc9a381110ce20c5c03b82ad0f6e161c1c640718d8612cc8c8932f040e0edc30286870a3e148473b807b0d4e044433882ad02a20d9c1c695650156189c0f6952507420cb404e400ba326059c005804905ed002e99791910d0e0edc8c9800b02b639da005c4b309ba01c436086a5001501c638685c100e2059402b80351fb501c6017801903ca03843758a92805f03bc0848071018e01fc03c812303a201d4017801931360d94430809b0e3a153c24180df118d01fe03f80c70da600ba03fc0c701de01c40488075005e0054bb0808f00fe1e7c3dd410980e20424047853701dd0426084814500f1042600a802e81230424017809100f21b4c0634091821200bc04886e700e2150c09180c70032037c82b4109821201e4048807506d606840388325018d04260178015011e01d4048804f079a01c2081c6e7012e0022012c1f30d82009408481030e064fac32986a503ee142409d954501ce0adc55d4103804a040a084c191019a040e37380090bce18b419a8aab15a20d7c04b901a804b1b9c00480cd0c5a18ac01281030cea00aa012c04d0e4a00ac373800903e617e4428880330ba19d42d38aa9004a2c42081c6e730020022061c06506ea0502060ce4721f100d601a8b3c8177098461f8c590bd2313204dc5390135002600480c08173025ca214067812e000a007c23505bd0026084812b001e200c01781030c2e03cc004940300b900260118009271e058a004c02f0212040c00788032d8e1724079812b0112019c6c88009024e02e43d3806e80cf0424017810301e602ec0b78bb6801f07cc033879b001e0222033c02f0186123c033848b02371bcc02640c38f360224061800f81760424007810281870224a1a87a90212040c01780c30a6a14dc090804d2bf20d6c0ce826902560e4419d811705f259fc15398bf128a1bccb6f804520fe11ca007c00f103504260718109009a00bc08d849f00ce121c0c2410981a6046c03381210176030c25681088237022407180bb03e600bc360800d009a)))) (q (q (ReplayFast.packedGroup 6 0x2364819804f06d100060008055801a024c011801d026a534c05f8055099215441798e0b000e0b8202ac10f0046010446c80d70a0a382a010c4eb039900360118041003a04d42a8876d008a107c02a805729a6016c26484bd00b24e9c10d800d2c6e02344628c451326154c31482771d7e16dc35480311cfe14b427195b70041003609a80450faa001c7058e010019016609a84c9032a01646b8808d000e1f5202dc02300ae095409a8041008a015420f801d11b251ecb1b81690f2a3a6403e80a50e5e4ae44a48ed880af010401180b300ad0006011801d0d1604d426480570d82096c00086a513d21f5202bc36906f640ca02ac4c5086e2362027c08b034623fa01dc47900750136003960c8093000c0188385129d010609681d702da19d40208c6918aa00244368003242206647da8ef704c2076461d404182ae075a01ec25711b100ee61b8115027e332a01bcf2b02e2243201ac017009d006e00d87071f1e13ac8a1400f801e5a32016c023016500a67e980290061005e00b80090032030c01a8859005a010201ac037007a00240618017003200b418789b70d8609540118eed01423a9c01a8e8f3076003414b9494806b005c4db802d006e000c011830f0012006412a8eed01423a9c10f945706725a4c11d82470cb600ec141827d040258a401a4041861e26dc38690dc806f00f400480c3002e006401b8859017e3a3a01bc017006e00b60048017008224ac18789b7007a0c6400c8049005a05f40a1811901da008c7e18eed1efa021c0ac875f0ec21d543a084b921d658c487884eb062500b606180170059012600b80c3061e26dc0c1804c8083005c18789b7001201040c18023203101060048041007a015400b830f136e030c18c81231f863ce477680f1010e05643b087410e6a12e4415804880ab005c18789b70012030c0be804d82464062024d0eb1d4e00ac87b4041802e0064004403fa00a450201ec023002e0c3c4db90f8802f008c1a8801701be00f4a7487e50286251200bc3510006005c82a8351054e087c8ed820d0386255c11b823900120dc414c963d01d225140308044807b0d440018017843e476c018801706e2002200bc00b06fe0a3400b4037804626dc12e40359eca43ea017c0d11d3100ae21f804480533ca4001401d815e002200dc3bb09324c9438340098006002400d801d001600a4560867d012e1c444278787290206e43f78b412cce54c459785a10f69007601180090056006e00e801b15a6007400d8009000617e433a93ef109e1fbca98890b0b425ca2014c009012e20f200dc01b001100760048029003a0d74a0587a5020200249ff8ab6803b00a40178607274e072c8c98089074e0a841ae8009012e1b2c9bc801d02aa2b72017c02900120a841ae8319012e022401785fd26f607fc0d9402f8632002412f93788053002433d86430632025c0148b0f0112097c35740298052002433a86432326022458a803f15cd00a60148008803b025c42489a9251e172442a871f109226a442887c306ba4a3c10885d30856027c940824c8013000c00e805d00120b54079401d803a3644303806f01120d2401786872d8603ca017c00906ca217490980028057012403340298cea19f42eb402587da0fc48ae402192ee44fa00bc03d06a2005c01e80210006364402d82d501610086252800b0132006400dc351002f008c033400b805200bc005810d06ea009419d80210c5a5cac00b400b8052011400d835b06e600ac00586e700060024a5a8351153500be00d832906ea00a4022802b820606a2014c0e30de6008600584a5004204b400580290da62a8a014c003012e00a4061804c805317e424585371095008600584a50dce1b4c004401b80ca050200bc003021a00649d6801b040a04bc0108173002e373c297402580ca0094aa991da804b052c08b80e30016129200fc42f0089002e011800b00061b9c004802b020619d438298c8803b05ac0044015896e0582005c0652f19000e001801f00165d840178015029a06bc04a40158006007c005814d003e002c012833b002a00bc00e8c63187e00a430085fd00d20522014c02f00aa000c29b8363001612cc352948b0d9a190c2318174803b00bc02a85d5003900960118067005d002e001801f02ea002c00c8a93003200bc25980250172213c42487ef22de00dc017867500aa380c2e18c5b0a1e00d2012c055180a14e4012884922de380c9418f49060a067a012c02f27364f3c02b400b801601ac2e0400b8006007c031806b0a42147c091817509c613dc014819f0d4e009400580451cca01040138f4d039a41540bc8f9a8083181c094402580aa00bc15d8025068e010402f8cea805300a4229406380c601ae017809702460a8a031c0030b8212cc0ba84f700aa00bc229834d00da54f402f4025805e505c012405f80aa00bc13a8cdb00e630fa014c02f005204fc631402980aa00bc29c928310b61c84902871b273600a2020c40d0a6e0d1c0aa805f2c9500d602a802f0a7248b4363884922de4a0c0cf953d149900a6636800b00c5009602a81e9005d007e00f8003006a07cc06983a4803f00bc02a8079003e2b4403a8088803f000c017805503e601e400f835b00822cf435280db0e3e12cc3be8373157602f4555401f805e01540d2885b01b61e4c259801f026e09d459e86a5019a) (q (ReplayFast.packedGroup 4 0x1aac4e1401d80121c3423c8993304e108402285f4800b1c348ad8f9d1e0a458c61e88e5000a10848a440138e1a00c40009777002e01040098369003a0e1401c401da9824c1406c8052802700043ef80170e1a01040048019129e448c3b5941d0096123c24594d92326004c3e6400d802e000400e8df100190076004800102f605f40bc80190e1a5364bbb955f000e1f7ca60805303860da40ed8966801b0024000817b02f21c3400e800d0a5a006e282801b007500760208009000205ec0be817900321c3417b818d2eee054c1b680eb28c25a3416d81430966603c8d291df002100360048001001a01046228179003215441ea83d328c2556a006c0012eee0104004800102f605f40bc80190e1a0034a6291df24d6047c0a182fb05bd003601c80490842033a004c19d0003005c01180010082007409a800911b200f462292ef05c6415c11d8247000e096c02291930466357472391c30b6d0026000801d026a007c022841f086e10f421f80b725de0b5c02682d31d36380474c904f20323ecc09c808120ae40e47f383e903e2002400680d701ba410427384cd120a115401784a72f1e00c2006c0511db21e5439387332f2d002612a800900a23b643ca8bc48013035c13690410062011c01790df2cc100060048023008200340c480550002) (ReplayFast.packedGroup 3 0x5400995d309d258c47d8843726110056002870d0002574c2dd4013802e01043b48157000d00360aa85130ee633ea003c0ff0a7a38c2002c00d002e0104622800900321c340009777000a53148ef8143027a003c15580070552028c306826d016a065a003c045004d00160008df1001a005c38680090032004c0c1818106f6086c00294d92982001c00a82f70492070ca81803f006e06dc8e74005801200040098183001a005c1bd870d04360074028818100625ddc0208039000a375c0a98177052217e436688511006007c2d0804b30ba46d42c7801a803f00c40fa8029014e3a5c01286ff027213ac07a915d2efe))) (q (ReplayFast.packedGroup 2 0x32c0078d87002100363868005000259740048007001a05ec0bc91671f36458472384eb08aa574c6ed400dacba05f40bc963702fe459c7cd916100423d32003c00500121c3400080170082004c01591671fb20054b2e8769000e00348b0401589c6574cb188f4d039a00ca009c00500120064345870d0002) (q (ReplayFast.packedGroup 1 0x13a4bbb8df12c623a7ca3085050086104cb4682df08da090a006c0090002001c0bd817d02f2001400c870d2cba00340228437002e1db4ae997770fbe) (ReplayFast.packedGroup 0 0x1a80030002002c0168040800300340048001000e05e400280192ba6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36809 : (runProg 6 (evenMask 217) (s36809,get4 s36809 0) p36809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h106 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36809 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R (R Z7430 u16 16) u46 46),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z4785 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z5395 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R (R Z6348 u16 16) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3996 u78 78),(R Z7587 u64 64),(R u1 Z180 1)⟩,⟨Z1178,(R (R Z4890 u78 78) u120 120),Z1178,Z1178⟩,⟨(R Z2029 u111 111),(R Z5585 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2977 121),(R Z6764 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4266,(R Z7738 u111 111),(R u65 Z427 65)⟩,⟨(R u27 Z1404 27),(R Z5023 u15 15),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2235,(R (R Z5798 u112 112) u120 120),Z2235,Z2235⟩,⟨(R Z3261 u111 111),(R Z7030 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z737,(R (R Z4638 u109 109) u124 124),Z737,Z737⟩,⟨(R u32 Z1607 32),(R Z5277 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2634,(R Z5970 u16 16),Z2634,Z2634⟩,⟨Z3550,Z7255,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R (R Z7449 u16 16) u46 46),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4819 u78 78) u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1925,Z5417,Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R Z6521 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4045 u78 78),(R Z7649 u111 111),(R Z249 u22 22)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4926 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2078 u112 112),(R (R Z5684 u109 109) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6828 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z532,(R Z4396 u112 112),Z7785,Z532⟩,⟨Z1471,(R (R (R Z5039 u15 15) u112 112) u124 124),Z1471,Z1471⟩,⟨(R u106 Z2272 106),(R (R Z5818 u109 109) u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3341,(R (R Z7078 u16 16) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4690,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1700 65),(R Z5297 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6074,Z2666,Z2666⟩,⟨Z3613,(R Z7295 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3863,(R (R Z7473 u16 16) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1119 86),(R Z4848 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1966,(R Z5539 u124 124),Z1966,Z1966⟩,⟨(R u57 Z2916 57),(R Z6652 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z328,(R (R Z4094 u15 15) u112 112),(R Z7685 u111 111),Z328⟩,⟨Z1312,(R Z4951 u15 15),Z1312,Z1312⟩,⟨(R u106 Z2166 106),Z5719,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4502 u124 124),(R Z7824 u111 111),(R u68 Z581 68)⟩,⟨(R u32 Z1504 32),(R (R Z5055 u15 15) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2412,(R (R Z5839 u112 112) u120 120),Z2412,Z2412⟩,⟨Z3386,(R Z7159 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R Z890 u22 22),(R Z4722 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1788,(R Z5332 u109 109),Z1788,Z1788⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6174 u16 16),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3672,(R Z7349 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,Z7520,(R u68 Z161 68)⟩,⟨Z1143,(R Z4874 u78 78),Z1143,Z1143⟩,⟨Z1999,(R Z5567 u112 112),Z1999,Z1999⟩,⟨(R u121 Z2937 121),(R (R Z6697 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4190,(R Z7715 u111 111),(R u68 Z372 68)⟩,⟨Z1339,(R Z4996 u15 15),Z1339,Z1339⟩,⟨(R u106 Z2188 106),(R Z5737 u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3207,(R Z6967 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R Z646 u78 78),(R Z4589 u109 109),(R (R Z7845 u46 46) u64 64),(R Z646 u78 78)⟩,⟨(R u32 Z1557 32),Z5229,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,Z5856,Z2560,Z2560⟩,⟨Z3446,(R (R Z7198 u16 16) u46 46),Z3446,Z3446⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4748 u15 15) u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5365 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6290 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,(R Z7405 u16 16),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R Z7434 u16 16),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z5401 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),Z6428,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4024 u78 78) u112 112),Z7599,(R u1 Z192 1)⟩,⟨Z1182,(R (R Z4894 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2036,Z5657,Z2036,Z2036⟩,⟨(R u121 Z2981 121),(R Z6783 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z436,(R Z4298 u120 120),(R Z7753 u64 64),Z436⟩,⟨Z1409,(R Z5027 u15 15),Z1409,Z1409⟩,⟨Z2239,(R Z5804 u124 124),Z2239,Z2239⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7038 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z745,(R Z4648 u109 109),Z745,Z745⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5282 u124 124),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2646,(R Z6014 u46 46),Z2646,Z2646⟩,⟨Z3570,(R Z7264 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7455 u16 16),(R u65 Z31 65)⟩,⟨(R u86 Z1103 86),(R (R Z4823 u78 78) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1948 u46 46),(R Z5525 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6560 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4056 u15 15),(R Z7659 u64 64),(R u86 Z264 86)⟩,⟨(R u121 Z1270 121),(R Z4932 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5689 u112 112) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6842,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4410 u124 124),(R Z7790 u64 64),(R Z544 u91 91)⟩,⟨Z1476,(R (R Z5043 u15 15) u120 120),Z1476,Z1476⟩,⟨(R Z2318 u46 46),(R (R Z5822 u109 109) u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3355,Z7087,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R Z4695 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),Z5301,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,Z6094,Z2672,Z2672⟩,⟨Z3617,(R Z7301 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R (R Z7478 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1123 86),(R Z4853 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1971,(R Z5552 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2922 57),(R Z6664 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R Z4099 u15 15),Z7691,Z334⟩,⟨Z1317,(R (R Z4971 u15 15) u109 109),Z1317,Z1317⟩,⟨(R u106 Z2175 106),Z5723,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3180 u64 64),(R Z6916 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4522 u109 109),(R (R Z7831 u64 64) u111 111),(R u68 Z589 68)⟩,⟨(R u32 Z1512 32),(R Z5200 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2459,(R (R Z5844 u112 112) u124 124),Z2459,Z2459⟩,⟨Z3415,(R (R Z7167 u46 46) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u86 Z903 86),Z4730,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1799,(R Z5337 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2725 53),(R Z6218 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,(R Z7361 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3974 u15 15) u78 78),(R (R Z7563 u46 46) u64 64),(R u68 Z165 68)⟩,⟨Z1154,(R (R Z4878 u78 78) u109 109),Z1154,Z1154⟩,⟨Z2004,(R Z5571 u112 112),Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R (R Z6705 u64 64) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4220,Z7721,(R u68 Z379 68)⟩,⟨(R u27 Z1347 27),(R Z5000 u15 15),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2195,(R Z5748 u120 120),Z2195,Z2195⟩,⟨(R Z3232 u64 64),(R Z6978 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4598,(R (R Z7851 u46 46) u64 64),(R (R Z650 u78 78) u109 109)⟩,⟨(R u27 Z1564 27),Z5233,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2585,(R Z5861 u124 124),Z2585,Z2585⟩,⟨Z3488,(R Z7214 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z976 4),(R Z4770 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5370 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z6302 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3738,(R Z7411 u16 16),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7439 u16 16),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4795 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u53 Z1891 53),(R Z5405 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2807 53),Z6466,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4032 u78 78),(R Z7615 u111 111),(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),(R (R Z4899 u78 78) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,(R Z5672 u109 109),Z2046,Z2046⟩,⟨(R u57 Z3001 57),(R Z6788 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4306,(R Z7762 u64 64),(R Z464 u42 42)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5031 u15 15) u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2247,Z5810,Z2247,Z2247⟩,⟨Z3317,(R Z7070 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4662 u112 112) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5287 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2656,Z6030,Z2656,Z2656⟩,⟨Z3577,(R Z7279 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,(R Z7459 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4840 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1954,(R Z5529 u124 124),Z1954,Z1954⟩,⟨(R Z2857 u120 120),(R Z6586 u46 46),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4068 u15 15),(R Z7675 u111 111),(R Z302 u15 15)⟩,⟨(R Z1282 u91 91),(R Z4938 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2102 57),(R Z5699 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3075 u64 64),(R Z6873 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4416,(R Z7796 u64 64),(R u4 Z554 4)⟩,⟨Z1495,(R (R Z5047 u15 15) u120 120),Z1495,Z1495⟩,⟨(R u106 Z2391 106),(R (R Z5828 u109 109) u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3373,(R Z7117 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5308 u120 120),Z1744,Z1744⟩,⟨Z2683,Z6114,Z2683,Z2683⟩,⟨Z3635,(R Z7305 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,(R (R (R Z7483 u16 16) u46 46) u111 111),(R u4 Z145 4)⟩,⟨(R u86 Z1127 86),(R Z4857 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨(R u57 Z2929 57),(R Z6674 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4108 u15 15) u120 120),Z7695,(R u4 Z346 4)⟩,⟨Z1325,(R (R Z4975 u15 15) u120 120),Z1325,Z1325⟩,⟨(R u106 Z2180 106),(R (R Z5729 u109 109) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3196,(R Z6934 u16 16),Z3196,Z3196⟩⟩,⟨⟨Z606,Z4532,(R Z7836 u64 64),Z606⟩,⟨(R u86 Z1531 86),(R Z5205 u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5848 u112 112) u120 120),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3422,(R Z7172 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z4739 u15 15) u78 78),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1808,Z5354,Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6249,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,Z7386,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3984 u78 78),Z7568,(R u68 Z169 68)⟩,⟨Z1161,(R (R Z4882 u78 78) u109 109),Z1161,Z1161⟩,⟨Z2013,(R Z5577 u120 120),Z2013,Z2013⟩,⟨(R u121 Z2945 121),(R Z6712 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4234,(R Z7726 u64 64),(R u1 Z392 1)⟩,⟨(R u27 Z1364 27),(R Z5006 u15 15),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2207,(R Z5790 u109 109),Z2207,Z2207⟩,⟨Z3237,(R Z7005 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z660,(R Z4610 u124 124),Z660,Z660⟩,⟨Z1593,(R Z5251 u112 112),Z1593,Z1593⟩,⟨Z2607,(R Z5866 u124 124),Z2607,Z2607⟩,⟨Z3495,(R Z7226 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4776 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z5383 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z6318 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3758,(R Z7417 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R (R Z7443 u16 16) u64 64),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),(R Z4814 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),(R (R Z5412 u120 120) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6494,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4038 u78 78) u124 124),(R (R Z7627 u46 46) u111 111),(R u65 Z218 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4903 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2053,Z5678,Z2053,Z2053⟩,⟨(R u57 Z3011 57),(R (R Z6792 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4376,Z7776,(R Z487 u78 78)⟩,⟨Z1447,(R (R Z5035 u15 15) u109 109),Z1447,Z1447⟩,⟨(R Z2264 u42 42),(R Z5814 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3325,(R Z7074 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4678 u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u1 Z1668 1),(R Z5293 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,Z6050,Z2661,Z2661⟩,⟨Z3593,(R (R Z7287 u46 46) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,(R (R Z7467 u16 16) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),(R Z4844 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1962,(R Z5534 u109 109),Z1962,Z1962⟩,⟨(R Z2883 u64 64),Z6634,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z316,(R Z4086 u15 15),Z7680,Z316⟩,⟨Z1302,(R (R Z4945 u15 15) u112 112),Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R Z5706 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6882 u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4482 u109 109),(R Z7817 u64 64),(R u4 Z566 4)⟩,⟨Z1499,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1499,Z1499⟩,⟨Z2404,(R (R Z5834 u109 109) u120 120),Z2404,Z2404⟩,⟨Z3380,(R Z7127 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z864,(R (R Z4712 u120 120) u124 124),Z864,Z864⟩,⟨Z1761,Z5312,Z1761,Z1761⟩,⟨(R (R Z2714 u120 120) u124 124),Z6150,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3645,Z7337,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R (R Z7488 u16 16) u64 64),(R u4 Z156 4)⟩,⟨Z1132,(R Z4870 u78 78),Z1132,Z1132⟩,⟨Z1984,(R (R Z5562 u109 109) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2933 121),(R Z6686 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4114 u15 15),(R Z7701 u46 46),(R u68 Z365 68)⟩,⟨Z1335,(R Z4991 u15 15),Z1335,Z1335⟩,⟨(R u106 Z2184 106),(R Z5733 u112 112),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3200,(R (R Z6945 u16 16) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R Z620 u15 15),(R Z4543 u124 124),(R Z7840 u111 111),(R Z620 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5224,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5852 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7190 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z956,(R (R (R Z4744 u15 15) u78 78) u112 112),Z956,Z956⟩,⟨Z1816,(R Z5360 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2738 117),Z6274,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,(R (R Z7394 u46 46) u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3988 u78 78),Z7579,(R u68 Z173 68)⟩,⟨Z1165,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1165,Z1165⟩,⟨(R Z2025 u111 111),(R (R Z5581 u120 120) u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2950 57),Z6734,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4244 u124 124),(R (R Z7731 u64 64) u111 111),(R u65 Z418 65)⟩,⟨Z1394,(R Z5010 u15 15),Z1394,Z1394⟩,⟨Z2223,(R Z5794 u109 109),Z2223,Z2223⟩,⟨Z3255,(R Z7021 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z732,(R Z4626 u109 109),Z732,Z732⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5260 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2611,(R (R Z5870 u120 120) u124 124),Z2611,Z2611⟩,⟨Z3538,Z7242,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4780 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5389,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R (R Z6334 u16 16) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3762,(R Z7423 u16 16),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R (R Z7431 u16 16) u111 111),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z4787 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R Z5396 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z6354,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4008 u78 78),(R Z7594 u111 111),(R u1 Z181 1)⟩,⟨Z1179,(R (R Z4891 u78 78) u124 124),Z1179,Z1179⟩,⟨Z2030,Z5586,Z2030,Z2030⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6768,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4267,Z7739,(R u65 Z428 65)⟩,⟨(R u32 Z1405 32),(R Z5024 u15 15),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2236 u111 111),(R (R Z5799 u112 112) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7033 u46 46) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z739,(R (R Z4639 u109 109) u124 124),Z739,Z739⟩,⟨(R u32 Z1608 32),(R Z5278 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2635,Z6002,Z2635,Z2635⟩,⟨Z3563,(R Z7256 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7450 u16 16) u111 111),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z4820 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z5521,Z1931,Z1931⟩,⟨(R u53 Z2822 53),(R Z6523 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,(R Z4046 u78 78),(R Z7651 u64 64),Z250⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4929 u15 15) u109 109),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2079 u120 120),(R Z5686 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3036 121),Z6829,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4398,(R Z7786 u64 64),(R Z540 u91 91)⟩,⟨Z1472,(R (R Z5040 u15 15) u112 112),Z1472,Z1472⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R (R Z5819 u109 109) u112 112) u120 120),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3351,(R (R Z7079 u16 16) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4692,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),Z5298,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6078,Z2667,Z2667⟩,⟨Z3614,(R Z7296 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3864,(R (R Z7475 u16 16) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1120 86),(R Z4850 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1968,Z5540,Z1968,Z1968⟩,⟨(R u57 Z2917 57),(R Z6658 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z329,(R (R Z4096 u15 15) u112 112),(R (R Z7686 u64 64) u111 111),Z329⟩,⟨Z1313,(R Z4967 u15 15),Z1313,Z1313⟩,⟨(R u106 Z2169 106),Z5720,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6902 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4510,(R Z7826 u64 64),(R u68 Z583 68)⟩,⟨Z1506,(R Z5056 u15 15),Z1506,Z1506⟩,⟨Z2413,(R (R Z5840 u112 112) u124 124),Z2413,Z2413⟩,⟨Z3390,(R Z7160 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u86 Z895 86),(R Z4725 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1789,(R Z5333 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z6206,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7352 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R Z7521 u64 64),(R u68 Z162 68)⟩,⟨Z1146,(R Z4875 u78 78),Z1146,Z1146⟩,⟨Z2000,(R (R Z5568 u112 112) u120 120),Z2000,Z2000⟩,⟨(R u121 Z2938 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4198,(R Z7717 u64 64),(R u68 Z373 68)⟩,⟨Z1340,(R Z4997 u15 15),Z1340,Z1340⟩,⟨Z2189,(R Z5739 u120 120),Z2189,Z2189⟩,⟨Z3208,(R Z6970 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4590 u109 109),(R (R Z7847 u64 64) u111 111),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5230,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2576,(R (R Z5857 u120 120) u124 124),Z2576,Z2576⟩,⟨Z3451,(R (R Z7199 u16 16) u111 111),Z3451,Z3451⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4749 u15 15) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5366 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z6292 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3733,(R (R Z7407 u16 16) u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z7435 u16 16),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z4792 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z5402 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6434 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4025 u78 78),(R Z7601 u46 46),(R u65 Z202 65)⟩,⟨(R u32 Z1187 32),(R (R Z4895 u78 78) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2038,(R Z5660 u124 124),Z2038,Z2038⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6784 u16 16),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z440,(R Z4302 u124 124),(R Z7756 u111 111),Z440⟩,⟨(R u32 Z1412 32),(R Z5028 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2240 u111 111),Z5806,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7052 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z748,(R Z4650 u112 112),Z748,Z748⟩,⟨(R (R u32 Z1628 32) u64 64),Z5283,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2647,(R Z6018 u111 111),Z2647,Z2647⟩,⟨Z3572,(R Z7271 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7456 u16 16),(R u65 Z32 65)⟩,⟨(R u86 Z1104 86),(R Z4824 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1949 u46 46),Z5526,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6566 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4058 u15 15),(R Z7666 u64 64),(R u86 Z270 86)⟩,⟨(R u121 Z1271 121),(R (R Z4933 u15 15) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R (R Z5690 u112 112) u124 124),Z2083,Z2083⟩,⟨Z3072,(R Z6847 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z545 u91 91),(R Z4411 u124 124),(R (R Z7791 u46 46) u111 111),(R Z545 u91 91)⟩,⟨Z1478,(R (R Z5044 u15 15) u124 124),Z1478,Z1478⟩,⟨(R Z2319 u46 46),(R (R Z5824 u109 109) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3357,(R Z7091 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R Z4696 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),(R Z5303 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2673,(R Z6098 u64 64),Z2673,Z2673⟩,⟨Z3619,(R Z7302 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R (R Z7479 u16 16) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1124 86),(R Z4854 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1972,Z5554,Z1972,Z1972⟩,⟨(R u57 Z2926 57),Z6666,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4102 u15 15),Z7692,(R u4 Z335 4)⟩,⟨Z1319,(R (R Z4972 u15 15) u112 112),Z1319,Z1319⟩,⟨(R u106 Z2176 106),Z5724,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6917 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4524 u109 109),(R Z7832 u64 64),(R u68 Z590 68)⟩,⟨(R u32 Z1513 32),(R Z5201 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5845 u112 112),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3417,(R Z7168 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4734 u15 15) u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1802,Z5338,Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z6222 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,Z7381,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3975 u15 15) u78 78),(R (R Z7565 u64 64) u111 111),(R u68 Z166 68)⟩,⟨Z1157,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1157,Z1157⟩,⟨Z2007,Z5572,Z2007,Z2007⟩,⟨(R u121 Z2942 121),(R (R Z6706 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,(R Z4222 u109 109),(R Z7722 u64 64),Z384⟩,⟨(R u27 Z1349 27),(R Z5003 u15 15),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2196,(R Z5749 u120 120),Z2196,Z2196⟩,⟨(R Z3233 u64 64),(R Z6981 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4604,(R (R Z7852 u64 64) u111 111),(R Z651 u109 109)⟩,⟨(R u27 Z1566 27),Z5234,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2598,(R (R Z5863 u120 120) u124 124),Z2598,Z2598⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z978 4),(R Z4772 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z5371,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z6306 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3739,(R Z7412 u16 16),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R (R Z7440 u16 16) u46 46),(R u65 Z20 65)⟩,⟨(R u53 Z1036 53),(R (R Z4796 u78 78) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1900 117),(R Z5408 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),(R Z6478 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4034 u78 78) u120 120),(R Z7619 u46 46),(R u65 Z212 65)⟩,⟨(R Z1205 u22 22),(R (R Z4900 u78 78) u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2047,(R Z5673 u112 112),Z2047,Z2047⟩,⟨(R u57 Z3002 57),(R (R Z6789 u16 16) u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4307,(R (R Z7765 u46 46) u64 64),(R u106 Z470 106)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5032 u15 15) u109 109) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2248,(R (R Z5811 u120 120) u124 124),Z2248,Z2248⟩,⟨Z3319,(R Z7071 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4664 u112 112) u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5288 u109 109) u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2658,Z6034,Z2658,Z2658⟩,⟨Z3579,(R Z7280 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R (R Z7460 u16 16) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),(R (R Z4841 u78 78) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1957,Z5530,Z1957,Z1957⟩,⟨Z2878,(R Z6626 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z303 u15 15),(R Z4074 u15 15),Z7676,(R Z303 u15 15)⟩,⟨Z1288,(R Z4941 u15 15),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5702 u120 120) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3077 u64 64),(R (R Z6878 u46 46) u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4418,(R Z7807 u64 64),(R u4 Z555 4)⟩,⟨Z1496,(R (R Z5048 u15 15) u124 124),Z1496,Z1496⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5831 u109 109),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3375,Z7118,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4709 u120 120) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),(R Z5309 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2690,Z6130,Z2690,Z2690⟩,⟨Z3641,(R (R Z7306 u16 16) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,(R (R Z7484 u16 16) u46 46),(R u4 Z146 4)⟩,⟨(R u86 Z1128 86),(R Z4858 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1976,Z5558,Z1976,Z1976⟩,⟨(R u121 Z2930 121),(R Z6677 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4110 u15 15) u124 124),(R Z7696 u64 64),(R u4 Z347 4)⟩,⟨Z1326,(R (R Z4976 u15 15) u124 124),Z1326,Z1326⟩,⟨(R u106 Z2181 106),(R Z5730 u109 109),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3197,(R Z6939 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z608,(R Z4538 u120 120),(R (R Z7837 u46 46) u111 111),Z608⟩,⟨Z1533,Z5206,Z1533,Z1533⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5849 u112 112) u120 120),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3424,(R Z7173 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u27 Z928 27),(R (R Z4740 u15 15) u78 78),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1813,(R Z5355 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2735 53),Z6266,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,(R Z7387 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3985 u78 78),(R Z7574 u46 46),(R u68 Z170 68)⟩,⟨Z1162,(R (R Z4883 u78 78) u112 112),Z1162,Z1162⟩,⟨Z2016,(R Z5578 u124 124),Z2016,Z2016⟩,⟨Z2946,(R Z6716 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z396 1),(R Z4238 u120 120),(R (R Z7727 u46 46) u111 111),(R u1 Z396 1)⟩,⟨(R u27 Z1365 27),(R Z5007 u15 15),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2210,(R Z5791 u109 109),Z2210,Z2210⟩,⟨Z3242,(R Z7006 u111 111),Z3242,Z3242⟩⟩,⟨⟨Z669,Z4614,Z669,Z669⟩,⟨Z1594,(R Z5255 u124 124),Z1594,Z1594⟩,⟨Z2608,(R Z5867 u124 124),Z2608,Z2608⟩,⟨Z3505,(R Z7234 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4777 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z5386 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z6322 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3759,(R (R Z7419 u16 16) u46 46),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7444 u16 16),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4815 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1913 117),(R Z5413 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z6512,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4039 u78 78) u124 124),(R (R Z7631 u64 64) u111 111),(R u65 Z219 65)⟩,⟨Z1235,(R Z4921 u15 15),Z1235,Z1235⟩,⟨Z2057,Z5679,Z2057,Z2057⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6798,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z493,Z4380,(R Z7779 u111 111),Z493⟩,⟨Z1455,(R (R Z5036 u15 15) u112 112),Z1455,Z1455⟩,⟨(R Z2265 u42 42),(R Z5815 u124 124),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3331,(R Z7075 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4682 u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z5294 u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6054,Z2662,Z2662⟩,⟨Z3594,(R (R Z7289 u46 46) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3860,(R Z7468 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R (R Z4845 u78 78) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1963,(R Z5535 u112 112),Z1963,Z1963⟩,⟨(R Z2884 u64 64),(R Z6638 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z317,(R Z4088 u15 15),(R Z7681 u64 64),Z317⟩,⟨Z1305,(R (R Z4948 u15 15) u120 120),Z1305,Z1305⟩,⟨(R u121 Z2125 121),Z5707,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4486 u112 112),(R Z7820 u111 111),(R u68 Z574 68)⟩,⟨Z1500,(R (R Z5052 u15 15) u120 120),Z1500,Z1500⟩,⟨Z2406,(R (R Z5836 u109 109) u124 124),Z2406,Z2406⟩,⟨Z3382,Z7131,Z3382,Z3382⟩⟩,⟨⟨Z873,(R Z4714 u120 120),Z873,Z873⟩,⟨Z1765,Z5328,Z1765,Z1765⟩,⟨(R Z2715 u120 120),(R Z6154 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3647,(R Z7339 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,Z7501,(R u4 Z157 4)⟩,⟨Z1134,(R Z4871 u78 78),Z1134,Z1134⟩,⟨Z1986,(R Z5564 u109 109),Z1986,Z1986⟩,⟨(R u121 Z2934 121),(R Z6688 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4116 u15 15),(R Z7702 u111 111),(R u68 Z366 68)⟩,⟨Z1336,(R Z4993 u15 15),Z1336,Z1336⟩,⟨(R u106 Z2185 106),(R (R Z5734 u112 112) u120 120),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3204,(R Z6958 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z621 u15 15),Z4546,(R (R Z7841 u64 64) u111 111),(R Z621 u15 15)⟩,⟨Z1553,Z5226,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5853 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7191 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4745 u15 15) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,Z5361,Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R Z6278 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,(R (R Z7396 u64 64) u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3993 u78 78),Z7582,(R u68 Z174 68)⟩,⟨Z1173,(R (R Z4887 u78 78) u112 112),Z1173,Z1173⟩,⟨Z2026,(R Z5582 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z6737,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4246,(R Z7732 u64 64),(R u65 Z421 65)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5011 u15 15),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2224,(R Z5795 u109 109),Z2224,Z2224⟩,⟨(R Z3258 u111 111),Z7025,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z733,(R Z4632 u109 109),Z733,Z733⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5261 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,(R Z5871 u120 120),Z2613,Z2613⟩,⟨Z3539,(R Z7244 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4781 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R (R Z5390 u109 109) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R (R Z6338 u16 16) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3763,(R Z7424 u16 16),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R Z7432 u16 16),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z4788 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R (R Z5399 u112 112) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z6362,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4020 u78 78) u109 109),Z7595,(R u1 Z182 1)⟩,⟨Z1180,(R Z4892 u78 78),Z1180,Z1180⟩,⟨Z2032,Z5654,Z2032,Z2032⟩,⟨(R u121 Z2979 121),(R Z6781 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4290,(R Z7740 u64 64),(R u65 Z430 65)⟩,⟨(R u32 Z1406 32),(R (R Z5025 u15 15) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2237 u111 111),(R Z5800 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R Z7035 u64 64) u111 111),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z742,(R (R Z4640 u109 109) u124 124),Z742,Z742⟩,⟨(R u32 Z1611 32),Z5280,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,Z6006,Z2639,Z2639⟩,⟨Z3564,Z7259,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7451 u16 16),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4821 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5523,Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z6529 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4047 u78 78),Z7654,(R Z251 u22 22)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z4930 u15 15) u112 112),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5687 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z3037 121),(R Z6835 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R Z4406 u120 120),(R Z7788 u111 111),Z541⟩,⟨Z1473,(R (R Z5041 u15 15) u112 112),Z1473,Z1473⟩,⟨Z2308,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2308,Z2308⟩,⟨Z3352,(R Z7080 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4693 u120 120),Z811,Z811⟩,⟨Z1706,(R Z5299 u120 120),Z1706,Z1706⟩,⟨Z2668,(R Z6086 u46 46),Z2668,Z2668⟩,⟨Z3615,(R Z7297 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R (R Z7476 u16 16) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z4851 u78 78) u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1969,Z5541,Z1969,Z1969⟩,⟨(R u57 Z2918 57),(R Z6661 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z330,(R Z4097 u15 15),(R Z7687 u64 64),Z330⟩,⟨Z1315,(R Z4968 u15 15),Z1315,Z1315⟩,⟨(R u106 Z2173 106),(R Z5721 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3158,Z6904,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z586 68),Z4518,(R (R Z7827 u46 46) u111 111),(R u68 Z586 68)⟩,⟨Z1507,Z5196,Z1507,Z1507⟩,⟨Z2415,(R Z5842 u112 112),Z2415,Z2415⟩,⟨Z3412,(R Z7162 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u86 Z897 86),(R Z4726 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1790,Z5335,Z1790,Z1790⟩,⟨(R u53 Z2722 53),Z6212,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,Z7356,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3963 u124 124),(R Z7530 u64 64),(R u68 Z163 68)⟩,⟨Z1151,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1151,Z1151⟩,⟨Z2001,(R (R Z5569 u112 112) u124 124),Z2001,Z2001⟩,⟨(R u121 Z2939 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4209,(R Z7719 u46 46),(R u68 Z377 68)⟩,⟨(R u27 Z1343 27),(R (R Z4998 u15 15) u120 120),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2193,(R Z5743 u120 120),Z2193,Z2193⟩,⟨Z3209,Z6972,Z3209,Z3209⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4591 u109 109),(R Z7848 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5231 u120 120),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2581,(R Z5859 u120 120),Z2581,Z2581⟩,⟨Z3456,(R Z7200 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z970,(R (R Z4750 u15 15) u78 78),Z970,Z970⟩,⟨(R u4 Z1828 4),Z5367,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z6294 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3735,(R Z7409 u16 16),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7437 u16 16),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R Z4793 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z5403,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6446 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4027 u78 78),(R Z7602 u111 111),(R u65 Z206 65)⟩,⟨(R u32 Z1191 32),(R Z4896 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2042,Z5661,Z2042,Z2042⟩,⟨Z2999,(R Z6785 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z461,(R Z4303 u124 124),(R Z7758 u64 64),Z461⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5029 u15 15) u109 109) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2241 u111 111),(R Z5807 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7053 u16 16),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z752,(R Z4654 u112 112),Z752,Z752⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5284,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2648,(R Z6026 u64 64),Z2648,Z2648⟩,⟨Z3574,(R Z7275 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R (R Z7457 u16 16) u46 46),(R u65 Z33 65)⟩,⟨(R u86 Z1105 86),(R Z4825 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1951,Z5527,Z1951,Z1951⟩,⟨(R u117 Z2847 117),(R Z6568 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4060 u15 15),(R Z7672 u64 64),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4934 u15 15) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5692 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3073 u64 64),(R Z6870 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z546,(R Z4412 u124 124),(R (R Z7793 u46 46) u64 64),Z546⟩,⟨Z1479,(R Z5045 u15 15),Z1479,Z1479⟩,⟨(R Z2320 u46 46),(R Z5826 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z4698 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),(R Z5304 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2677,(R Z6100 u64 64),Z2677,Z2677⟩,⟨Z3620,(R (R Z7303 u16 16) u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R (R Z7480 u16 16) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z4855 u78 78) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1973,(R Z5555 u120 120),Z1973,Z1973⟩,⟨(R u57 Z2927 57),(R Z6669 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4104 u15 15),(R Z7693 u46 46),(R u4 Z340 4)⟩,⟨Z1320,(R Z4973 u15 15),Z1320,Z1320⟩,⟨(R u106 Z2177 106),(R (R Z5725 u109 109) u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6928 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4526 u112 112),(R Z7833 u46 46),(R u68 Z592 68)⟩,⟨(R u32 Z1516 32),Z5202,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5846 u112 112),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3418,(R (R Z7169 u46 46) u64 64),Z3418,Z3418⟩⟩,⟨⟨Z914,(R (R Z4735 u15 15) u78 78),Z914,Z914⟩,⟨Z1803,Z5339,Z1803,Z1803⟩,⟨(R u53 Z2729 53),(R Z6230 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3686,(R Z7384 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3976 u15 15) u78 78),(R Z7566 u64 64),(R u68 Z167 68)⟩,⟨Z1158,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1158,Z1158⟩,⟨Z2009,(R Z5573 u120 120),Z2009,Z2009⟩,⟨(R u121 Z2943 121),(R (R Z6708 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,(R Z4226 u112 112),(R Z7723 u46 46),Z387⟩,⟨(R u27 Z1358 27),(R (R Z5004 u15 15) u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2198,Z5752,Z2198,Z2198⟩,⟨(R Z3234 u64 64),(R Z6991 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,(R Z4606 u120 120),Z657,Z657⟩,⟨Z1568,Z5247,Z1568,Z1568⟩,⟨Z2601,(R Z5864 u120 120),Z2601,Z2601⟩,⟨Z3491,Z7221,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z980 4),(R Z4773 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5372,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z6310 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3741,(R Z7414 u16 16),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R (R Z7441 u16 16) u111 111),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R Z4797 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R Z5409 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),(R Z6490 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4036 u78 78) u120 120),(R Z7622 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1209 86),(R (R Z4901 u78 78) u124 124),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2050,(R Z5676 u120 120),Z2050,Z2050⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6790 u16 16) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4310,(R (R Z7767 u64 64) u111 111),(R u106 Z476 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5033 u15 15) u109 109) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2249,(R Z5812 u120 120),Z2249,Z2249⟩,⟨Z3322,(R Z7072 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R Z756 u111 111),(R Z4666 u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1663 1),(R (R Z5289 u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6038,Z2659,Z2659⟩,⟨Z3589,(R Z7282 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R Z7462 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z4842 u78 78) u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1959,Z5531,Z1959,Z1959⟩,⟨(R Z2880 u64 64),(R Z6628 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z304,(R Z4078 u15 15),(R Z7677 u64 64),Z304⟩,⟨Z1299,(R Z4943 u15 15),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5703 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3078 u64 64),(R Z6879 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4420,(R (R Z7814 u46 46) u64 64),(R u4 Z560 4)⟩,⟨Z1497,(R Z5049 u15 15),Z1497,Z1497⟩,⟨Z2402,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2402,Z2402⟩,⟨Z3376,(R Z7124 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4710 u120 120) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1749 106),(R Z5310 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2695,Z6142,Z2695,Z2695⟩,⟨Z3642,Z7322,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u4 Z147 4)⟩,⟨Z1129,(R (R Z4868 u78 78) u109 109),Z1129,Z1129⟩,⟨Z1977,(R (R Z5559 u109 109) u112 112),Z1977,Z1977⟩,⟨(R u121 Z2931 121),(R Z6678 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4112 u15 15) u124 124),Z7699,(R u4 Z353 4)⟩,⟨Z1328,(R Z4977 u15 15),Z1328,Z1328⟩,⟨(R u106 Z2182 106),(R Z5731 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3198,(R Z6940 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z609,(R Z4540 u120 120),(R Z7838 u46 46),Z609⟩,⟨(R u86 Z1535 86),Z5207,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5850 u112 112) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R Z7187 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4742 u15 15) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1814,(R Z5356 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2736 53),Z6270,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3716,(R (R Z7392 u46 46) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3986 u78 78),Z7576,(R u68 Z171 68)⟩,⟨Z1163,(R (R Z4884 u78 78) u112 112),Z1163,Z1163⟩,⟨Z2022,Z5579,Z2022,Z2022⟩,⟨(R u57 Z2947 57),(R Z6727 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4240 u120 120),(R Z7728 u46 46),(R u1 Z398 1)⟩,⟨(R u27 Z1366 27),(R (R Z5008 u15 15) u120 120),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2212,(R (R Z5792 u109 109) u120 120),Z2212,Z2212⟩,⟨Z3244,(R Z7008 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4620,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1595,Z5257,Z1595,Z1595⟩,⟨Z2609,Z5868,Z2609,Z2609⟩,⟨Z3506,(R Z7237 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z987 4),(R Z4778 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5387 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z6326 u16 16),Z2753,Z2753⟩,⟨Z3760,(R Z7421 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7447 u16 16),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4817 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1919 u109 109),(R Z5414 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2819 53),(R Z6517 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z225,(R (R Z4040 u78 78) u124 124),Z7641,Z225⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4923 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2060,(R (R Z5680 u109 109) u112 112),Z2060,Z2060⟩,⟨(R u57 Z3013 57),Z6823,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4388,Z7782,(R Z515 u15 15)⟩,⟨Z1469,(R (R Z5037 u15 15) u112 112),Z1469,Z1469⟩,⟨(R Z2266 u42 42),Z5816,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3337,(R Z7076 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4683 u124 124),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R (R Z5295 u112 112) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6058,Z2663,Z2663⟩,⟨Z3595,(R (R Z7291 u64 64) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R (R Z7471 u16 16) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1117 86),(R (R Z4846 u78 78) u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1964,Z5537,Z1964,Z1964⟩,⟨(R Z2885 u64 64),(R Z6642 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z322,(R (R Z4090 u15 15) u109 109),(R (R Z7682 u46 46) u111 111),Z322⟩,⟨Z1310,(R (R Z4949 u15 15) u124 124),Z1310,Z1310⟩,⟨(R u106 Z2163 106),(R Z5717 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6886 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4490,Z7821,(R u68 Z577 68)⟩,⟨(R u32 Z1501 32),(R (R Z5053 u15 15) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2407,(R Z5837 u109 109),Z2407,Z2407⟩,⟨Z3384,(R Z7136 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z885 u22 22),(R Z4718 u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1782,Z5329,Z1782,Z1782⟩,⟨(R Z2716 u124 124),(R Z6158 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3651,(R Z7342 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,Z7510,(R u4 Z158 4)⟩,⟨Z1135,(R (R Z4872 u78 78) u120 120),Z1135,Z1135⟩,⟨Z1995,(R Z5565 u109 109),Z1995,Z1995⟩,⟨(R u121 Z2935 121),(R (R Z6690 u46 46) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4118 u15 15),(R Z7704 u64 64),(R u68 Z367 68)⟩,⟨Z1337,(R (R Z4994 u15 15) u109 109),Z1337,Z1337⟩,⟨(R u106 Z2186 106),(R (R Z5735 u112 112) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3205,Z6961,Z3205,Z3205⟩⟩,⟨⟨Z637,Z4548,(R Z7842 u64 64),Z637⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5227 u109 109),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5854 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R Z7193 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z966,(R (R Z4746 u15 15) u78 78),Z966,Z966⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z6282 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,(R Z7397 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z175,(R Z3994 u78 78),(R Z7584 u46 46),Z175⟩,⟨Z1176,(R (R Z4888 u78 78) u112 112),Z1176,Z1176⟩,⟨(R Z2027 u111 111),(R Z5583 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2953 57),Z6740,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4250,Z7735,(R u65 Z422 65)⟩,⟨(R u27 Z1398 27),(R (R Z5021 u15 15) u109 109),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2225,(R Z5796 u112 112),Z2225,Z2225⟩,⟨Z3259,(R Z7026 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z734,(R (R Z4634 u109 109) u120 120),Z734,Z734⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5265 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2620,(R Z5872 u124 124),Z2620,Z2620⟩,⟨Z3540,(R Z7247 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4782 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z6342 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3764,(R Z7425 u16 16),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R (R Z7433 u16 16) u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R Z4790 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R (R Z5400 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6422,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4021 u78 78) u112 112),(R Z7596 u64 64),(R u1 Z186 1)⟩,⟨Z1181,(R Z4893 u78 78),Z1181,Z1181⟩,⟨Z2033,(R Z5656 u112 112),Z2033,Z2033⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6782 u16 16),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4291,(R Z7747 u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1407 32),(R (R Z5026 u15 15) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2238 u111 111),(R Z5801 u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7036 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z743,(R Z4642 u109 109),Z743,Z743⟩,⟨(R u32 Z1617 32),(R Z5281 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2645,Z6010,Z2645,Z2645⟩,⟨Z3566,(R Z7261 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R (R Z7452 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R Z4822 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),(R Z5524 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6530 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4048 u78 78),(R Z7656 u46 46),(R Z254 u22 22)⟩,⟨(R u121 Z1268 121),(R Z4931 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5688 u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z3039 121),(R Z6838 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4408 u120 120),Z7789,(R Z543 u91 91)⟩,⟨Z1474,(R Z5042 u15 15),Z1474,Z1474⟩,⟨(R Z2316 u46 46),(R (R Z5821 u109 109) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3353,(R (R Z7081 u16 16) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4694 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5300 u124 124),Z1712,Z1712⟩,⟨Z2671,(R Z6090 u111 111),Z2671,Z2671⟩,⟨Z3616,(R Z7298 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R Z7477 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1122 86),(R (R Z4852 u78 78) u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1970,(R Z5551 u109 109),Z1970,Z1970⟩,⟨(R u57 Z2921 57),(R Z6662 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z332,(R Z4098 u15 15),Z7688,Z332⟩,⟨Z1316,(R Z4970 u15 15),Z1316,Z1316⟩,⟨(R u106 Z2174 106),(R Z5722 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6914 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4520,(R (R Z7829 u46 46) u64 64),(R u68 Z587 68)⟩,⟨Z1510,Z5199,Z1510,Z1510⟩,⟨Z2418,(R (R Z5843 u112 112) u120 120),Z2418,Z2418⟩,⟨Z3413,(R Z7164 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u86 Z901 86),(R Z4727 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1796,(R Z5336 u120 120),Z1796,Z1796⟩,⟨(R u53 Z2724 53),Z6214,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,(R Z7359 u111 111),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3973 u15 15) u78 78),(R Z7556 u64 64),(R u68 Z164 68)⟩,⟨Z1153,(R (R Z4877 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2003,(R Z5570 u112 112),Z2003,Z2003⟩,⟨(R u121 Z2940 121),(R Z6702 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4211,(R Z7720 u111 111),(R u68 Z378 68)⟩,⟨(R u27 Z1346 27),(R (R Z4999 u15 15) u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2194,(R (R Z5747 u120 120) u124 124),Z2194,Z2194⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4594 u112 112),(R (R (R Z7850 u46 46) u64 64) u111 111),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),(R Z5232 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,(R Z5860 u124 124),Z2582,Z2582⟩,⟨Z3458,(R (R Z7201 u16 16) u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u4 Z973 4),(R Z4768 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5369 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z6298 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3737,(R (R Z7410 u16 16) u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,(R Z7438 u16 16),(R u1 Z17 1)⟩,⟨Z1018,(R Z4794 u78 78),Z1018,Z1018⟩,⟨(R u53 Z1888 53),(R Z5404 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2806,Z6450,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R Z4028 u78 78),(R Z7604 u64 64),(R u65 Z207 65)⟩,⟨(R u32 Z1200 32),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,Z5662,Z2044,Z2044⟩,⟨(R u57 Z3000 57),(R Z6787 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4305,(R Z7760 u111 111),(R Z462 u42 42)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5030 u15 15) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2242,(R Z5808 u124 124),Z2242,Z2242⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7057,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4658 u112 112) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5285 u109 109) u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2649,(R Z6028 u64 64),Z2649,Z2649⟩,⟨Z3575,(R Z7277 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R (R Z7458 u16 16) u111 111),(R u65 Z34 65)⟩,⟨(R u86 Z1107 86),(R Z4838 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1952,(R Z5528 u120 120),Z1952,Z1952⟩,⟨(R u117 Z2848 117),Z6580,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z281,(R Z4066 u15 15),Z7673,Z281⟩,⟨(R u121 Z1280 121),(R Z4935 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R Z5698 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3074 u64 64),(R Z6871 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R (R Z7795 u64 64) u111 111),(R u4 Z548 4)⟩,⟨Z1485,(R Z5046 u15 15),Z1485,Z1485⟩,⟨Z2321,(R Z5827 u109 109),Z2321,Z2321⟩,⟨Z3372,(R Z7114 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4699 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R (R Z5307 u120 120) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2678,(R Z6110 u16 16),Z2678,Z2678⟩,⟨Z3633,(R (R Z7304 u16 16) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R (R Z7482 u16 16) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z4856 u78 78) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1974,(R Z5556 u124 124),Z1974,Z1974⟩,⟨(R u57 Z2928 57),(R Z6670 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4106 u15 15) u120 120),(R Z7694 u111 111),(R u4 Z341 4)⟩,⟨Z1322,(R Z4974 u15 15),Z1322,Z1322⟩,⟨(R u106 Z2178 106),(R (R Z5728 u109 109) u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3183 u46 46),Z6930,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z599,Z4530,(R Z7834 u111 111),Z599⟩,⟨Z1519,(R Z5204 u120 120),Z1519,Z1519⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z5847 u112 112) u120 120) u124 124),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3420,(R (R Z7171 u64 64) u111 111),Z3420,Z3420⟩⟩,⟨⟨Z917,(R (R Z4737 u15 15) u78 78),Z917,Z917⟩,⟨Z1805,Z5352,Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R Z6234 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3689,(R Z7385 u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3982 u78 78),Z7567,(R u68 Z168 68)⟩,⟨Z1160,(R (R Z4881 u78 78) u109 109),Z1160,Z1160⟩,⟨Z2010,(R Z5574 u124 124),Z2010,Z2010⟩,⟨(R u121 Z2944 121),(R Z6710 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R Z7724 u111 111),(R u1 Z389 1)⟩,⟨(R u27 Z1363 27),(R (R Z5005 u15 15) u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2199,(R (R Z5789 u109 109) u112 112),Z2199,Z2199⟩,⟨(R Z3235 u64 64),(R Z7000 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z658,(R Z4608 u120 120),Z658,Z658⟩,⟨(R u27 Z1571 27),Z5249,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2602,(R Z5865 u120 120),Z2602,Z2602⟩,⟨Z3493,(R Z7223 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z982 4),(R Z4775 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R Z5382 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R Z6314 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3756,(R Z7416 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R Z7442 u16 16),(R u65 Z22 65)⟩,⟨(R u53 Z1039 53),(R Z4798 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),Z5410,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),(R Z6492 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4037 u78 78) u124 124),(R Z7626 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1211 86),(R (R Z4902 u78 78) u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2052,(R Z5677 u124 124),Z2052,Z2052⟩,⟨(R u57 Z3010 57),(R Z6791 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4374,(R Z7768 u64 64),(R u106 Z482 106)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5034 u15 15) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2263 u42 42),(R Z5813 u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3323,(R Z7073 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R Z757 u111 111),Z4674,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u1 Z1666 1),(R Z5291 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,(R Z6042 u16 16),Z2660,Z2660⟩,⟨Z3591,(R Z7286 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R Z7466 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4843 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1961,Z5533,Z1961,Z1961⟩,⟨(R Z2881 u64 64),Z6630,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4080 u15 15),(R Z7679 u111 111),(R Z306 u15 15)⟩,⟨Z1300,(R (R Z4944 u15 15) u109 109),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5704 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4470,(R (R Z7816 u64 64) u111 111),(R u4 Z561 4)⟩,⟨Z1498,(R Z5050 u15 15),Z1498,Z1498⟩,⟨Z2403,(R (R Z5833 u109 109) u120 120),Z2403,Z2403⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩,⟨⟨Z859,(R (R Z4711 u120 120) u124 124),Z859,Z859⟩,⟨(R u106 Z1755 106),(R Z5311 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6146,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3644,(R Z7331 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u4 Z154 4)⟩,⟨Z1131,(R (R Z4869 u78 78) u112 112),Z1131,Z1131⟩,⟨Z1982,(R Z5561 u109 109),Z1982,Z1982⟩,⟨(R u121 Z2932 121),Z6682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4113 u15 15),Z7700,(R u68 Z361 68)⟩,⟨Z1331,(R Z4978 u15 15),Z1331,Z1331⟩,⟨(R u106 Z2183 106),(R Z5732 u112 112),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3199,(R (R Z6943 u16 16) u111 111),Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4542 u124 124),(R (R Z7839 u46 46) u64 64),Z618⟩,⟨(R u86 Z1544 86),Z5223,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5851 u112 112) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,(R Z7189 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z940,(R (R (R Z4743 u15 15) u78 78) u109 109),Z940,Z940⟩,⟨Z1815,(R Z5359 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2737 117),Z6272,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R Z7393 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3987 u78 78),(R Z7577 u64 64),(R u68 Z172 68)⟩,⟨Z1164,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1164,Z1164⟩,⟨(R Z2024 u111 111),Z5580,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2948 57),(R Z6733 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4242 u124 124),(R (R Z7729 u46 46) u64 64),(R u65 Z415 65)⟩,⟨(R u27 Z1367 27),(R (R Z5009 u15 15) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2219,(R (R Z5793 u109 109) u124 124),Z2219,Z2219⟩,⟨Z3246,(R Z7015 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4622 u109 109) u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1599,Z5259,Z1599,Z1599⟩,⟨Z2610,(R (R Z5869 u120 120) u124 124),Z2610,Z2610⟩,⟨Z3536,Z7238,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z989 4),(R Z4779 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5388,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z6330 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3761,(R (R Z7422 u16 16) u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7448 u16 16),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4818 u78 78) u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1924,(R Z5416 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z6519 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,(R Z4044 u78 78),(R Z7642 u64 64),Z228⟩,⟨(R u57 Z1242 57),(R Z4925 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5683 u109 109) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6825 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z526,(R Z4392 u109 109),(R Z7784 u111 111),Z526⟩,⟨Z1470,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1470,Z1470⟩,⟨(R u106 Z2270 106),(R (R Z5817 u109 109) u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3339,(R Z7077 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4686,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1698 65),(R Z5296 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6066,Z2665,Z2665⟩,⟨Z3596,(R Z7292 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3862,(R Z7472 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4847 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1965,(R Z5538 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2914 57),Z6646,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z327,(R (R Z4092 u15 15) u109 109),(R (R Z7684 u46 46) u64 64),Z327⟩,⟨Z1311,(R Z4950 u15 15),Z1311,Z1311⟩,⟨(R u106 Z2164 106),(R Z5718 u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4498 u120 120),(R Z7822 u64 64),(R u68 Z580 68)⟩,⟨(R u32 Z1503 32),(R (R Z5054 u15 15) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2409,(R Z5838 u112 112),Z2409,Z2409⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩,⟨⟨(R Z887 u22 22),(R Z4720 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1787,Z5331,Z1787,Z1787⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6166 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3671,Z7343,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R Z7511 u64 64),(R u68 Z160 68)⟩,⟨Z1137,(R (R Z4873 u78 78) u124 124),Z1137,Z1137⟩,⟨Z1998,(R Z5566 u112 112),Z1998,Z1998⟩,⟨(R u121 Z2936 121),(R Z6694 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4120 u15 15),(R Z7711 u64 64),(R u68 Z371 68)⟩,⟨Z1338,(R (R Z4995 u15 15) u112 112),Z1338,Z1338⟩,⟨(R u106 Z2187 106),(R Z5736 u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3206,Z6964,Z3206,Z3206⟩⟩,⟨⟨Z639,Z4552,(R (R Z7843 u46 46) u111 111),Z639⟩,⟨(R u32 Z1555 32),(R Z5228 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5855,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3445,(R Z7196 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4747 u15 15) u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z5364,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z6284 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,(R Z7399 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3995 u78 78),Z7586,(R u1 Z176 1)⟩,⟨Z1177,(R Z4889 u78 78),Z1177,Z1177⟩,⟨(R Z2028 u111 111),(R Z5584 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6749 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4265,Z7736,(R u65 Z424 65)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z5022 u15 15) u112 112),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2230,(R Z5797 u112 112),Z2230,Z2230⟩,⟨(R Z3260 u111 111),(R Z7028 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z736,(R (R Z4636 u109 109) u120 120),Z736,Z736⟩,⟨(R (R Z1604 u91 91) u96 96),Z5267,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2623,Z5954,Z2623,Z2623⟩,⟨Z3547,(R Z7254 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4783 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R (R Z5394 u109 109) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z6346 u16 16) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3775,(R Z7428 u16 16),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36809 ok36809)
