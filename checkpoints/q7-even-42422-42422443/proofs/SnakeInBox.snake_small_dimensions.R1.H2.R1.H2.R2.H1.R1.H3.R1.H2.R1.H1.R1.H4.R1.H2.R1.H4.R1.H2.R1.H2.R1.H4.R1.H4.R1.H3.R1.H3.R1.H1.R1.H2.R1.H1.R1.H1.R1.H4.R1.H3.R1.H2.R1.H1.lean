import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s32455 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 1044936275599540280) (lf 90117)) (node (lf 8486285992611741450374) (lf 5234933788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 7674485122781442850828) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646725) (lf 139647037456412) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 810743594062610478) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832787605) (lf 9371972927815693402198) (lf 14832787605) (lf 14832787605)) (node (lf 8389566517) (lf 8560081961807954444302) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 1026922978548154426) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 9297996781644673400884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 23220338714) (lf 1022431474152505358) (lf 23220338714) (lf 23220338714)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 123154228707424) (lf 33537051025429) (lf 33537051025429)) (node (lf 12617908384) (lf 1135024762163740726) (lf 12617908384) (lf 12617908384)) (node (lf 135805324288167) (lf 124805710331942) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 127554087092256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335429) (lf 3375481) (lf 8560226102284798001212) (lf 1335429)) (node (lf 11879653543) (lf 102262634922012) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 9298167931624653324364) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 8560009903114404757516) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 98964972421172) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 8486340039101441851438) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854576788) (lf 1035951067651424352) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798679) (lf 999917874062229518) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931263069331460) (lf 1026932871938015237) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511025036863824265240) (lf 8486466143189543338036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193520556703776) (lf 1044959918052671508) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293461) (lf 108861718052886) (lf 3293461) (lf 3293461))) (node (node (lf 14966546583) (lf 126451354222597) (lf 14966546583) (lf 14966546583)) (node (lf 125907840311491) (lf 139646433361974) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 1022420481854636088) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 127554355527716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 3408255) (lf 15570108478) (lf 303109)) (node (lf 1532075) (lf 7516831772) (lf 1532075) (lf 1532075)) (node (lf 53331750412361) (lf 1135024762163740750) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 114358605185036) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43433863553039) (lf 1144013270325116980) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170915) (lf 8486466139891008454702) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1144039658134372452) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 6789140490831622602772) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 126450682937349) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 1135006070466281524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1013430876934635680) (lf 1022418280818081818) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 103364428267546) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164750401552) (lf 138547525812344) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 963880284776317062) (lf 1035930175722340410) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 1859646) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473751) (lf 936839987327385638) (lf 3473751) (lf 3473751)))) (node (node (node (lf 335879) (lf 125353386082332) (lf 999917878491414608) (lf 335879)) (node (lf 15906250893) (lf 1144037459110920220) (lf 15906250893) (lf 15906250893)) (node (lf 114912656949392) (lf 1144040757645852750) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007219) (lf 999883789201260558) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 8926396470) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 1135002771931398190) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769431) (lf 1022407284762116108) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 999906879348441108) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 112157702848566) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644005) (lf 124809335013408) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178801) (lf 7969786161343779700768) (lf 3178801) (lf 3178801))) (node (node (lf 12148056227) (lf 1135002771930857500) (lf 12148056227) (lf 12148056227)) (node (lf 13490512069) (lf 9298167921729048674362) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 124809469689944) (lf 2056429) (lf 2056429)) (node (lf 3473761) (lf 103365904662576) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 114361557975096) (lf 155655)) (node (lf 1384489) (lf 126450682740764) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 112157702864972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 6051198665889813790732) (lf 16980484325) (lf 16980484325))) (node (node (lf 1384601) (lf 95666437734446) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 9371756733043346669614) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449541) (lf 9371981935014948159574) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 101164599672846) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 102262634921989) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 918833287546896436) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980386013) (lf 16845488142) (lf 16980386013) (lf 16980386013)) (node (lf 3195149) (lf 96767089967126) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477261) (lf 1135030260326170720) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570601027) (lf 123153356161078) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309887) (lf 6789194542823244169252) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3473785) (lf 14765490236) (lf 1335431)) (node (lf 12416524453) (lf 963882476215304220) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1035940072535146572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 999895883695128588) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 98964972617780) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 9371783754641110941742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426915254343) (lf 1144037459111051360) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 127552879132686) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 112158239719429) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 9371909858729212428340) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 1022407285433204758) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227927) (lf 118757322850326) (lf 3227927) (lf 3227927))) (node (node (lf 999887088542466190) (lf 126452763656294) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15369609413) (lf 918836583800078394) (lf 15369609413) (lf 15369609413)) (node (lf 62129454227497) (lf 1022435875017654328) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440973) (lf 999895885439959078) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1351813) (lf 3539327) (lf 999913479639531588) (lf 1351813)) (node (lf 11745452171) (lf 1008923970718318620) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 123152819290190) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 14899314700) (lf 958515) (lf 958515))) (node (node (lf 9961593105863934074886) (lf 102258474139655) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 837768498751226002) (lf 8412724199592309817390) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 118211661586583) (lf 1135033558257041510) (lf 118211661586583) (lf 118211661586583)) (node (lf 208915598770236) (lf 90169885884436) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 5972893717) (lf 9060614222) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 918836583665713206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 1022435873004388378) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 118757591285786) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 1144052852743716988) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 1144016568389845050) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 108862791794726) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335889) (lf 9060614172) (lf 14765654096) (lf 335889)) (node (lf 1062946280492531852) (lf 1135032458745249820) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728595) (lf 138546787582030) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 7674584203072756809742) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 138546787041285) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995733) (lf 9372080992216517935150) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769369) (lf 1022425976460066828) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204511707358) (lf 990906277163565076) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 32437539397651) (lf 117656670634070) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576148527) (lf 123151745400886) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 8560136014899087638560) (lf 3424565) (lf 3424565))) (node (node (lf 15369412773) (lf 918833285130780700) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 1026922977675739194) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 15235530972) (lf 2056431) (lf 2056431)) (node (lf 3375461) (lf 108863462883376) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 14899675192) (lf 286731)) (node (lf 7046766631) (lf 139646432886812) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 2072813) (lf 8559955859918876213260) (lf 2072813) (lf 2072813))) (node (node (lf 1138699) (lf 1035923580733145134) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 95665565122606) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832672917) (lf 1144031961552978006) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 120955809021966) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1135009369605242938) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1008905279020580916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101321431) (lf 1022407285298987028) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 101165136543766) (lf 3211535) (lf 3211535))) (node (node (lf 10478020867438799912972) (lf 125353251962980) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624729795) (lf 125351842578486) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 15235072038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 8560118002699601379364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3391869) (lf 122058944577598) (lf 1597579)) (node (lf 15637881001) (lf 112157702848540) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1144026463994773580) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017630382) (lf 8560136003903971360780) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9887580933094851559428) (lf 1026919677798285319) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702673) (lf 1008901980485697582) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713690646) (lf 1035953266137808996) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66527500640313) (lf 82473304375316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84023517546404981246148614) (lf 1144026464464650316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399019) (lf 9298167918430513791028) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709890961617) (lf 1022431474689376278) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 87971265249306) (lf 3162395) (lf 3162395))) (node (node (lf 122056126677134) (lf 1144040757645852677) (lf 122056126677134) (lf 122056126677134)) (node (lf 56630687948871) (lf 8486421110491804434490) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1022435875286089788) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440975) (lf 7674674288259443916838) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 3624108039) (lf 14899773508) (lf 319495)) (node (lf 11879669901) (lf 117655797940252) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192721) (lf 1035953265466703950) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 999880490666328078) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 5234933767) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 9371954891426951331886) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 139646433427568) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548160517701820) (lf 96766955749396) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893333) (lf 138547391594574) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 1026922976333217846) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 1022408385615937568) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 6125057710773940551712) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 918829986595848220) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 963872582355566650) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1022435876628267088) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 8560262118987189125158) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869320014184452) (lf 9060679708) (lf 14765719640) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 1135033558256893980) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 8486511197877514797142) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 7674593210272011567118) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 139646903238710) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 98963563135028) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 1044959917515800588) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 1044957169273602068) (lf 3260675) (lf 3260675))) (node (node (lf 10404224881745549475850) (lf 1135024762902249558) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1432179320012849198) (lf 8053702710) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 57731273252903) (lf 936838889090973732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 108862389141536) (lf 3522871) (lf 3522871))) (node (node (lf 56628540203047) (lf 1026919677798285340) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 1035930176930496570) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 1818723) (lf 1859755) (lf 1859755)) (node (lf 3359079) (lf 8560262124484747264048) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 12616974396) (lf 548899)) (node (lf 3825606697) (lf 1008908577555300380) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 9371909871923351961676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 84671790792716) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885804043) (lf 1135002771930857477) (lf 2885804043) (lf 2885804043)) (node (lf 1071953480082866318) (lf 837765193437495342) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 990910679371776148) (lf 1026943868396666976) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147447) (lf 107761669537806) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1144016568994218042) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 98964100202548) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1022425976996937748) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 10066837526) (lf 3178773) (lf 3178773))) (node (node (lf 10805764239) (lf 125352379449351) (lf 10805764239) (lf 10805764239)) (node (lf 97926681079912863791333380) (lf 126451354222646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 124809469362224) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 990906278237306916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 13959299134) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 117653516173340) (lf 3959775267) (lf 3959775267)) (node (lf 12322920480632667160590) (lf 1008923970718318670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992464) (lf 990899679556829196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472331) (lf 98964099989509) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 95665565319214) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 125352379547748) (lf 122610110881991) (lf 122610110881991)) (node (lf 113643491687329514818043960) (lf 720657308400746516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 963853893275631750) (lf 123154362794062) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584834534455804051498) (lf 1026919679140855860) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8302034753247350751392) (lf 1044959918186889238) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473693) (lf 96767358402586) (lf 3473693) (lf 3473693))) (node (node (lf 1297054836503805968) (lf 139647037456496) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98531217821735768226848774) (lf 9371864826031473524794) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 16845865020) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 101166210285606) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 112159112134684) (lf 999917877820325958) (lf 1368199)) (node (lf 11879620749) (lf 1035951066443415580) (lf 11879620749) (lf 11879620749)) (node (lf 123709085556937) (lf 1144039658134208590) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 999881590177972238) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 123154228576310) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 9298185929530488422446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1022398488668962828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 8560136008302017871892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780629) (lf 1008923973201428566) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 1135009369000722486) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 124805307678752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 7231871362397781671968) (lf 3309863) (lf 3309863))) (node (node (lf 10773132748219717271556) (lf 1026916379263352860) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028805) (lf 8412724206189379584058) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 1044959922079203408) (lf 614443) (lf 614443)) (node (lf 3539291) (lf 999900284157624368) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646727) (lf 138547525812252) (lf 15571058792) (lf 1646727)) (node (lf 34637904994343) (lf 139646433361948) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 9371954913417183887446) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 91268994875406) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027202705) (lf 102263507501114) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 837768491972378676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272217) (lf 1022405085873045518) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 6789122477532624715798) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 1026943869269082208) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416589985) (lf 1026938369496236086) (lf 12416589985) (lf 12416589985)) (node (lf 135805726957799) (lf 1044959919126413348) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 118757993938976) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952419553286) (lf 1135006070465789980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 630859) (lf 1135009369001164858) (lf 630859) (lf 630859)) (node (lf 9224444023323630321834) (lf 5903597691702104670220) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506535) (lf 127555160834096) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 12348538936) (lf 155653)) (node (lf 1035920284480454790) (lf 117653515976732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 963882476215320652) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 999877191997177868) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253521) (lf 810743599364210734) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 6862999539014284247086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 1035945569556414550) (lf 14832836805) (lf 14832836805)) (node (lf 7852564533) (lf 96766553096206) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422740499) (lf 1026922978682372154) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796967) (lf 9371783757939645825076) (lf 31339772796967) (lf 31339772796967)) (node (lf 23220273178) (lf 1022435872199081998) (lf 23220273178) (lf 23220273178)) (node (lf 3260681) (lf 7674593214670058078230) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025421) (lf 123154362925152) (lf 33537051025421) (lf 33537051025421)) (node (lf 12349472928) (lf 1026943867054456886) (lf 12349472928) (lf 12349472928)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 7674593222366639472676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597573) (lf 3408249) (lf 114361826410556) (lf 1597573)) (node (lf 12416524455) (lf 1135009369000722460) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 9371954907919625748556) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 87970325725196) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 837768495663366196) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 837765195719196718) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 9298194964217533874272) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 118756785979406) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 1026932874152804428) (lf 10268876947) (lf 10268876947)) (node (lf 94300641405253634983526424) (lf 963869283820683316) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1585320401054597152) (lf 15234924564) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326229) (lf 990906277297782806) (lf 3326229) (lf 3326229))) (node (node (lf 14966546575) (lf 126452763590758) (lf 14966546575) (lf 14966546575)) (node (lf 15369543875) (lf 138546787582006) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 124806918291512) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 6789194543922755797030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 565253) (lf 3441023) (lf 999907982081310788) (lf 565253)) (node (lf 1400971) (lf 8053702684) (lf 1400971) (lf 1400971)) (node (lf 62127843434569) (lf 1144031961552699470) (lf 62127843434569) (lf 62127843434569)) (node (lf 974965) (lf 118756651761676) (lf 974965) (lf 974965))) (node (node (lf 9961448974183116652550) (lf 1144013270459334708) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 963865985285799982) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 9372081021903331885156) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598835820) (lf 7231862348601457147924) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893719) (lf 126452763508814) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 1144013269855240244) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 1022420479841370138) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 10335272986) (lf 3244321) (lf 3244321))) (node (node (lf 1319065) (lf 139646433427461) (lf 1319065) (lf 1319065)) (node (lf 1035937878814244998) (lf 102262098214970) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541313192) (lf 2056254) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490135) (lf 120957419634726) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598023) (lf 126450682527749) (lf 8560262142076933308496) (lf 598023)) (node (lf 12684927117) (lf 1035953265466703900) (lf 12684927117) (lf 12684927117)) (node (lf 123159329734800) (lf 8053981262) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056439) (lf 6493974567954688507918) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 9060614198) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 1144009971320356910) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 1022408384273760268) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443678942) (lf 107762072190996) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14564139161) (lf 117656670568534) (lf 14564139161) (lf 14564139161)) (node (lf 1548469) (lf 1135019264605519926) (lf 1548469) (lf 1548469)) (node (lf 128108474179749) (lf 124809469231136) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 96767761055776) (lf 3211569) (lf 3211569))) (node (node (lf 15369281699) (lf 1144009971319816220) (lf 15369281699) (lf 15369281699)) (node (lf 14027399367) (lf 9371954898024021098554) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707)) (node (lf 3490145) (lf 120958090723376) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286727) (lf 3375473) (lf 118759604551736) (lf 286727)) (node (lf 2751782949) (lf 7516635164) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 112158239735884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 666609714825691148) (lf 15906676941) (lf 15906676941))) (node (node (lf 1646745) (lf 963865986695086126) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 95662746550318) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564237461) (lf 1135024762163953750) (lf 14564237461) (lf 14564237461)) (node (lf 2007269) (lf 999902480899211278) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 102263507845178) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 918833288083767348) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353229) (lf 1022399588717477908) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 6936804516513626652694) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 1035953265466703877) (lf 33537050976269) (lf 33537050976269)) (node (lf 5033746499) (lf 1135030259721961526) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 124809335062566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 999895885305741348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1044957171957956668) (lf 1597575)) (node (lf 15637749925) (lf 1008918473160097820) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 9371981929517390020684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 96766418878476) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 963869285229969460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155862660448272) (lf 918829986730311726) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 48934106488855) (lf 1135030259722158176) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 5903633724897170210836) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 112159112495180) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8412724202890844700724) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179345) (lf 1022408384944848918) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 14765178902) (lf 3277079) (lf 3277079))) (node (node (lf 122056529363094) (lf 126451891093511) (lf 122056529363094) (lf 122056529363094)) (node (lf 8412634141899923931268) (lf 7896125300132025040954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1044959920468590648) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 8560081975002093977638) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 8926461959) (lf 8560226106682844512324) (lf 1613957)) (node (lf 12550758563) (lf 1026938369496236060) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 123153356161102) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 127552744914956) (lf 974947) (lf 974947))) (node (node (lf 11745239183) (lf 102263641554998) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 1008901981559586862) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1144040757646000230) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037500) (lf 747678906165018644) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825475609) (lf 8053702661) (lf 3825475609) (lf 3825475609)) (node (lf 1126002723126591642) (lf 102259816349750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876195) (lf 124809469181978) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 14765211674) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 1144052852877934716) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8265105217603160948794) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 124809469542470) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 990906278371524646) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598033) (lf 8053293061) (lf 1044957173300133968) (lf 598033)) (node (lf 1062952877965000844) (lf 1144039658134208540) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 712787) (lf 139646433427534) (lf 712787) (lf 712787)) (node (lf 2056419) (lf 999889286759481358) (lf 2056419) (lf 2056419))) (node (node (lf 11879456911) (lf 138547391594550) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 837768490630168628) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438467608) (lf 1022431474018287628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555360443678942) (lf 114359142055956) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3959660571) (lf 117656804851798) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705591) (lf 125351037091894) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522869) (lf 103364830920736) (lf 3522869) (lf 3522869))) (node (node (lf 8412526037914533249156) (lf 98961281417244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 9298185936127558189114) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 1859804) (lf 1958091) (lf 1958091)) (node (lf 3391845) (lf 990906279042613296) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 127555697705016) (lf 548875)) (node (lf 3288670245) (lf 918836583665713180) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849485) (lf 963882477960216652) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941709) (lf 81373255860236) (lf 1941709) (lf 1941709))) (node (node (lf 1006739467) (lf 95666438012974) (lf 1006739467) (lf 1006739467)) (node (lf 792729753094504590) (lf 1135002771930923054) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443482261) (lf 9372081014206750490710) (lf 16443482261) (lf 16443482261)) (node (lf 8523817079) (lf 1044913185855356942) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 1135009369000722439) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1026919677798498356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114603743) (lf 1022408384810631188) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 846759197478977558) (lf 3244303) (lf 3244303))) (node (node (lf 10805797015) (lf 125353386180708) (lf 10805797015) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 125352379449398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1022418282294476848) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 103365099356196) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3416479) (lf 13288128574) (lf 1335443)) (node (lf 8560118009301034123428) (lf 112158239719452) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 1135019264605880396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722695761) (lf 103363488743436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000833945388945089052676) (lf 1035926877187244037) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450153) (lf 1026916379263615022) (lf 1450153) (lf 1450153)) (node (lf 12618104419007622332438) (lf 1035953266674679908) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164312) (lf 990876590349172756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256777044238889312262) (lf 117656670355534) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 9371954894725486215220) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890961569) (lf 1022435872735952918) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277083) (lf 747682204699901978) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 138547391594608) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 918836586081779770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 124809469460540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457359) (lf 990893084231794726) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 9060139036) (lf 127556503011396) (lf 581639)) (node (lf 11476967565) (lf 1135024762163740700) (lf 11476967565) (lf 11476967565)) (node (lf 101553310987325458780586000) (lf 125351842578510) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 8559955861018387841038) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 9060335670) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 8486529190285791756334) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1144052852273938544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 8560117993903508357140) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780631) (lf 138547525812302) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 1035930175722176566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1022413883174158368) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 6493992592248802672672) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 95662746484764) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 963872582892437562) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 120960238510160) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 14765309990) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187975) (lf 138546786828293) (lf 14899937368) (lf 1187975)) (node (lf 26941189349415) (lf 1144040757645852700) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728707) (lf 1008923971792142422) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 990883187016384526) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 139647037456438) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 1135006070465806388) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 15234859020) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 14899380244) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 1144031961552699397) (lf 12550627475) (lf 12550627475)) (node (lf 12685090993) (lf 138546787237942) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798918) (lf 1022431475628900388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178809) (lf 990906277968871456) (lf 3178809) (lf 3178809))) (node (node (lf 88858040197222780681601030) (lf 1035926877187244060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 9298194943326812946490) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 1859806) (lf 2056395) (lf 2056395)) (node (lf 3408231) (lf 118759067680816) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 107764756545596) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1026922976333217820) (lf 7046832169) (lf 7046832169)) (node (lf 130306960662733) (lf 8412724216084984234060) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211023) (lf 6493974566855176880140) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 1135002772535476270) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082833550) (lf 7896044228741662457902) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269854691476) (lf 9298185957018279116896) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8523800679) (lf 108861181181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 112159112151116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 1135006070466002996) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 1022431474555158548) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 7305793441184017317910) (lf 3195157) (lf 3195157))) (node (node (lf 14966595735) (lf 1135032459349426276) (lf 14966595735) (lf 14966595735)) (node (lf 11953940559313576148996) (lf 126451891093558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 1044959919931719728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 114360215797796) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3539325) (lf 14496235582) (lf 1089541)) (node (lf 3959775243) (lf 123151745400860) (lf 3959775243) (lf 3959775243)) (node (lf 1712209) (lf 1026938369496236110) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 107761535320076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758505101) (lf 98964972961844) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 1135002771931119662) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 1135032458745348196) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 7969714097152671875092) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 125351037091845) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 1035926877858742324) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1013431976714764448) (lf 15234940950) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490077) (lf 101165404979226) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164750401552) (lf 138546787581957) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118210990497987) (lf 963872580610670650) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108541542600) (lf 124808529051710) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359063) (lf 846767993571999782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 9060335644) (lf 14765572166) (lf 1630343)) (node (lf 15906250917) (lf 123152819290140) (lf 15906250917) (lf 15906250917)) (node (lf 123709085556881) (lf 126451354222670) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 82472901722126) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 123154362794038) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1035923579323858990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1022399588180606988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210015244697662) (lf 103364025614356) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12416393365) (lf 1008923973335646294) (lf 12416393365) (lf 12416393365)) (node (lf 1548475) (lf 1144016568389681206) (lf 1548475) (lf 1548475)) (node (lf 107598678076773038304280612) (lf 1022425977802244128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 8560036935707285307424) (lf 3440943) (lf 3440943))) (node (node (lf 10773348921001831055364) (lf 1035923578652311580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973352521) (lf 8486511182484352008250) (lf 5973352521) (lf 5973352521)) (node (lf 13355938164704931299370) (lf 13959454800) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3318163) (lf 8560118009296671146032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187973) (lf 139646432673797) (lf 15571075176) (lf 1187973)) (node (lf 26941189316623) (lf 138546787581980) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836819) (lf 8486529212276024311894) (lf 14832836819) (lf 14832836819)) (node (lf 8121131109) (lf 7674638246268285353998) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 102263641718842) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 8264979113515059462196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905540248) (lf 1022413881966198798) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1026943869403299936) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366442483872) (lf 1035945568885194806) (lf 103366442483872) (lf 103366442483872)) (node (lf 131407277777095) (lf 15235055652) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 1044956070567280672) (lf 3391803) (lf 3391803))) (node (node (lf 127005338443943) (lf 1144013269854748700) (lf 127005338443943) (lf 127005338443943)) (node (lf 647243) (lf 1144016568390123578) (lf 647243) (lf 647243)) (node (lf 1941613) (lf 6124958620587021942796) (lf 1941613) (lf 1941613)) (node (lf 3539303) (lf 846777889176649784) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 108863999754296) (lf 548869)) (node (lf 1035923583082487942) (lf 123151745204252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 1026932871938031692) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 78074720927756) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384593) (lf 95666571755566) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 810743597954924590) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443482329) (lf 1035945570093285462) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 999900281875922958) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 102263507779642) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 918833285265195060) (lf 31339772796951) (lf 31339772796951)) (node (lf 190221015138330) (lf 1044959917650018318) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293449) (lf 990883187553255446) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 123154228772960) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1035951066443415606) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 936839988602601510) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244349) (lf 8560036937906308562980) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1138823) (lf 3424633) (lf 118759872987196) (lf 1138823)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 8486529206778466173004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 7231862344203410636812) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 837768495797583924) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227842846736) (lf 837765196256067630) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106587207) (lf 123153356292192) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 14765113358) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1035940071326973957) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289750265880) (lf 963869284357554228) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025212121) (lf 1022401787874983958) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 999913476552523798) (lf 3162391) (lf 3162391))) (node (node (lf 14966513807) (lf 126452897808486) (lf 14966513807) (lf 14966513807)) (node (lf 13758963909) (lf 139646433427510) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642341) (lf 1022425979412856888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 7969786164642314584102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155205) (lf 3473791) (lf 108864805060676) (lf 1155205)) (node (lf 11745452195) (lf 138546787237916) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192783) (lf 1026943867054456910) (lf 62128917192783) (lf 62128917192783)) (node (lf 958563) (lf 1044956069225103372) (lf 958563) (lf 958563))) (node (node (lf 9961593089371192508422) (lf 102258474139653) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 963865985822670894) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1135033558256975974) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436585663037500) (lf 990882087907393556) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214797333) (lf 126452897726542) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486450858) (lf 1135006070466347060) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843875) (lf 1022425977399590938) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 8560226083593100328986) (lf 3277089) (lf 3277089))) (node (node (lf 1319057) (lf 139646903238776) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 102262635085882) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108407095464) (lf 15235317828) (lf 128108407095464) (lf 128108407095464)) (node (lf 3178841) (lf 11140579366) (lf 3178841) (lf 3178841)))) (node (node (node (lf 139269) (lf 126452897726492) (lf 118761215164496) (lf 139269)) (node (lf 846773498378748044) (lf 125351842578460) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 123159329702032) (lf 138546787516494) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023651) (lf 7674566188674247294990) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 8926462006) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 1135002771931463726) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882073) (lf 1022418279878557708) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204511772910) (lf 8560181044298291658772) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 7969822190145161576596) (lf 117656804786262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 1144026463994478646) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244337) (lf 101165807632416) (lf 3244337) (lf 3244337))) (node (node (lf 12148088997) (lf 98959670804508) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 8486529196882861523002) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 14496325720) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 11811668016) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 14765457464) (lf 548871)) (node (lf 3288670247) (lf 8053506076) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 1135019264605536332) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733))) (node (node (lf 1646761) (lf 1008901982968873006) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 1008901980485500974) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449493) (lf 1144031961552912470) (lf 16443449493) (lf 16443449493)) (node (lf 16443547829) (lf 8560136005003482988558) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 102263642062906) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680279) (lf 9371864822732938641460) (lf 34638307680279) (lf 34638307680279)) (node (lf 138553499295948) (lf 1022401787740766228) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260685) (lf 7674674279463350894614) (lf 3260685) (lf 3260685))) (node (node (lf 10478020867438799962132) (lf 1035953267547095140) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13356277955) (lf 1144037459110920246) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 124809469280294) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3219847) (lf 14899707964) (lf 1204363)) (node (lf 12416589993) (lf 1026932871938015260) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 112158240014412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 101164465455116) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1008905281503756340) (lf 1155085) (lf 1155085)) (node (lf 1450159) (lf 8265060175009817395246) (lf 1450159) (lf 1450159)) (node (lf 12618104419557713788998) (lf 1144037459111116896) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139654554501334) (lf 6789077440436839301140) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10256632912558071889926) (lf 1135019264605519877) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716906541208) (lf 1008905280094470196) (lf 101716906541208) (lf 101716906541208)) (node (lf 123710025179297) (lf 1022418280549646358) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 14899396630) (lf 3293463) (lf 3293463))) (node (node (lf 122056529363086) (lf 1135033558256893957) (lf 122056529363086) (lf 122056529363086)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 15235219512) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359055) (lf 96768163708966) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 95666571690012) (lf 114362363281476) (lf 122887)) (node (lf 12550758539) (lf 1035945568885194780) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1135030259721961550) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 6124985643284297842702) (lf 974931) (lf 974931))) (node (node (lf 11745222795) (lf 112159112134710) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 1008901982096457774) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 9372081023002843512934) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054703836) (lf 91269397528596) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972959257) (lf 8926462030) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 963872580610506806) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 1044959918455324698) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 14899429402) (lf 3260709) (lf 3260709))) (node (node (lf 11208532131) (lf 95661135872028) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 8412679170193105797178) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 1044959921408114758) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 8560226090190170095654) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335897) (lf 8926461980) (lf 14899871824) (lf 335897)) (node (lf 1062952877562298508) (lf 126451354222620) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 680003) (lf 1144052852273938510) (lf 680003) (lf 680003)) (node (lf 2056371) (lf 8560027918612425900046) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 138546787041287) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 98961281433652) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900403601495359512) (lf 1022435872064864268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 118757188632596) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 1135024762163740677) (lf 3959644179) (lf 3959644179)) (node (lf 69823216705583) (lf 126450682937398) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1022418281489170468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 10737926176) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 963869282075574300) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 2056412) (lf 1958059) (lf 1958059)) (node (lf 3424613) (lf 8560226095687728234544) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 936852081955291196) (lf 286739)) (node (lf 3825541157) (lf 102259816349724) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 963882478497087564) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 95666438078510) (lf 1812045835) (lf 1812045835)) (node (lf 1071953480082866342) (lf 1144009971319881774) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443285653) (lf 8486529217773582450784) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 9529966606) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 14161240211) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 1035926877187457076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17114587351) (lf 1022418280415428628) (lf 17114587351) (lf 17114587351)) (node (lf 3260687) (lf 103364159832086) (lf 3260687) (lf 3260687))) (node (node (lf 10805797007) (lf 125352379449349) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 1135032458745249846) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1022425978875985968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 936838887815757860) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3441021) (lf 120960238354494) (lf 1597587)) (node (lf 1400875) (lf 1135019264605519900) (lf 1400875) (lf 1400875)) (node (lf 100949364581849158054887438) (lf 1144026463994839116) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722499121) (lf 122055186432012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887797105876965343236) (lf 1035926879268028468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450129) (lf 1035923578652573742) (lf 1450129) (lf 1450129)) (node (lf 122610110882003) (lf 9298194966416557129828) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 84672327663636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 117656804573262) (lf 14429659287) (lf 14429659287)) (node (lf 33539064422427) (lf 8486529193584326639668) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890896033) (lf 124809334931478) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 91269800181786) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777241) (lf 138547525812336) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 918836586618650682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 1044959920737026108) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490127) (lf 999900283486535718) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 102258473926661) (lf 999913479773749318) (lf 1171591)) (node (lf 12684976269) (lf 1144031961552699420) (lf 12684976269) (lf 12684976269)) (node (lf 101553901350691461298454544) (lf 125352379449422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 81373390077966) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 117656670355510) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 1026916380069101614) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1144052852273938552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 101165002326036) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 139646433083399) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810909) (lf 102262098051126) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328477483077) (lf 1022418281220735008) (lf 64328477483077) (lf 64328477483077)) (node (lf 3227943) (lf 8560027928508030550048) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 963865983540641820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 9298122885732774887482) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 124809335406672) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 14899527718) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253511) (lf 138547391594524) (lf 127557845188696) (lf 1253511)) (node (lf 34637904994347) (lf 8053981212) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728659) (lf 1008923972329013334) (lf 1728659) (lf 1728659)) (node (lf 9224480056518695862450) (lf 999890386271125518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587985) (lf 918836587491065914) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 1144013269854765108) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384921) (lf 1022398488803180558) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 127553281785876) (lf 3416479) (lf 3416479))) (node (node (lf 12550627467) (lf 1144031961552699399) (lf 12550627467) (lf 12550627467)) (node (lf 12685090977) (lf 139646433083446) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798886) (lf 124809335046180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 8560226086891635212320) (lf 3277113) (lf 3277113))) (node (node (lf 88859811084653856798556166) (lf 98963563118620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9371981919621785370682) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 2056414) (lf 2056363) (lf 2056363)) (node (lf 3424615) (lf 14765391920) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 108864268189756) (lf 1138821)) (node (lf 7046897705) (lf 1035930175722176540) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 1008918474234003532) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 720652910354235404) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 1144009971790233646) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 8264979110216524578862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098997070428668052) (lf 9371972933313251541088) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800663) (lf 990906276760911886) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182728842672787832836) (lf 963882479369502796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 1144013269854961716) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556769360) (lf 1022435872601735188) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 14966595727) (lf 1144039658604183652) (lf 14966595727) (lf 14966595727)) (node (lf 11953940561512800755716) (lf 1135033558256894006) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243913) (lf 15235153968) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211591) (lf 14765293604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106501) (lf 3359103) (lf 1802302) (lf 106501)) (node (lf 1433771) (lf 125351037091868) (lf 1433771) (lf 1433771)) (node (lf 53331750412365) (lf 117655261069390) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 108861046964236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918813498284261508) (lf 98964099989511) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1144009971320078382) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1144039658134306916) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 8560009907512451268628) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 125353251864654) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 1035926878395613236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1013431976714698912) (lf 16845553686) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522845) (lf 846761396502233114) (lf 3522845) (lf 3522845))) (node (node (lf 1297089471455658008) (lf 138547391594616) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 127008023060679) (lf 1008908577555464250) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542568) (lf 15235514430) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408215) (lf 8560136018197622521894) (lf 3408215) (lf 3408215)))) (node (node (node (lf 139271) (lf 117656804573212) (lf 14899789894) (lf 139271)) (node (lf 12685025421) (lf 123153356161052) (lf 12685025421) (lf 12685025421)) (node (lf 123159329734856) (lf 126451891093582) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007267) (lf 6125012664882062114830) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 125353251864630) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 1035923579860729902) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 1022401787203895308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210015244632126) (lf 9932619796) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14563877013) (lf 1026938371710943318) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 112155421147190) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 1022431475360464928) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 91270202834976) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414891845003001860) (lf 95665028186140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1008908578629353530) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 15235416144) (lf 1958125) (lf 1958125)) (node (lf 3375457) (lf 101166881374256) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253509) (lf 139646903238684) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 139646433427484) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564352197) (lf 1026938370838528086) (lf 14564352197) (lf 14564352197)) (node (lf 8121131061) (lf 990888684574605326) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 837768494254080052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5570650139) (lf 1022425976594284558) (lf 5570650139) (lf 5570650139)) (node (lf 3178761) (lf 87970996813846) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 1035951066443415557) (lf 33537319477275) (lf 33537319477275)) (node (lf 12617973936) (lf 117655261069366) (lf 12617973936) (lf 12617973936)) (node (lf 131407277777063) (lf 1022413883576811558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 14765260832) (lf 3440955) (lf 3440955))) (node (node (lf 127005338427555) (lf 102258474139676) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 1135009369001230394) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 6493893502061884063756) (lf 7584194661) (lf 7584194661)) (node (lf 3260777) (lf 103366441533496) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 90119) (lf 3539307) (lf 990906279579484216) (lf 90119)) (node (lf 1035923583015338118) (lf 125351036895260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1035940071326990412) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 5903624713299868942348) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646737) (lf 837765197128482862) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 810743598491795502) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836757) (lf 9298194958719975735382) (lf 14832836757) (lf 14832836757)) (node (lf 2072821) (lf 8560117990604973473806) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 102263641997370) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 8265060178308352278580) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305037) (lf 15234875406) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 91269531746326) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477269) (lf 123154362990688) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 123152819290166) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1022431475763118118) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309885) (lf 91270471270436) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1204359) (lf 3449251) (lf 1044956072446328892) (lf 1204359)) (node (lf 11879653541) (lf 112155421147164) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1035940071998275660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 747674508118507532) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 918833288956182580) (lf 11476885643) (lf 11476885643)) (node (lf 1369155862660497448) (lf 9297996778346138517550) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 48934106587159) (lf 1135030259722092640) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 14899331086) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147957909) (lf 112159112429644) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289616048152) (lf 9298122882434240004148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212113) (lf 1022405086409916438) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 114359276273686) (lf 3211543) (lf 3211543))) (node (node (lf 87971266216078) (lf 126451891093509) (lf 87971266216078) (lf 87971266216078)) (node (lf 125907840344261) (lf 1144052852273938486) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1022431476971077688) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375437) (lf 990888686185218086) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1220741) (lf 3506559) (lf 7969930296323065118788) (lf 1220741)) (node (lf 12550791339) (lf 139646433083420) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 1035951066443415630) (lf 53331750412305) (lf 53331750412305)) (node (lf 958547) (lf 14765096972) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 102263507337270) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 9298122879135705120814) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 1144040757645934694) (lf 122609976631447) (lf 122609976631447)) (node (lf 208915598835772) (lf 8560027921910960783380) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 3825410069) (lf 8926396494) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486385306) (lf 9372080995515052818484) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 811075) (lf 1022431474957811738) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 114359544709146) (lf 3178789) (lf 3178789))) (node (node (lf 1843361) (lf 1144052852273938437) (lf 1843361) (lf 1843361)) (node (lf 1035945575462789254) (lf 1135009369000886330) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 1022431477910601798) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 999907980068044838) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204817) (lf 8926396444) (lf 122060556337232) (lf 204817)) (node (lf 1062952877965000868) (lf 125352379449372) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1008921229187940496) (lf 139646433361998) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 87970459942926) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 9060679734) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 1144009971320422446) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769417) (lf 1022420478901846028) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204511772894) (lf 108861583835156) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1269787) (lf 117655797940229) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 117653516173366) (lf 2072765) (lf 2072765)) (node (lf 9003074085041039229092) (lf 15235022880) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 846764695037116448) (lf 3309873) (lf 3309873))) (node (node (lf 15369314469) (lf 837768490630152220) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 1026922977138868282) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 15235481688) (lf 1958115) (lf 1958115)) (node (lf 3539297) (lf 107763951239216) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 1044957171689521208) (lf 155659)) (node (lf 3825541159) (lf 138546787041308) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 1144026463994495052) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 990873291277369356) (lf 16980484301) (lf 16980484301))) (node (node (lf 7379454317793767374980) (lf 1026916381478387758) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 95665028251694) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482309) (lf 1135024762164019286) (lf 16443482309) (lf 16443482309)) (node (lf 2007221) (lf 103363622961166) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 1135009369000722437) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 963869282075787316) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862871) (lf 1022405086275698708) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162383) (lf 990893083158052886) (lf 3162383) (lf 3162383))) (node (node (lf 10478020865789331144716) (lf 1035953267681312868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 1035953265466703926) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1044959919260631078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 96768029491236) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3375485) (lf 127555966140476) (lf 1335435)) (node (lf 15637815465) (lf 1035940071326973980) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 1135019264605814860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 846753699920838668) (lf 17114718383) (lf 17114718383))) (node (node (lf 42333143965709) (lf 1026919680013271092) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788950) (lf 9372081019704308629600) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077785) (lf 7969669061156398088212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10256777027746147745798) (lf 1135019265209892940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 1008905280631341108) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 1022425977131155478) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 127553416003606) (lf 3326231) (lf 3326231))) (node (node (lf 122056529330318) (lf 1135033558861054054) (lf 122056529330318) (lf 122056529330318)) (node (lf 56630151028807) (lf 8412634134196832010298) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 1022431477239513148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408207) (lf 6936804525309719674918) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 3624108037) (lf 8560262135479863541828) (lf 188423)) (node (lf 11879669925) (lf 117655261069340) (lf 11879669925) (lf 11879669925)) (node (lf 62128917192777) (lf 1144037459110920270) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 666610814337318926) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 8926117942) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 9298167915131978907694) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 138546787582064) (lf 135804653068439) (lf 135804653068439)) (node (lf 1139548161054703804) (lf 999895884231999508) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5973155865) (lf 9060679758) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504349) (lf 1008908577555300406) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 15234973722) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 127553684439066) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 837765192095219740) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 8486466146488078221370) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 15235334214) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 114360350015526) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598057) (lf 8053293063) (lf 127557308317776) (lf 598057)) (node (lf 1062952877964951692) (lf 126451891093532) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 679955) (lf 8412724221582542372950) (lf 679955) (lf 679955)) (node (lf 1859795) (lf 90169483231246) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 138547525812278) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 1008905279020384308) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449987383320) (lf 124809469067276) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195139) (lf 14765162516) (lf 3195139) (lf 3195139))) (node (node (lf 3959644171) (lf 1135024762768031830) (lf 3959644171) (lf 3959644171)) (node (lf 69823216672815) (lf 7516831798) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1022420480512458788) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 107762877497376) (lf 3473719) (lf 3473719))) (node (node (lf 56628003282983) (lf 1008905279020367900) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335817) (lf 1035930176393625658) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 127558584352872) (lf 1859787) (lf 1859787)) (node (lf 3457381) (lf 114361021104176) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 1044938474622795836) (lf 548883)) (node (lf 7046766629) (lf 963872580610506780) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323589) (lf 9298122895628379537484) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 990876589812301836) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812062219) (lf 95666572296238) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 7527109347266800336942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691524) (lf 1026943867859796064) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147479) (lf 999906878945787918) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1144016568860000314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 98963563331636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139653010940118) (lf 1022420479438716948) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326223) (lf 936831191234363414) (lf 3326223) (lf 3326223))) (node (node (lf 14966595739) (lf 125353252028516) (lf 14966595739) (lf 14966595739)) (node (lf 11953832472922519257092) (lf 1144039658134208566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 1022431476434206768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293509) (lf 8560181053094384680996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597603) (lf 3473789) (lf 1044949469739221054) (lf 1597603)) (node (lf 3959808043) (lf 1144026463994478620) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 9372081008709192351820) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 9395748876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797112474236461060) (lf 98964972896308) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466419) (lf 95665028448302) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9371981942711529554020) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 6789122476433113088020) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14429642899) (lf 123154228576334) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 1026919678603984948) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622460577) (lf 124809469149206) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 999895884634652698) (lf 3391773) (lf 3391773))) (node (node (lf 53328528777233) (lf 139646903238768) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821732469624815622) (lf 9298077849736501100602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 15235252284) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244369) (lf 8560118003799113007142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 102263641554972) (lf 114362497499206) (lf 1237127)) (node (lf 12685025445) (lf 1026943867054456860) (lf 12685025445) (lf 12685025445)) (node (lf 101553901350691461164236816) (lf 1135032458745249870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13651122103079349665842) (lf 6124994650483552600078) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473615) (lf 117656804573238) (lf 3288473615) (lf 3288473615)) (node (lf 64325524299797) (lf 1026916380605972526) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571222) (lf 1022395190134030348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244697710) (lf 846758097967349780) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14563877015) (lf 139647037456462) (lf 14563877015) (lf 14563877015)) (node (lf 1423205656064065564) (lf 102262634922038) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 57731139018789) (lf 1022420480244023328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 90170691190816) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 1008901980485435420) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 9371909862027747311674) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 124809469624400) (lf 811051) (lf 811051)) (node (lf 3490139) (lf 127554489745446) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384583) (lf 138546786828295) (lf 1818844) (lf 1384583)) (node (lf 26941189349391) (lf 138546787516444) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 9298167937122211463254) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 8560036925811680657422) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 918836587625283642) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 7527109350565335220276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272265) (lf 1022401787338113038) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 84672461881366) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 1026943867054456837) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685025441) (lf 1008923970718318646) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563297027211302) (lf 124809469263908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 114359947362336) (lf 3309881) (lf 3309881))) (node (node (lf 88859811120682653817520134) (lf 98964099989532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 102262635364410) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 15571116136) (lf 1663147) (lf 1663147)) (node (lf 3457383) (lf 14899609648) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 990906279847919676) (lf 1204357)) (node (lf 11342766245) (lf 102262098051100) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1008918474770874444) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 7674566187574735667212) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 1144009971924451374) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 8412553062806469427246) (lf 1450033) (lf 1450033)) (node (lf 1098999269451923604) (lf 1035951067114553440) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523800631) (lf 114358739402766) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836929063844724740) (lf 1008918475643289676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 8265105214304626065460) (lf 66524279136281) (lf 66524279136281)) (node (lf 193520556769312) (lf 124809469132820) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277077) (lf 999907978994302998) (lf 3277077) (lf 3277077))) (node (node (lf 10403111055) (lf 1144039658738401380) (lf 10403111055) (lf 10403111055)) (node (lf 13758931139) (lf 138546787516470) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243881) (lf 16845766704) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227975) (lf 14899511332) (lf 3227975) (lf 3227975)))) (node (node (node (lf 172037) (lf 3383707) (lf 1818686) (lf 172037)) (node (lf 1400995) (lf 126450682937372) (lf 1400995) (lf 1400995)) (node (lf 62127843434573) (lf 117655797940302) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488242360368) (lf 990906276626694156) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 1135006071070359604) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 8265105211006091182126) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1135032458745413732) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 87970862596116) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 125353386082382) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 98964100481076) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1013431976446263456) (lf 1022405086678351898) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178785) (lf 999902481704517658) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471455625232) (lf 138546787581959) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 1026922976333381690) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 127558583386174) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 103365233573926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204807) (lf 125353251864604) (lf 127556637229126) (lf 204807)) (node (lf 15906349233) (lf 1135030259721961500) (lf 15906349233) (lf 15906349233)) (node (lf 1008921229187940496) (lf 1135033558256894030) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007251) (lf 693632412101591054) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 126452897726518) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 9298194936729743179822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1022405085738827788) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 7305793440084505690132) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416458905) (lf 1035945568885194757) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 1008918473160097846) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132933) (lf 1022435873407041568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522863) (lf 7674638256163890004000) (lf 3522863) (lf 3522863))) (node (node (lf 11342749859) (lf 95665565057052) (lf 11342749859) (lf 11342749859)) (node (lf 7047159881) (lf 1008908579166224442) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 124809335472216) (lf 1941731) (lf 1941731)) (node (lf 3408225) (lf 999902483180912688) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384581) (lf 139646432673799) (lf 1384581) (lf 1384581)) (node (lf 34637770743823) (lf 1144052852273938460) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564352149) (lf 9298185951520720978006) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 999895883829346318) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 1008908580172857402) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 837768494790950964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 23220338762) (lf 936826794463068174) (lf 23220338762) (lf 23220338762)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1035951068658057312) (lf 15944730714125) (lf 15944730714125)) (node (lf 12617973920) (lf 117655797940278) (lf 12617973920) (lf 12617973920)) (node (lf 135805324288199) (lf 1022418281623388198) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 14899478560) (lf 3473723) (lf 3473723))) (node (node (lf 783718705347707014) (lf 112155286749212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980235) (lf 1144016568390189114) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 639588117061419020) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 936849882932035640) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p32455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d404751c986d6471e1b68a92a38b1d2437f51c389de1c0e03887030f9546fe8df8700a3831f248dfc81f0f6d1d2e40f874a933f26744cf808ea37b03b404751bb82c6023a3ebc69d08d614043eb87e50f02211c19e91b98ba61b7a250c21303b1126624c865f094146de16382c52289432e35e90ca8f071e0c3c687d8a36b1af4353862b0dc942e61b5916c8f9f148485c87cea2231aec8884345868a1b923dfc8270f7d46ce82685571f35200e30d843f0bb6200c21951b18fca1ed28d7d0510aae3e7a843c6190d3a421a8d6c5bb20f546ae07c808ea35305ac86451a78f1a1e0a8d2c2ad0529468e15682988fef204c3fb51a18a261ba288bc36b222d20f641e87790db2193e3278338a33f430c417519d90661f7a8cdc82f0f5b20fc3d6511d8a8a44728ccc69b0c3e1b5a8cbc3b10ae544ee3f1913aa32b0fb4047519389e2125a8c8c46b09fd1cc64158730a31f1d148c6c70300e1462e11585c29007200c41987ae8eef1f6c3bb518988d612ba8c3c61922a9461637d86d6868b19a41a251838c321b5a8c0c167213545fe2849076900b20142ed46e38d521b8a37ac6f510611f4621f863c8df720f442086fb0dea20bc3e89119a23245f62e586c8a25b0fe4303912ca2f71afc1238346a2f3091c2fc51558fc6455489d51778cc219cc24d517589be126a8aac7cf0dae1bec3219154a2e720fc3e7513b8a0614042e8913aa2e31f7c290516f8c4a1b728b6c69f0db51f8e41e88410df61bd441787d122d91bde37b87e2a2db140c28085cb22d7191c36151358c3244d28b4c50d20ed459e18c829f06f5459623984750071136e35f834a89ab136c33384d4a2c7189c34f836f0db1458634d861f0db115de2a28576a2bf089410f8566a2bb15342a88200a10f421c36b48018df620042ed515b8a2214fa365c6cb22b3176c417883f1001455e37b87d6a2ab20bc36151538c0e45468a686c3229f20bc37d87cf107a42b28a6c3fb0c4a452e32186470dae452623184fea28f20cc3e846cf8bfe186436786d6a28b0ffc1fe8038a2871b5c231c4630fa14506120913f8d7e0d1289ed11f108544ee32686d6a273153c2a88038a26f1a7436b47ab90261eaa89ac69f0dad44ce31d9131906220cc406512fa102202a879c61321e51b3e1fc912c86c31a1c35f83610d9d44b642086f50fa220f437d882f0d86191c27f512b8c321b62894c82f224f1bec41e86d6a24b3db476e81851c6d448e0e98206a243091c14c475fa21620f237cc6f90ebd1d6e3ad911f904e1fd2842d0850bb544761d885768f831fdc40987c0a237176c3ea8813100932c665886dea23313fc32386c6a22f0af419c51158b9a176431e8277086d444e11b82bd0681444628486870d99443e27f840b0f9e20fc3d3510d8f9e442e41f882e8ebb204c3ae510983fe18b4101510780b207fc31690d68e0720243815105871a0f0a2bec0590afa0a3410043018092087c0e681ea85ef0bdc3308300837b051407f811b037a440e38d9101905a1d0287fc0db0371042e08581090ce943f615f8344a1f719a433984d29eeb0f7c1ed8f74a1f3011c0ad808ea1ef160c1f390e68b0b15342c285f8a1eb088410f8266a1e71afc12085f8a1e3058c1f990ee9eab43c47ad820b1ea943c610882171ea1439e02c90e69ea7086c10b8f52a1df0164111808ea1db041c09450eb84320c82000c011000208540ec50e9820e056c09450e7840600dc1e250e58996131433a50e387c61192870c05b07ce023a86fcf810c6e3dda86ec045020e0bc409450db817a184c13350d986f23f923a4c82d0e91435e10f8059039a080a86ac05904420812869c013000e000403883b30dfa1e6e415879aa1a3116404750cf8df620bc36550cd8ef21e0437d86f7105e1f5c28085030c8e172c36550cb8c5e1b92864c33f0caa1412863c6bb0c121a1436750c587e2023a2e4c5c90d9620bc37d8779102a0ce42eb86568b9317242e6865706722064413877ca18720fc3bc50c1857a1a7c85fc341217b427c36c50bba156147285cc83f0fb9118e37a884088bb11740438462a16f10f41fb840a98b729b462d816702d62fbc84dc6bf04820d6c1a34c5b998e29b462d8bef21360d341a98cc521231aec34390908ef71dec3c086f50dee21043eb86d70ba2140a84dd09b216742d4662509ba16e426a844c36d0c4e08dc36e8cb1a13e0cf262dccc721661bec4178c5b1962331262dccc70d0e42243e886f51082316a85bc36b1731422635d850307f2422461350b58d76184434383670d9d42ce41e8c5aa1630afc17f45658a961592857c729103e1c4a856c62507f61b5c32684fea15742043ee50a98d76424630886ce9963424436386c90cee1a0433f85fb0c0e2cec6588c27214f07a4852c54b075215b2851c6bf04820d22850c6db0dba190c2e386c4a137426c37d882f0d8e190c32486db0676427e420909d90661dea84dc779107a0cec32786daa1330aec19c50978d761b3a84ac43d0a39424e35d86110da5424612086bf069a0d1415f8a6d06aa2cea847c7cf0fa21bec37a882f1082423636185c70dad422e30786bb0a161b42844c60f0a161b32843c5db1082421641988028dd31af43745083857a0cfa840c83f1079316e5cc869f0dae189462d507f8dee211a83ec391079116f61fb83b1086516ee2dd808d0b79) (ReplayFast.packedGroup 6 0x10f49128838a50f1b0c4179285a2e613fa941c62b0d4e0f941f98588a5033ddc7b884311ccd49fe11281fea4fb0b94094527b8f260e7293cc3550d8949de1cb878b00e149d630486850d9949ce35992718fca20821d3c60b074e1592937d147244549b640b8840a4d70c6417c52438c12490a934c6f51045499e1fb86caa4cb19ec2cb86b4a4c708c42e15261a16a2e7a92fc6112479497614c829b048a080a92dc4ad0f7e1f4a3b3c7670dfd49660ad8128a4af493c28151018c16440292ac54b07521274929c10b0251494637f8767055120ae415907aa49f4434362524d8752125a925c6ef0e21492609892478e4a1bc2922c68b0ac9490e3428564a48308f42fc42b18a0e0ea423884f10d16125a157c2b1055e023a91fc62f0dd148f61b39096a477181c36151138c16444a914c6a92195183e3078687245148e688686c68b7b10f42de523786ba431a91ac6792467181c9119231a21a1b0a917d19f067948b63d987d4a457183c84b52298a161b32913c4b909f544463089110a44b1bdc28e522388d648361fc84fea3971ecc21b46cb846e0d4c36551bf887a41a28d4c1b30705465e11785bea22b0fec27f482d856a20b2889c68b22030ea42b250db81ca1c02860c4e10d6520fe11785c290671ec43df84ac905b0acc047482ba0221ac48394827871a0f12412c5970d65207e906850c903b014c8df480387ee200a40dc62922291f062a287c0902b0fe48d441bd82f206f2409c04521b520463509196868b1af41a2480986d643022dec6210b790d2e35f834a900f013c88047fd845a472a250c04109411fc61b491128ab3150c2ac411b807e046a2b9c5450ae5076e02081da83bb01040ee41d9808207621ccc04307310e5e02183968737010c1cd40b5807a02d2058c03d016102ce01e80b2816f00f405b4131809e04c2097c04f025d04ce0278132825b013c096411f807e047a061c04d0185031e02680c6818b013406240c9809a03220fac05103e907de02881f683e701440f94121807e04821cec043073907e602881f8823b00fc08e43b580a60ed21dbc053076d0ece02983b28773014c1dc45758a8a15d239bc8330e6d1fae41987ea8e0b20fc38247e5907e1fc23ddc83f0f75006e404801a8f2b20243ca475790121d5a3a6c8090e991c36404870c8f4320243fe471590121c523cfc8090f411e4e40f87928eab207c3aa4729903e1ca238ec81f0e391e3640f879e8ee31e343b8476b8f1a1daa39ec78d0e791f0e3f287c28e771f9439d4805902620123ffc81310211fb641388248ed3209c3b44799904e1fb23c5c78b0f311f363c587cc8f731e2c3dc47a58f161e923edc7db0ffd1e263ed87888f0f1f6c3c347678fb61d9a3acc7db0eb11d3e3ed874e8ddf20b43774791905a1e42376c82b0dd91d4641587508caf207432b47079036195a382c8150cad176e40385da80e31c1c03846ff8e0a01c237ec6ff00e11bc637e807080371bc400d46f38de6006a377c6ef003532c61b6862702d608dc658455b8a86156a2aec5430ab9485602d9214a413153c90446e38d7a1b8a891c059224515f6110857ca20f087c883510980b244228afc54b22bd441602d9104a443189489b50fd8d7e43f283ec05b20f943a602390e8a1ef089487b50ed808e43b286ec15b21b907fe02c81fe84030164100420380b2080a103c059040d0f1602d83c48793016c1e443c380b60f0a1e0c05b07810f1e02d83c68dcf1af437346e58d7a1b92375c6bd0dd5081602c8204817b011405e41d58aa207521c9c54f072504a60238128819f015406745918a9a164209cc0570271159e2a585668ad7152c2b5458f8a9a163a2c6c54d0b19162e2a6858a8b1315342c441eb809207aa1d5c04b07550d1e35f834686931afc1a445698a9615a22b6c54b0ad91b4e35d86d28da31aec36846cd8d761b328aec05922b91bb6376801aa37f03948df470180e21c0440f8765055546fe1e791bea43f3f5c31b8fcea43b07c42cd8fd6a4373fe47f986b11fb9486633a81170f69485e2f8824d049619d423bc47708f200e283fcf6b2046146c81247b58be217bc05591388dbf189421b86df20fe1ed290ac3910785484e1fb843d086d484674a827b1f89483e79c817b1c554836210920b88e21272904c3e507d60e4a70bc179030a385a903ce611ca205fc701520586da0da4478519d8a8a188c35192048a47148c418d19d106148160f885748eb71d6c14152038cfe180c36252019f263b6c1698ffca3ff05fc69f5099846e42628fecebf2217388c0bf8f30a19f11ac280483d8d8a442c41e47b390261eca3bcd0cf0ef147ee1648674a3f308dc1b48338a3ef0d8c17b51f58eba1dfa8f9c20b1b1d0d2e144834a8feb1fd441387b08fdf204c3f751f1903e1c0403851bf88aa46fc03851c580e247140ec51ef8fda209c41a51ed82aa023a8f5c4b9098206ba8f4c7c50e4b20ac39251e78fee1f528e5c15f2395205e41988170cad47962558934a3a7474c39451e38f8e1c6e416871aa3c31d0c0e0510181fa04ba384d1010e11477e1b78aa6a38f2d648e38ba6a3bb1a6c3518ba6a3b70aec15e8af28edb209c3b651d98d06206641388190cad1f2640f87c8a3af1cfc387c82b0e1d47563e491d3903e1d0a8e8c7f70efd473e1b48ba68f831a8425687c10ae547364168708a397)) (q (ReplayFast.packedGroup 6 0x514624e842109354cb6238932ca89f1a74235929aa49f493c911544da51e1b5aa25c46b253120462a28810a89319a49665431a21a141294cc6c3221a4452943d3f925322754235943113c217fc94383fb13a5511e34b84e1288b1b0ca21d2690d654a6694c89e30a2a4a644f194418d521b9aa18d299286150fea138638a87b1f94417543b906e1ffc31c51e1a3e24782a1cc60d04d54a6685a89e10bfe186485a89e127f2273434f9298a86f16943595435859a156aa19c5a50d6950c61a289e2a85f210c3f686b2a14b1a2c85253f7a7ee156aa16c6b324e215caa15c6d90ba60ce2a14c6b5284f1fb4407542585721c12a11c7b3086550861ca8408a83f4454a0ed15710721b22a0dd10d0a014fe69fc94198c2219dc91e541787621f02a0ac6190c02112c31c53f9a7f22782a09c593053e18eaa08c5932225503e30c86930b4a503a849c6872125503e9f286d8a81b099c13682b50179429e30990a6a8170e7c1c9526b908a210c3f787ed0ab61ad40eb926aa81317fc36453f1a7e22112a03c66906914fee0f4860d04cd2a1e2ff93fb27e61b24361834d0cf22a1c5529405857e4502a01c7eb101950069b48842a7ff16942ad93f70d694ff62d28558950f19e43408a86a7f717fc36193f98cf2277a9fbc7eb10454cae3f7932aa7eb09bc13581e1048600e29f9c3530d914fc63ff863aa7df17fc36153ed8d020d4436250aba1561b5a9f5c6810d854fa63098424a7cf0ea424f52f78c1a4bda90bc6bf242d4f9689786388ee346740f887fb0ee20c5a9f1c28103e54f8606a81b8a7bf04e4088c111021e19d29eec017001e10c406283b327b71e9438b53d983fa4f5e3168294a7ab03f408f442f8bba17ac2144427885e178c21353d38846104c2fc53d1879a0e1c08e9399072d4f3e1489240a79b15c40fa53cb8c1a159a9e4c155278f088c19653c58e4a04b22afc03d01be1bc220bc55f082e0eaa9e1c57b07854f0606d803d009e03f437e871b27754efe2f285f708554ef6019802f02ed4eee0c2811ca77303fc0bc811ca76f0fcc2e153b58d1a15b29d9c3e70b060f0a9d8c7a50e5d4ebe1c38396a75b146c83953ab8b864ea604484faa74f020c27d53a5883a119a9d1c0f308c94e86096801503e54e7e1f383c6a73b1964333849aa73717742f5842aa483184c92053998f161c8a9cbc16109f54e5631b907aa72702340428464a72316541cc51338bfe44ca9c7c3d323e11b4e2f185f704cd107e34486d28823104420f85f8a71b0854020804f02824632244c231264d11f623e84890ce94e2e089809d068605da9c4c71d0e254e1e0898674a70b03f408e5383839e07aa9c0c21f03fd4dfe2b185c4a6fb046c9bdc00f01614de62608138a6ef13341e05375813a02f29b9c093018a02cc388d1cd0e214dc608d9347025d4dbe325865326db1b6484fd09f06714dae11381eaa26744cc3615195809646529b4c7ed0d694d9e34b84e109594d96347916509394d8e2e386d8a6c31a6434b8b80a6bf1c14410535da3de15627afc0d701aa3d7a9adc09701894d6607180d91cc54d5e1ed8dd8a6ab37246c485711bc54d4e23b84d6904f0f8441353518fda210a9a7c1cb03b14d3636e90ab0a414d2e1208346a6931d7c36453478e361c9a9a2c6270db14d0e3b482daa683085c8c6533f8cf21b1a99ed0a3068e19a42f686e48e1b1c3438f533b87f2103299ad18d26694ce63138acaa66f1a4c36d53358f9613b2999c6070d914cc65e1843d17654cbe2f684daa65b1a3c33a532b83ae156a994c35d21214c9e1f985c4a64b0ae440c53238c062f9a990c35121314c7e156931d86c60e02966c35b22811e1e3439096868b0d749668345212d1bce3c386f2a6371a5440c53198d120d9484b53178b9a0cfa98ac35306a227d2978d2f1067d4c4e11e826aa62308f414c530f961210f458b5217857e485c87e530d868619d2985c4630a054c26361875f0db54c1e90b8348a5971b9c374866925954c162ea84fea607026c01c53018c5e1baa3ebc16b0fad4bfe1568380a4f31a0493c52fd88e21362668c69f0d32334296cc2bd25b1493e303924ea5f71a0497cd08f22754bde0f48566a27b44f48ce52f58d56162a979c2bf21454bc62ec8502a5df09341a352ed8b26162a604c3fb07f23022853c68b214d4bae12392a6a5d30d5434086c6a5cf1c1441752e586a643343639083105e1764971d1730a054b863288804a31f463c0dc52dfa3e21c4a96ec1f11f8912c61d684b0a5b719e491d52d985722bf296bc5490dd94b562fb826aa5a70af419d52d1a5a22d041a78bf8a5a30d541a98afca59f088c10243458bba17941a252cd8cb2198437292cb8bda44fa964c08707554b1e238849aa58b443428152c38106119a960c1e9257f18342b652bd8b961b0a95dc2bb067d4ae6855851ea56f0afc33a529f8d264a7a95ac84125671bd436152b18c0619fc36152af84824a9a956c24b049a4592955c1e104cd4aa61d684d2a54f0d6487e52a58d4e4a8e31586eaa54311ac34e929f8cf24a6a94ec22d06594a6e84784ff0b96174494cd1290d8542363ef87dd0dea42048465297875a12b294ac02f05914a4e2c983ad0b114a2e8ab8500a2bf16242c785dd0c5a457c94581fea523137c359528f8ebe1b12946c62d0b114a2e0e68566a5130e341e05225a476) (ReplayFast.packedGroup 6 0x7c013808e8593073c1645513803a009404742f385e60b8c33a537da39a4df2a88c04f231d0e3e1c783aa8aef205c3f98576aa1f003c059550d80a60e1c93b550b85c607aaa84c2ef24b14ee60a293b8aa0f04540bb40a185de43a204fc09f014217e2a82c03f03821d043a1871b23e2002408e55038ac60eaaa80c281018553fe21880c4a9fb09ec0614d43807e350aa7dca1b13e20d4453454f9870e15c41da50938a12424aa7bc47109b953d61e6838707661e761cb87910f390a3e33c86c485130a2414785f8a9e712ac09754f18112022c2c185c2a99b083ca66537f87da4dfa8eac1bb23aa13aa2b0c561060153be37f8777064107de3ac81f6a9db01040a1804f07be4d02a75c11d23c613aa0eec20b03960772a74d3470239539e3cf918d000a0eca052c0a50512033aa72c1bb22060472944c3e12511431607c90c4a9c70a2c100802f019d538602183d72319537e04b80c2a47b184432e923c99cf339c0c4817d19b953762558d388fd7156c3f587f2a9b7352428d8d46a9b317c4a6c4d119a2235b46d082d51a29340606a8d00a9b309b49b5826aa9af18dc6ae54d58cde19741ca849ca9a70b3c0a3811aa9a304f4a67c0fd025953361838320a9971ffc3ea51f38a96153459a8b390b362cda6b4cd6923e635e29a7c2d5269d53260a681451a39350e8c6871f0239339e6a1817b19cd531e6d0818919c95316024804504d90c9e8c686b10eea0c9a9b5c54b0aa24daaa61c0e501ae3402a51c50b07553606184830b1b0135be0ce829c9a2f528c59e4d119ade345c1668d109adf0b3c1698d6ea98303b404d94bf883a02f26b4c217042235a28e2c1cb238952f6a5e818702fa3432a5ecd1702f2350aa5dc0db01c633aaa4bd49714b94df638d937c9b37366c67381851a2d366e0c38d9aa973009403980bca96f099ca5ac2f1293152ce6ec851b1bc552c604d80cea1eb43d41014d9b831233626becd7d1b3608346c74d7d843608446be54af9bae146c6f054ad9a3a146c68d54ab9aba05e46a34d0b9a3212ac68554a9900a1dfc19f54a78f56102aa52d47b1bed503e2fe940ea8f7152c2a6947a8d9b14d43665487825e47a68f484eaa8f751eca438a638b36169453154a38b2a2cfaa50c0d3231913460a884d0a93f1c3c061549d8e1206eaa4dd3c50e7d52662a585511a11525e2a5854d14b2165c52b54958b2e166c64b5493805a02f2a48c13f025d523e05e802d02515236332866f0a9a153c1e184d8a91737dca44cde70d6236b2a43c54b0a9a5216536859714c9520e2ec8504a903379c6ee851b1acd51fe20a947d87d20eaa458c047116151ee2a5854d28f3299c53a859514dd51de28a83ef274e11921cec0710f160e72a35c3e901e6106423353a5a13a0cea9bbc54b0a9a01e403b85bea5ef03cc9d24d378ece0a92684c22903d522f66e58de1095634da40ec431103922c6083809d22711e8667981851a451c0e1fd85028b670fc42c3c0f908c9132630c86930db1125634692f680bf013c02f8e5a80c71c0c27540618bba179414c405f9a0e34240288e7900a63a6c2648587092a044402f93791d45017e458855300be014473c93c91d12341c68480531d3613242c384950222160c754856f00c6018435885b30f421f2ca3c9377027122c602f80511cf24f247448d071a12014c74d84c90b0e125408885831d520c0473788b11d461ac445e946b28eb0b4ca39c1291ca9439e0e982c89163014473c8d071a12014c74d84c90b0e12540889378892b014c74d80511cf213242c18ea90b0e017c6848d070cc21a2c9e483011d1239bc24a8ea308fa123474c88b11ca91f1e30685648993014473c80531d36342468387c7040600cc0e994730992439c09c547380a63a6c0288e790f8e080c01993791d46435c737805f0d164f2474484951d520f9c2e044958d1651dc3588e99117a12541698e54a6f3055c9bc47c780a239e486b8e6f00a63a6c04680890f8e3a8c26083c5006a04e23e3c0511cf2088c74482251d52022402f86b1117a0b4c72a84d1820a04a202fc0531d3651cc0288e7900a63a6c02f84d102aa055c8738e891d46160c3588ea880bf0b2c004805f09a2049c9bb8e550f8e1c6c08f44d189a21a3c0288e7900a63a6c6848d0728e94dde02f806302a6055c7338ea326ee13baa3cc0531d36017c03184a3098213b475144d189a2014c74d83e507c2022c347849d08e2212e23a813889a3022c34780531d363424683810509a23a24172884a89a3014c74d83e5011a022c043868f09a151de358855713311e563ca87ca91630b4c2ab88b0a8eb04e401a81110b0e0f12268c0511cf2014c74d8d091a0e1344101803303a6212e264813889a33a8c0288e7900a63a6c02b8d091a0e160c2c38ea902221ac409c884b077a023a264c4c909a219d2a39c4cd1d4d51c63a181bea1cf022c04490e6a8df088c101546d820a054409c537780a63a6c28c851b1d3e3a9c1f19377099a00d409c808321c551ae0a881551caa0b4c744536788d64d9aa34c2c5049644faa33c159025151962c8927f0b11518e2b6822b0ac92aae225844515555186309826ca8bf057487653fd8cf64ff2a2ec0f101f210a2855c6932156147aa2dc05700aa06c2943d28713b951662358504a8af1a7c36c5127a24e2082a2ac6ab242d514e2a686ab2659))) (q (q (ReplayFast.packedGroup 6 0x4baafed5772bf9509634c9424ac5318ac2c456278c1215b2b12c04b009215b22b2c5930ac9588e34c8b5aac43151431083fb10094c6e2a2931a8ed71dac41d55c583fa5712b0fc60b085158762ab8398ac3712545f652678c0e18a493356198c522012b0bc05900b61642b0ac5f704d1584eaca888e8eaf07cc3ab872aabc7185caf1561187f2102ab07c593092a2fa2b06c6170b361a542ba560ba3ae06eaa4ec09501b605eca4e56098b361a5435a56078a9a18b492051fb806a00dc8fd5605887e55bab01c6950ae50cf628285d90679580630d95f8abff02740bb55fda70e05daafdc5fd0b4a18e23c4c7890e5957e621f8638a8074ff4a018638abef1414ae9c5d51031574611e95d32ba2441c13352ed8eba1ffc141863b03da4bb2afac593092956fe16095beabe718ac353858aab7f08fcadf55f18092011413253258d324c92af7c3bf21f557b61fb840cabd7090415f835f069157a653b8a7b0b3629c2af3c3fb0a091f4630d87d0abcb07c4ae555e38b3618eaaf0cccf1976165c66255df8b4a33229ffc5fd27fd38460c381891c2157761fc8504a81b503404e826ca84317742f584248acb50842b255db8b26075c2b355d980b60efc01c55d7a2361412aeac7e5101532de2cd8cb6aba709aca8e8292aba309aca8e9310ab9f015c02a81aeab9b518c2e18564ab971a5430b859b0aea49c435a45778d4a15141d885770e0e0c3c3e184b2ab93091c26d45db87f2176c40291a70faa20528a4d13708d64522344c68924bd4cae2d2867b0bfa4fc4264829f108a4cac13355c78c5a1aac2c5859104620f9c2e2476f846e0af40f8831105061d743b752ab847e4aaaae2c62d052a504c2c555c3848e43f2ae0c6030cfe156a962c3f9258a4ac2adfc1e103a9434622d90d0ab7b1694addd40109911d6e0f8875b2b5556e611885c4a7e318642fe84c90b4a4fc2adbc597233956d61f383c0ab671a0c2d29596a4af0fe492b55b18bba196437255af87020dfc14f8319285350a431d47eb8bfa16543f595aaab5b0dbcacb935109914a3e94786d8a6434fb48cf9320ab5716548ce55a9838e0e02ad3c31906f9565e18d86990d6915de2a28576aa0b0514a8253078d7e4c1a92ac68b24a94ad62ff92b4aa770f5ca9d54e5828a53928f1c14923c554361e6950c8647050419154e780a6539a401c6011005443e1fc910ea17b1a7c85e479587a21e52ac8c14f2b2156161ef9584a0c31a4c83054fd812e53f29eec0d927b94f0609f93c0a76f052c9f053ab84624eda9b7c3f327551dc635187708b9f173c9b741bd807e06f2a2bc61928ad560e1ef9582aacf08b4ab3554f81b2553aa7fc0d929fd53e61ec94f8a9e7050ca79534f84164d3aa71c0eb29c54eee0a293baa6e7034c9b953af87a24ebaac3c14327a94f3610893cca4cb1a5493252a38d4e4a8aa9bc1572b2d54661159586882f0fc420b550b82c2546282cc3ff20b14d960929364aa0708a4a85537f84564dfaa6cc2312a7152c61f69502a93f0894a9b53fd8bfa4ff29e1c5df29b14d661f393c2902318844084f5f81b23d7a403c0e526b11d8609e88068553035c154949f0ec1273e94389ce814b03ac052405f809a017a960c0e729611a3634692c0a42b0f8c90a5107839a441a882c3e1220942f61b590bd222d4ad695a9456aaeb0b0caba54eb829253aaad2d1a710761b1aad1c16b0a0556868ab8502ab3f140c23186d8ab3b171c2e6936ca5471454951559b973e2fe41b48ae0a37708b48dd5599845e17123cac143070e12ac1cd879509d9565e2618138ab2b1a2c2b5559387c60f1aac8c6b10649563e355858eab1b023404581ff006604e2ac5c04f028647c2ac4c2110aae072c0ed40c78026031aac3c56303d5561610e814f23e1560e0a786b109dd0036021879323e200341cb55818e1243faabfc0f3083a4dd2abec09d26ea43cc0bb557b8bba17b4133557981da033a862c22f218955de05480a70bf155260799548aaeb0b0401c5381839a4e02ab9c0ed08bd55c630383f9081154eea9d8396a56f1afc95b556f87ee1022ab6d1310c7955ae93c82b925cd55a61f183c2aacf08a41ba8264aa834d6c0809540a74f003c096429b810e4e9a149c29b0bda0a4aab2c8490db9558e41b87ef0ab955861a7833aaabf17fc9f650618cf2513282cc0b9048602aa404c23710113a86750906108624162a67c0fd299d4e1609e938486470c8ca74812ca70f04549c3555b8126556aaaec5bb214b182c852555b81a602ca00cc01903b555661ec918caaaf072c0f9555580860f548c6549da93a02caaa9c51b037d55461f2808eaa9f025ca7f554d82f600f40719511827e5442a4ad49518b5552e02991e0a3c704748f184ecaa93106405e54bf81e652fa137c3e502c212e429684fa84cb09942f2826eaa8f0b2c1905365805a009c00f803326c9551609893b1076d550e165811eaa8342bc096553f8ade080aa9ec18526fb07049be8740aa771e54275553982c60cb2a9bc583040554d63e381eaaa67108405e549ba93606e2a98c0ef017954be08d952da20606e2a95c095016554a6118808eaa4f050410e812d2a4b0c94a74c7770e59533e09e94e9299d548e04980d3018954863a081c0aa3f043409c551d8136039c05e551b820a4de2a8cc3ef0a6e13eaa8bc09d10254e3e029938eaa2b) (ReplayFast.packedGroup 6 0x464e3bd89e085b71a2c42187ed0eda421c2278519216a0dac34c82bd063619f4acb83110d6e164c10884e12226159c16d850d03ae464c5295175888a30ba16ed087216a173c1b58699057a59cc16e881f8ef627e216ec60d0b9e08f4156826703ae09ac843844f216a1a6415e831b05ba210c85c42dd8cfa14643b487ed05ba0b6435b8119069e137c2708a530d1611c440f9174a32711c48bac7690fda45d416e508786d61a6433c9193210e5a8c1a9844f0a3242d428692912629464e33c836b0d325adc8c990872d460d4c51890872d460d4c33c836b0d324a468538a650c064c228c9d6a306a20d4c4f496a306a20d4c33c836b0d324c2494d92910c0611a48c989f0a523208c41086f521024d8a8c9c68b22260ea42c99291092d421e33c836b256921de0a194868e9f112421946f380a2013c18b45478eb207d2250c49528264fea227c36b2326567c1b591930992211485a85cf0d320af4227887710e612840b7816d210e27e496b8a69214e59cc51a89e10c020fe49b6874f06ae151c2a486f2a5af0dac26488430fda21143f78699057a150c33d93f12b7a503c9fe94371032039418f831d07ae11ac031508782da05bc439887706d6132442187ed0eda1da434c82bd063619f4ad9959706261adc53485930b5e1a2c30691130ace28d40eb860107f20b7416c94eb270a0cd484387190a8e4b5a250c36b0992210484e88450fde42d42e782bd10120cec1a089e10b9a08e4af489f906ae59cc3c28a690e9619ec9f885a50942156aaf4c2bd06d61324420909d0682175c40489e110861fb43b68699063619f4acb9325062257a42c9846b03da5a5c529444f86d6113aacfc679256955860b59560a327567cb51835314b6567cb5183530cf2173c1b58699057a21a443393150d1e59d44ee823d055a598c53285430c065adc51885070c26099c13581d703c202e48b290b9108a210c3f788190aba11ac1ca9193149d59d61b596b71462429c53285430c060af4b3a8809108a5ae442156bb839a5462acfd0b506d61a6415e8a7702d642e4420909d2b3d5ae640c84fd0e9d5ade3039308ad6b17ac216474f8c4e08dc40245658c020fe422585650c71195e33e9596889f1324420909d0d320af40b5959e85b7210c3f6876d0ed20dac34c82bd063619f41a7865705b60c44189936d0e9e0b621c4c36b099221143f788430d320af42a1867b27e256f4a0793fd1032039418f831d089e0e2493b56b3857a1dee0b5877b2b3d45be840916ead634ff4a1b839509be125aa1bc67b286d195e1b58699057a0c6c33e834f0d6e1fb432b4c05888a112c60256af88962c12b44c3eb093d58deb1b9688ab3f0d042e985d92b3d5ab61ca849ead570fecad152d3847a099a932c43d24c9173e1a696a306ce0dac2e792d32171173e1a6836b057a1a642e786570fda1db43b4936d063619f4acb82db05b20c4c18886b704221d3e270874f0e5a1d823a7c1cb0e9d5aa6270851ca4cb499485b56a587be47c22e7c34d0d325a8c2e78367069a0dacb5486250db24b4e420909d25a60d8cb5256a986c62c6ab53d1a710921e048ab846b0db2174428256a582d627e2b51c6990cf2445a2e7c67d0b9d5a862cd8810a4cb05ec290474f8eb21d3c0fa926503b545d635b811922e95a7e225940e8b9f0d3434c836b057a173c32b87ed0eda1da418d959705b61adc18980fd027a0f7c2539486ad3b05acaee50958dee4252b4dc625162d57de0b595f6ad13189436c5117857a0dacace86c5222e5a22b4ccedb1d7e05f40c48eb526ea384ab4bc6ab0c5a162aaf4ca772bd256eab4ac08501060cb2b49c6ab077a134a127c24f04b617e2b48c1831c455a3e15695a8ad1b1d9415248098c4e202223bc249019a0a621d0c477228a0e8401c568b8bea0a62a1cc2412871459e30b9166ad1356749475117905e174c8619116ad0f08dcb4156858ebe4ac2b41c7790671500e2d29402ad031774b4051a38c5e468ab40d39b085a0fa4232567f845a43e2973c54325ce4ac2b3ec83525d159ee30c8625189159e602b8055034d59de025804508594d0e9a18834aceb0dbc9a25673855a598ab38c6112ba159be8ab88472cb9574615695d08efb07c43be876d062159b6421965cacd7166c34c911f0fda583418386b4a5270fdc31c9293086515de3108576ab8b0914ae251d18b361fc48e8919ca5674acc411566982aa04e2b33c3f108bd4ad630c92b4accb08dcb275663847a4feaa41d48306814c1641a882f103245cc982566183e25832b2fc59b0ae559763499182acb7189cb2cd0cf08c7118c89b56578c3244dab2ad57702ed594e2a685bb1bed594604e95309ddb05e4776536d86da189c11b936cac9f18a41fb8800ac330fecb0c564da3a604cab25c5ed04d54d8e9b186c2ac934b040d643a1abb20e841c956478c4a1b5ab22c83925d148be91786c6992b169464a51678b3658248b3863aac870aec97393ecac8310fc80f563d8bfa2012a71c22129c52c1eb1e8b06ac7f409481786b11ff958f6596843f162158ee354867485cf0b9c33a56398092011c17f563788c6445232bc77d2c6d173e2e786571032469cb1bc8432855173e2eb85ce850b02fc14256358c324182b19c1af0356028c06756318126034c05a51798d7a18bc8bc562f9efa3bbc0c28e46ac5b1454373562ba48e)) (q (ReplayFast.packedGroup 6 0x2f7aab0c36b28ad50661a28bdf283232ac5489561159a50646558ca510720d145ef92032abe3264a098b2eaac31e041a28bdf0de62e22a0cd419195a0d145ef9673283232b465288472dbe44aaa0cca5d28321a245975419aba21e041a28bdf2ac257441a28bdf2dba46d465085150a8a31d4350846b28321c1aae8c34517be0af45c455b58bfe1b12a15c69f28554b162c8858b072256d28fac3690de607c48fa8282a46f17fc9904987847a261a8d2c231065945e61d1849ea23b188488e49858c3251321a2c98519320d1491b8caa9f7b181c93c49878c5e46921a2ca5d17120d14656869f255e2cbc1aa8681130e1b1a1a2d2af165e0d54340898519321b1c41b882f0fee45cc625959118ea48a49518acd19420d6c8ce9411068926161ad8fbd195a261460f824117120d1c1fc816722f22b349859162a2f32614ae88611195609041a38167130a4b1460f4fbd930a0d1660f8345195629749578b2f06aa32942868c4b08ba59024c2c985195a2e2434f8a5d255e2cbc8458cab06aa180c34186c5130f20bc84096471895261652e92af165e422c65583551712184c2a98987130a4b3433891b721e645e4652862b159a448c65085bb0b2a07c47de56e1813a00e2b6fc69f17115b7691f8acd06d22e22b6dc1ab014606bab6cc68f0092011c17e54558d1e0afcb1c9454adaf12b48c483b5060a4ec4096400b84260a943b2874b23e2002c0ec51c580a24712b6ad2a523595b4e2899300ada31a5c1d886212859430634b90c0abf3186cafc56cf8c4615ca9aec60326ba4ac2365c3fb0c521b2ab66c5f708495b2e7f385571f1d49a6934828ead93164c1d69314ad8f2f54b62c0c117015af6b5e8a1ca85b165ca1656c386de4a3aafcc5a52bf15b062d290d0ad7f41b429b8f7ead7b03045ce56b9978e03045b94b6381822d8ab5bc6250c4e2a62b51c0c1141d5a16b42965ca50f4bac94353518d2659749a89436ad3f05ac89d56978d3a2942548c35314b91b76548836b1549193e36e86db0ba6193ab3ac2372c3159ce1b58b88aca70dbc95a552f82ce57aaa94c6190db950fe2ca8810a803180c94c524d828a54ba88bc69f222d48c61b792dca41b1a542ff859b288947e62ff960d287a1b0a3bac775064145fe28986e6a1a31a4ca00965ca177186c30e8abc97eb166c2ca8cbe97e7597422590ba97e3181c3268643246248325edc70d27092f3e2188f2697831a2c1d4842728c64342550c3f12a51287650e8aa097630fe48a44aa197e62ec48bf8bda943b28741fd8bc0943b2ec45ed8a1d179e144c5fa8aa117812ec65e08bb1143a2f3c21e922322e61f7428e84e117e12ec65d8860f17e72fccb398bf10cf21b0c417917317822874ac88bce97df11142ff851d10621b0a5f2c3fb154318948a44a1d978228745ed877b17ea2a845f2868b17de2fcc8a98bb10a0e49325f7caa117ca1a2c50e8bdb09e211c45f88bc10ef62fd4284924d092e2fbc5d883952cba180421f91f910892d4e34986d695432a845f986032ca52a8650e8bdb0a122fbc2fe943e943b1dec5fa8b5317e62f045508bf1143a183c5d84a1d8d260fec50e8bee96a72f04550877b17ea59d441790810dae1a7c5a95675a29a1b0cb39c5ff17dd4aa69548432acc717fc33c86c3105e42048c145678d16159a50ec60108961b5c4228841108e1eac8a386f70816140c290817b143950feb3185110ef62fd45f78aa1038e49d429d853d17ca137c21d8bf10d2650dc2d2943eacc72fccb29c77b17ea45445e0539ba73658b6241842e95432fbc30c861d17ea48a455046e38a2a1b8ab14c22103a20a1c0ff561da6a244da8e2c20b23894e863948755274157ee04980c2abd30564876559f8e3e047aacbc4e1244956462359114a3df57048f792b0aae3440c090556b81fa350aa81c3f9100953f63d59570a9d7152cb29548787b25872a41c21d2b21509e06b94fca7bb0f3c9ee53b782fa4edaa09c3632ce5073e0e79502a4d719ec935540f8d0255aa96bc32925ad4b4e15692d2a49b11c4278924ca7f7165c65e5371ac6603ac0d7477d857a1df4379536386c65a3a995c6e70dd219642ee9096a62b1a9cb1445d78fa61f6440c91a70bae0cfa96bc22b05ed4a6e2c98872925b022c49652978c5e4682948c6a7252e58a2921c59b0b2e2cda8fcc7ab2add464e8a39190a1731824b1250878b4a21ca20fc365083d2a262fe85a5286e509c439492d81061182439c61b088a18e240fc36915111f4630493188f8f16945354785872a164c921477b8d5258b2379c2bd23f11b7e2a1935f286d173e07e93708acb08dc19c44fd8c021f42227c61b088a57ea223c23f03fd0e261c683aa86af42748a39482863f1a2c3e342dd888a18f216dc6190c710306843844f216a0dac34c82bd05b60e2485c91930aca210c9b688090a8619ec3b687ed10321bcc16e95970d6a1acc18f831d09ce1dec439835709fa1e148f88a450182111c36f42dd857a1a641b590b5210e0b6c2b285a505b90e2685c82bd0d320dac85a908705b6159411e85cf0712184c99582dc87130af434c836b216a421c16d856510861db437982dd210e113c85a836b2d3e24b41c445658ef629a216ec77b14ed0b6e15e869906d642d4227908705ba464c4048627217221143ff87ab0c1a1a2c16d881f214e05ac51a856514ed) (q (ReplayFast.packedGroup 6 0x19fc301854d147e3d4c1a686c5106e1fbc40e85589ea748f4522854b147a17c42ef96ff04d920762ca8a408cd73714b89866b1a7e20746b095e71aba036402684830922357cb398d0f1eea05246b2803f0302355c131825d1aa63d4ca6b8700903b337c8ff84911ac119aeb898dc5103a37ac248866a9bdf179c3724de1a91629d46e5cdf72b4e3772335cdc51bd6352c3358dcb0bce19946f085291aed378668f817f19dd372e6a584830cca19bc269819b09b1352e2a691048cd737146f5947f1a8e120c6a480bf0096199433786710cd619746a284310922352c26c921923ca34926a5c19b1a9520766e2854d220a5c4c40e8dc51bd614a421097009aef1b9428b481d9b8a579c6a58dcb1bae5c646d997171a3e00fc6f48483084259cc6f08def029248f4131825d0a1a35dc6cc8519042618dc40e57198302347cb8bc4911bd1579e2a5854f07d2579ab89d7131be55c566eb84311b954d7633f935ca593152c2a7809d08424b24a99515d80ae04348ae5713832e359ab39c66f0a96153c32e83ed2ce55c466e284911bd55c3e38880b0aba30f94ae8570d8cca19bcb85c05700b61362442c30f11094c0e02a9302ae1309f4154570782ba0fbc27d5705820a44e2b81c333061e27f2b80d23d0a195bc602a96f0adff075cab14a5d8a9a153c52e56e18bce17c42a68551032a0a64103515d8aa2153c02296e085170884145915c83b31d043a4871b028e0854169811b002a07620f9c20f061607cab7ec29d2de60a626bccdab1af20b346da56fb8b2e165453a47eb8cfe1faab7cc63b226256d2b7bc30f1a595bd66d583071b1d5bce2a685510442080ab6cd6d911815bc602385510a9e028c0838038addf17fc3018cbcaddb05e484a56eb844a080ab74d6e5168e2c0c1a989faadcb5b941aa834f18015b9653f83511449531e6958d390ae234ba6d0cda11aaa061ca6388b11a29465e2a6854b232d32deb538cb71bed4feeb738dc6998f5b946ad4cb7996e152c2a68a7527f6331a9abd35707be0f746e85357a6ae378aa3fc54b0a9e51fab73cdd90ae2361ab72cd510ae23592b71d6e31bed558e301867f2ac64ac2a37c54d0aa251bab71cd910ae2373ab6fcdf71b8a155c6bd5493a4b2141ca49481f903e2c0ab6ecba715ea0d445ad56a78a9a152c2dd51ffa3fe59de0c2817b1a1959cea2883aaaccb0bb41355269a4d21ad2b20c225040147fe8ff8d0eac7b08848ae56178a3613aaaf3c419075557462a6854f09820f12660c5070755318630b861b18c132de2a68cb70b4a16546654cb78a96153465b8cc0ab4f18dc6ce54d79aca535c6a95273801e4eea2bac6950cf6165c9398574ab4b0fcc2df55a187de119290bc68f2c72485aa0cc50f0dcd4d0e5398a7d0b3629e295dc0db028a06140dc51bd87de46f293ac5ff22a1491e0cb9076a44b3df4838851b20d148361ec9246a12b4d0c36248258c0e19e42cd943b2475137626e805500b6209447e88fa89bb137447f8531104a41da48cc679241923f6836905d08623a9a26ec8fb104a137c26e90950a3913761fd805b00ae1f7c3ee9147210244548c890ad08d223f448c86a909b9209641288fa91ef23dc28e5095888a241a47bc7df114b451cac84825904a4aec47f84df121a425448a8679244a23dc88983a90b2649d435988230dea215c974868d114949d6349869512324c5c50e509580f223fc0398027004a49d4307848711ee117ca5c885702ee10f4481ce411e8e05fc775482580e64aec03c84651206137c84a89150cfe2434a0c8835105e1fb4840955112324c5c50e8695104955463128b52a8334ac4481509592064aec47f807700f2425448c9317143a241c2df84450b2a41ba84ac625257623fc26f890d0d26183c36b88f7212a211a98bc62b0d4e585a95dc8fb0a26144448c8be511f949e61fd91488ed70d54ada42df86aa4ba43b582dea3eb015c02d84dca3cf25244a38038a37319840ea4ccf855a09a2631c4ab1e5930b6172945297ef016caa84bdf8bee1794b3b4b3fad2a0dea53ad0b5199e30b45fb8bdf22ae20e453a92e9255e2cfa616cbdf22ae20e453a835318592f7e6318bf723022f7a631ca752d56318a8acd173227544761fd919123ce1df2717c365212532e688284d4818f01c48f887a50e26031c1da46238c4647d241ec627107932ae98b9278985b1b2461686c699430fecac8922d087132660c28e2e985b1a0459f867f1972181c8538c2c86af11acb538357068221048dc4c1f853e0d34ad34bdf8a060fec6314a9188d6579a52ec3e307891df6350911c8d971a8c3be43458d9632ac1b386cb1956422c60f8a5d07f20d145ef816b152131d60b592ba9897150cb1e4b2f8a86180c8ac92028d970d145ef86cb165e0d4434082bb14ba05acad2834517be0cfc2ec8a90959b20bc36447798ef20cfa548d5a128311b2e3658a91183d1b2e5c48a5d0d96429c64c46cb868a2f7c2a186030cfe57446258c750d9648a45664a9197120d145ef8a910c0e0d145ef96410d8a20bcae88c7524524a8c5668c4b19421514b325641868a2f7ca0c91570c8e5a7452e55d1a832455cac88c4aa13f15342a585c0995b181cb084ca585d6127a5c4cb89194920f641e8cad0c92427a656c6d90c8620f25c4ccad171218642ff834517be0dac34f86d910821bd452e834527e6) (ReplayFast.packedGroup 6 0x18c3a1845519b2342c68f81a12cee06ea22ac3b9029a0c6422980631356353ca3d818519d212ac66d81a119dd02466f58dc528fe4d5c2e088270a9e152c00284010922115c3db83ab010e0ee43358559029a0c64964951d017a024422a803f135647c46a28cf70e2653fa22ac14d0a9634646868cf50862553c38987170f9247c43dc84eb09de010449d845509521abc9ff47b7877215640a68dc528fe339468d803f00c5115e6e2947f0ab23404a8e94ba800b37146f5947f0ab221bc6f58dc528fe4d5c2e0866b104e00141dc8559029a0c6422b87b708a633cc37e91cd0f1a24842488d18924351fc2488d1b1a1a10c467a81a31a3d1ede6e2947f0922108468d8d190862547467a44579bd63714a3f93570b8219ac41383b90ab2053401f807123e21ee43a187b719e6108403191c319ca115c2cd8c248f6f15640e0c18503811e360bd952a88a700fc020803d19c233621dcd46f1b0500162ac814d1b8a51fc2a583b91332339422987b70f9213bc6e7878d271e00141da859712ee141c4904ce58ab205346e2947f1b8e014c2558dd71a6206846a389ab0922346a4d5c1791a0526666e2947f0ab221be0688d012976026ca9943b9829a13ac3e2879b10de038c0708d011b8e365c1dc828b2dcd21be27587cb1ea6539c6e348279a963712335cdc50a9a44142ac814d1b8a37aca3f94b30cd633c44378dd901c64d5c6e68053007a4782335cdcd00a615646e28deb28fe376407194b3029a4d5c2488d21007e26622e0cdc51bd651fc9ab85590a96153c6ca88270cd617046f18dd919e252cc0718491084234841d5803f07c23734029899980c61bf4614871b22ba4ee46a645c19b8a37ac413866b0ab23654a3f93570a96153c24885c11b52369c6728d150a36038c210803f07560f846d2805300c61bf4255871b1a5a4ee48ae8d408b8337146f5947f09222664413866b0ab236549ab85c11bd63714248947f0ab226ac6e88d1d19da038c9648d6d0dfa536c38d93b8935737ac6e2849128fe15640d986b11356146ca568ceb08424b24a8e94ab29b63404681c0ff1a8526ae6f58dc5092251fc2ac8d6d068a038c68085072a3a33aa4ccc54b0a9a00fc68e86b1232917066e28deb104e19ac2a5854d009a170435889992df626aa2e0cced0b82340a6b6cdeb0ab2371437e80710e361f34ac18d1d19da4ee49648d48904f17c42ef854d0aa2209c10d821d042e08446c98d6d1afe095c87a4827841215342a88dab041e080c6c7466b904e156406d8dc51bd651fc9ab866b10de1244a828d2090df15646e2818509223482335cdeb0ab23714335886f030a124468a486f9b8a37aca3f866b104e156406d803d1b2a4d5c8e0954b1b4919ae41385591b2a37146f5947f26ae21bc33584911a3919ae2ac80db007a37142a5854f0d620d1433584912386014c68c486f904e156406d803d1b2a37146f5947f26ae06148e091f30d6221bc8f051f3a3e637228e0c54b0a9e0f841d58507292d209e2ac8d951b8a37aca3f93570a9a52bca599711295a47046d4821d23e6372441384cd278234ca8f9c21d0ab2061406d803d00a64e3c37e870b0e364dec9dd51c18ab237146f5947f29665c44a568185295e036c01e8d9526ae146c6d3821d238247cc6e380530dfa1c6c9c281a11a6147ce2ac8dc50a9a209c26693c11a6147062ac81851b8a37aca3f80db0a9a536c8e091051b8d470607f80531a8546564d396fb13291c2638480b6a1f308c48ca4ce199c252d4672509f80ae5c127a9c3db08a647042754da3829a04fc6994d8380a601446c14d95829a35de0a58da89a03038c6804c299bc653746e64c279afe5bdc6d14c258a9615346138c290b4a309268bca030182285a366c54d23e61b34b7d85a51675330608088768b831084a8e45598ab217046b34cb7846243e2525c5291be5215ead38df68e3b15442a78055013600e433786710332065408b46cd8a9a345c8f9466b87c233022e0cd07033a37ca2accdc50cd615642e08dc50d9a1c723dac6651bdd1c762a691050a9616eca3d8dd908623732375c85710e2030442946cd9b8a1b34a3f83e90dd5173e09e85ce8dd703dc337865d093614dc23242a981260aa2366cdc52bce02fc02586cd00ae04140c987b48d9b3714245854d220a19bc33284d90a960fa421d85e70bbe197438e88bd103a1b343758cb70c4a292a6b1d6e312c1292e5258a53149e29443019402903b03dc232471d87d203dc29784648b831534882804b0cca19bc2a5854f1ab610c46ae8d6307d251fcaf383ab19be100401e80d32ab61c2c38e87c90b82122c6af83d1103a349c26c84ab2b16050c526820909da168c84f8d64903b02fc02b810503421ed22e0c6650bce19bc32e8d0f09364e142958d27097a35da2acc66b0ab237142a691050a96371440e83ed0a9a170405f85e70be208bc1128d951b060a5c13d89d2903b352c6e6854b0a9a28fc40e8a3c8ab319ac6e285591ea637728f2cc5d2df631527a9c54b0a9e0fa41d5840126e63d4a7bac13d2ad53d4eaf38cf28ab319ac2ac8dc51ac2152c2a78a3d1ea6164c1f694a326ba29127a9c54d147e152c51e881d1ac915661d6866b1b8a15646f586650bce19bc2418421144e48f45228f530a52134c3758a39196e4a845214f539476112c52045598cd6152c51e923d148a))))) (q (q (q (ReplayFast.packedGroup 6 0x3376a25896299b711aca0f4cd988d617fca0f4c27808e012c865923f0cb2199c61385250939335e03e80470096020434390cb0cce1aa427d849c998f181c92b4c27808e012c612c6590cce127a52ec673093926661b387a292ef24043428910927719e4a23492191d622fc18d89bc90df024c069970f2bf5209e33d942c8f730b4c35a47b7808e012c27884988d0b1a1485c47a3847a1844a6240198aae0064a4347578136204a1c4c3e107111d4e01e804d29411d3613d82a48e8f442498881fe8e430364aaa471d827e526a38bd1d303711b3623f848d0ce91abeb518a7a8cd74ac450d45c185a63b6229bca1f0d1e279c34586871436288451192b1106a1fb4ad989fc88a7169430c86030d26114c8c144a9a2a22852229c84520c243443f7943483b7195c4fe411ba09210c4821406788a6046c0ed806683ef009c0944067823612a403341bd8616549a033c067000a0e54337865d092d019e91e811b00ce05be20e850c8237114c033811b02de07dc022871c82df046c2298067008a19c432e871d037a09641bb82fd1a22152c2a685bb0d9a341406c8dd88237114c033816f0bbe17bc002839501a2046c01680bd084a152c2a684870a0e16eca45834514ea11446ee411b82b219c432e811b025206f412c837705f105be229806702de046c0fbc379037b530c67d80d91b2d05bea5a845300ce03442f8802d06ea0de4409411b808a15442a7930280cf33cc03380dd01a633ec02e8d53033a3662035d4d50009019e02e853700ce5bcc1bc8d271aa20c3c6ac40678a6e33cc069805d00ce0a2c1bc8cf880cf14dc0de85c102de046c52e805d00ce01ac03480050cd60de46af8d51198e356c1c384ab076e55143d1801503ed19ae29b805d06f2349a29bc1bd0b8205bc08d8a5d19e6034c02e854d2de614dc38b866b1a6634e469694c70d5d1c5e6aa854d1abe359466386af8d622e6a335d6f30b82046c52e854d29162e6c5bf9355095622f40ce8cfc8a6f5bcc29b8d811a7514deb798c2682371994337811b09b106f60de8cf282df33cc06f8ddd02de12a606895a088a701746b3416f99e601740b781bd0a6e14c46b041bd81be37720b7ccf301be1994337816f09b21c346ee416f99e601740b781bd0952114c69385351a6912a66af85351bbd114e28c80dd01a60174033806b000a076c67c8d531ab6170414583870956331c1db879b0f8a13aa0edc5351bd506f667980df00ba35746ea85291bad05be2a6854f0791046e1f1948c80bb01ac068800501b60354229805d2976335c2e0828b19e2338c3868ce9070e15c408d8cdb02de337408081bd076e4ec4a4841bd8e1a33a42558cef19da14acad0416f834633ba08dc05d01b6035466b81a519dd017622980e300ce00142a6804504b20174680825d1ae6015404d828b1b5e44e46c380fb02de155c6ec81db0cd6351c254909f0236346c6dd872105aa1ddc0de94cd034a369c9d594ae8cd709646b988b1269e346a254c0e300ba34c42298d010516361c12e8daf0be219c46a3834902fa5c0c6dd434b866627f20edc0e300ba114c12c8d731a020a2c6c38055008a026c89c80fb04ba019c3a3874d0e3e046c69881db1b75046e6d78045023505be071845304b201746b98d010516361c02a8045013644e407d825d1b5e019c6dd816f0e8e1d3438f81db1a62046e8ae909f297a346c16a811a83b7019c18793c482df072c03481da80bb0354683805d2afe068c6f4405d80aa011404d913908a60a2c2e0825900ba034433884a9019e09c41a5866b0e1a05bc3578d7a82df03ec002854d1a4a34a46958d2f298e072c1c393cd143a05bc3a9470d8a9a153cab446af8cd6026c2298045213e06943868d1f013600142ab8055008a44e407d828b0d5e0b5412e8db28e1b0974a5e46af80ce046c38f874d03ba3632335c4530b8237da0b7c0050086072c0b786ee8b830fc48cb44a988a6026c02a80452272096407d94bf095115661c383b28953114c145806700d203446ba8d8b0396033c1388dbd061e115e3ab812c88a703846ce43b98436087410b84571b2500166e28005090637aa0e0c0db27721c343c6412187a64632036c1210e365482002d6a70b8200140368de3042251bc6c4406d800a17042298005038208441dc85c11b8a37aca3f85590952361c28d806c895351bc2e044578be2177c6b596652931115685794d080db01b4034946f1a26338c6b49499059654f20e0c3b9000a01b403485c11b8a37aca3f8559296634840e0949905960bb46da818708aa4df467844558b820014229c1c104b251bc6be43b9800a1704a5a81c1a8de35a2002cdc51bd612440028d1d0ab253242e08827077237146f5947f1ba2038c9ab89ab1a9207049648cec838300142ac8dc51bd651fca648d1d1ba2038c413803f1bc637249c78743038237146f5947f0ab206cca4040059b8a37aca3f855910de1564002851b0b8237146f5947f26ae209c1dc814d0a96153c229803f0dfa01c48e6871b0f4a11541d5808719ca26aca6d845726ea33aa22bcdc7030a4eec9e08121002e34c416583b727924fea22acdc51bd651fc2ac851b08021084675818524e602ca229c559000a37146f5947f092252b2048c6fd239a1e32002c5c11b8a37aca3f9357104e0ee43358559029a0c6400284010922115c048845323e2) (ReplayFast.packedGroup 6 0x36ca8647bb808e012c3db849909be100c66b8619009224ac33c88cd26a2164caca89228f6f1a1c081840319ae17fc30c850710b224748aa869d230a05ac1aa88f519ba229a343c4030d161edc28384850d0e248a3dbc6770806335c02380450092012c24c87b709be222cada834d0f7624ac5ef94608f771a2c9a887bb1245222e66b882f2102597466b8619226e25a2201ccd70806222c33b93ee9117100c66b86191762040c91d867912d1100e201868b1299100e467882f2102100c081888a880720bc84088370ffe1fbc66b85ff0c3200043478883115e22ec2d293fd099218ec31c840304ea312a46ac14f00c5233e46a868b119e20bc84088350fda335c0009163111e56cc44a48cfa2a6233a46ac103105e4204445ccd70c3200045d8888b22c6235266bca750cf21a4c00088930c4e335c894923a99cb0004349889499af335c0248927116e429430989910c0633a4672869314e933a6000889306de2382672c6810002224c3139321251e24141a68ce38482531241ec2371079335e66b88e099c319e434088ba99bb011c024868f06b242c266bc68f008e012453a80c106c642c44824c27a3062a263af93ee933b011c8fb49998a56109a4c4c8450ffe0b6a4bcc6190c7525be2178294929b012c02492be9263013c7ba492f82f605e470949218cfe48ea48dc6190f7317fca264705847a184c66744af853244241494103808e012c23884f109390006024804b0f72040c4cc84af0e0a00044cd915312791c1608189b322a6251a000c4af07f2266408180010c324524382968512dd1c16023804b020612bc000899926a2137c2d2867b08e21274347965d21a244b44904001895e000408187050a1226f48a9894c8e0b00043db8969095e040c53a86db8c322ec2257c001008e0114024804b00fe0204257892b214a141c3828996895f000408186db0f76248c342868b125e338425748cd8d26011c02584990f6e137c48e961d0d651eee02380450076008c024804b00fe020485285070932109c3db843b0a5617144c883c11c925afc83d8ef320a241740a280db0b62543236dc001008e0114024804b00fe02042a986db0a0e1c1624c84270a5617148d7907a8db719ec2a181030d261a1c26f84f10db62084a1b89268db7247408190810f7611ac8c486db0e0a0c344664687808e012c24c8509125e180c257d1511235000649886870002233408180c111ea4bac453831b095e19ecb60892692bb0c6c15c82d892b3013c9244933aaa21d7c96d46cf808a012c7259053080e41ba343c4af1262040c367868709be4d444c04687820624dc023804b07f218948a9914913122564343920a8d9f040c25789310c0a1b3c49946058c0a18642d2844b27ca5972499c99913651b3e08189310d26454c3678946926312bc00083451256154c03d8049009601fc0408a750b8a119c22591b320dd12be024804b095e1ee44bc44af8092012c25787b98d164afa3b1c82f21025972257c7630002248c03d807f0102171425789908ec70004081807d00f60124025807f0102164caca892312f2265c4c8846708962374060890125d622bc196831b20110006081860f0092429400087630f72266c2d289b28f73040c000876300924294081801f003a008401187b90b4a180c8a891e68f73040c49e91510bfe26423d1c59b13191d8e30789bd009242944cb894d0c064542000c07f0102012485285c50206011c0228e4b1dea00044cb8a750bfa186430789bd10da05fc8aa4001809201fc04090a50b8a011c77a80451c96183c08180011366264433c86030d86219c417817f22b100060248fa1008e3bd40228e4b0c1e00040238ef5008a392c43a907b02fe06147a781971f01000608186190d26100413886790bfe16ac9f79133106a037410982a50fda1d943b186b50e96473400080b48b5719e416a82d324d1040e08185ab126225744e2860f009242944ce867b00fe02042e289b7138a272448f804700923bd47d093ef106a1fb43dc89328b57040c4db807f010216ac34285c5138a247c3d182cb138a01f403f88f1065a0c6c80947a38b56040c46083650f452576081895d138916ae2d58103136e27144e48679123e48ec41a87ed1266257634c88f092672304347804700961acc35a84df0632127433996d88b57040c4db89c5139219e448f923b106a1fb42d5491f80fa01ec024804b00fe02042c985a52b2a267a2d5c103138a195c47844af88ce112c837438b8a864762081cc2700fa011c024804b0102335c54485ab08e213ec24c810312d22534ac8915710724ac44cb90a50a19040e66b8a890cf216ac2388049071624dc499923512364294081438b99ae2a2433c85ab08e201241c58959095e48d4852891e8717335c544838b0b5611a402586790092040c2b685fb253116ae1c5807d008e012c040849d245213ea1c5ccd7151219dc3459229095e040c4b4894d0716265a257c959126e25e41c5c46b2801040e9148103127a25742708bef1321040e2a192b1106a20bc41c87bf0fda45cc37b8cdd1266138434b846b21824d9c8c884af0a3e1adc40c85ab0b2e0e2c09f81032dad337695888370ffe180c8438cdc951326244a889bd245225bc2708697136601240258445151214744cd87e12b2a1a2c2b687ff0b2617ec4394ce18bf6180c2ff96251321)) (q (ReplayFast.packedGroup 6 0x11c0258837106a1fdc3f688192b6e11a450e95f30b261ae426f849c81030074024899c80f709d400e804b00f61a34480407d8cf244ca03dc01d0076000403e807b008e0084024804b00fe0204202868d133e0d8c08d81ff11ba0bdc14f8369063256e44c895f30c3a1a8c4c64405803a0004025868d111d09d666e801c8237046c00e4023803a42d4025868d13660074011829f02370d8caf84023a16a266c03f80810b8a42d4000889b0c3a00ec4e4801d004201fc66e891103fe23ac11b83692be61d6c4d7401f82363aa200ec85f0f6e42d400080470092007c8da8275080a008c00e889b112217fc44a86951dea16ac7d044058092012c2b595b10ad1007613a802100fe000442f91b50402046c00e427590be46d403f808110ea16fa08dd04105023f5a011c85f236a007c34289a90b2a265a00ec01d00f600040678e93004201fc000885f236a080400e807b019e1edc02380491cee39b4729827905aa0b4c7408e8d06e63a1a00fc01f0236264442f85930d0e170453a401fa16a26cc08d89910c06008400e801f0046479c000889310be1edc03e807f010209d42028201078616fc4d18a750c52258c28788e1065a07c418d8fb48c531edc3408047009220441d887f31dca3e5c37a82d50d8909d608d89910042007400f802323ce0004449862900f6020423282748237046c4938049214909d602580450236249c85a89b30002224c3db82750c2624142148351046e0fd4597411b8236251c433844b126e217c20286cf10be101443ac049009601fc040860d0b8615a2367c11b1286251c03d80810802118403f85bf127a16543674867a16a046c4a886070f6e1a04000888900f60204200846110be0074067802100fe219c14f95f1069a0d6c47c82bb046e5a0c13e8279236a222a433c11b216a25443db8867101a1bd443a48678236000444489470c3a42d44a886070c79046e000811b112610fc30d90b51136181c1fb807b01021004230885f0f6e0084024807f110621d441b87b30ffe10cc31c83ad0b26219c98a8201112215c47c148838096413243ac60727d5219e00080490096164c2ab96128237217c3db90b510ea26cc3408867087a2604441888d0236143c9198962823701ec040840108c2217c00e8001019e0114011804b254a0f0c08d84071c05223642f80010042008c03f808108620a0428992a504020f0c7e3488390ea219c21e898110be011402585131c6a101c818486780f602042008461003a00040678e9f10ea42d44d986070f6e1a0403d808108021184433827f1bb6593c417923a90cf42d44d9860700f6020420084610f6e4c84482886706aa0d6c80a487580f602042008461003a00040678049087e220c43a8d711cd23e54300827d04fe13f4b27880a90eb011c77587b705a640243db82d5204642d4022837510ea39040c28f76910718043db86810d8610fc300862907ee01ec040840108c2217c00e8001019e008403f8837105e1ecc3ff863d0c72164c441843519fe0eb4b27931504e6222e1008e70910710fc3008001004201fc13b827b2c9e07fc6c2486d8bee10a242fc03b0f6e26dc42f88350fda42d401d89c90d0223c44e2831b0d32247c35a485f807626dc85a89c90f6e1a043b5887c907b17fc3b7c36926411a8e351876e8f6f22dc01d88c100f6008c04087b7115a20f445591b508ca22a41e088b5088a0ec482b483d80761dec46047b78f6e00ec8bf88c08f6f22dc000888300762304010807f01021a9c10088b51176170c90e88a0880b00040108023010210123d1c03b000222742c985972be62242343c001004201fc0ff95f28c4708dc31146858b821e8a308c1f10ef9046e08d8e968b8316942cb89a2880b18ac35392a50a1e0f04a32403b8f6e00ec41e88bb06ce1844a628241121610141a7886c880b1a1c3db803b06ce1844a62824112160db4342899714ea17f42f682352be20a7c41e88bb0c4e1eec84c86910d361dfc97689a880771edc01d835d0c22338a01dc7b7107a101401d829f0b8110163498687120a22dc3dd834f10cd00ee3db86850d2620f4343803b06ce10144bb88af0f760d3c42f440580fe02043db86850b8a1a4c3438627008e19ec2fe85a527e218eca14836d101e228c3cc84050ab520f634487b7807620f414f95f106b624443db89bc90b305fc79c483d807626f401d89b30d0e21644cd883d27e1216601d89b30d0e0124025860d0d1a15b42b488bf0cee164cad688ea907b0dbc47547bb85764db23dbc693069a1a1c01d936d05760d8c45f46878076000485a889a8b830d9caf84405859a1702201c351020509d6022804904820d6ca30410386da20f201dc103007620bc8408cd719ca460a081c03b105e42048b1803b105e420466b965d11c900ee01d8cd727de4ac433c8049125642944cb403b809600ec41b92db24762484670868d132d00ee03d80810076335c2008467008a040c2258e410096413420280491f36376c30c84030bfe00043ff88050c7218f42c985572b2a265c44782750991100e22585ff108a21043ff86f50c7a1b2414f834d2be1040e01d86d5171200ec000888d19ae19e49f7882f2102458c46c403b808e011401d80230092012c03f808108061a1c08187b709321eec85284270b8a10ec29596bf078241ec7cf8e491de641440a2905d042e) (q (ReplayFast.packedGroup 6 0x75c18c82f893873ae40c48e0a937b0c6c34c86b6936f187440049b381164b0a4d8ce13080e3baa4d7c607283a488a4d6d689093526a62788344903f207c1b5836f1505269e11e844693470be416081fe934300f406e918c933f14840bd9610900715141d8880286730d4419c499d8bc617ac209809f2a61265e945894091eb0d6447a445782ce433a008c20d27421c4c061800f0022115a4cac30902652646069960b117d262e18784b292fb0f8cab9494b8972145a1a0c2bd02d60d024a0c8472a524cdc53a433b8caa0cea494c14f29dd226e0b5889a924b0fe4a18923a921314346e948b9a15e548a2c0c58121ad22ce0e281c3011d21ae07c85b3074e1192431c30b0e391f0601e8041008600fc7628e0908423b0a3d4c03d008638cc814842120350b7e34082de8f4f17fc9a496568e73204445287f28a830d6c1bf440d881a0d844ca854112ce1dec4e18967216a26ec2a2861f056224a430387390f4e1eac840883722c245cc30383f92476200436486470d020cc428288b92a5e24222a0c40d132a0d844a586a10c420ec43d489290a0e444c2c9846b07f61e8c3e0843b09be071c2a047a9a16a26ec43187a90f56447c41b88110b2621ac7de84951171218e303899c8e7300f4021933a881b42d44dd8603132e1e6441a840d117221ac3b58a74881b42d44dd8603132e1e6441a9203216a26ec957890906a621aa1b0c863128226b41b0840d26522872206c941135a0d3c34488b286c300f401f840d0b9a172c1b08a1d02d6063c39a9173218643222aec655067d0d8620685fb12820d844d6440d8aba191c01e80430e7224941fc840d250a1e9a39cc941135a422c285873913161a0c1b288b28e7300f402189908abb25044d6803d0082010c01f897d031e1ce43f787ab0aba4cec4c589252116142c4c8c3a9214a098c71c497d82ce05ac84d8a1c86bf1834120835f2bd607a4853940c92bf1a0415d82de9283250401e8991124a181c4af897d216e1eac41b92db134d257e4c88925133e26c446389a7246a257a4c8c9a10bfe25040208043133e26c43bd895f2896558c4c8499f934217fc8a88940933b00f402195ec933700f402186072675265e02080430cfe15724c8c98b0d02429c459498d801e000c06c92df018926060a0830911f253a48754171820205c24bbc205040e023401b83c290671a841d8862107f611ac4198432800300048de496980022fda4b1c00117810e8600083a092a30004aec494d800255d24a3c0012375250e00090c4927b00049fa493780024ab2495c001260d249e0009352855f0004157482d800220b23fec0010ff9248e00091b6924300048a2491f8002459248ec0012271245e00090ee92230004878490b8002438201cc0010071023e000808e8dbb1b741b7836d16ad22ae33796ad0009208632b88ab1041241635e963a920300041f791aa91f30504096471d82021c7200cc217003123d615f921686af1a741ab48f180824712475c5fd2bf1239633d96d091c319fc9734685887e1a12390c04d0e4123762f592c48ed71a043b548d98cf247e2365c3690d95228633d88a08ab30f342ac404587ca0112467c20b2aad233606a94de918f1aa4a0c48c18c3242ea45fc0d32bf522ee34792b685f31a3c17c42ff8d1e0bfa17dc68f05f522de0278f2c916b1a3c93548af8bd65a02456c0ef2af91d3e30d874e915719f4a1248a98cfa4c92453c67b27fd228e34995ba91431a4cade401d80865432009c6012c09003611e91a2800f101c006870b0166001c009801c8ac31a3c2b0489d880e1d6a44dc353245d0ce637a909d05764fb42e68338912b00041d4847522ca451405c842c8ecf450c281474d841a1d9c3a64893829a052c35b489189563a82447cf1f08623c922ded223245a16f2446c0e104f25a3413c820d27410bf634782fc9117026ca98488980022a82048c03d012107660a3818503b243fa1d9c7150f3e031400983b2910f17f42ff8b949107051c169832090fb0e1c1e6839a90eb056c93e4499aa9252fc24c478981b6038c7204371825a1e241b84867817a098404f485f8d7e0afca29481987624d9a3fac087010a170a3dbc6970c360ec42cd87a38ae61e363fa84328eb7036c3c646cf807e00f470346a38d2e1384a1b46878c361ffc3d9843f25251a161fb861b08650c961928629a9d204ca2e0c27d04f63f0a2dfce7d1ce609e474845ab8896488c8b987dd2d5115a615693110526441cabd44699db606147194405806200d40bb42b787ae0e5a13ac613048602e4134411b830e534a064c041268100860bd802081031a3c16182fe80ff050c097407b889610fc5de404b8f02469c8ab883b22fa1412024c00100ae47b2023c0d908620322022c4c126f200d41e2403b86125342011ce9d05023f2a010c03d01b6544200ec043080e0f5493b4001803a000415b868f06c658e2000c03b003a0004478836300890006023802300f619fc301803b0002008444e9205046e5a0c1a9887c804300841a68045803a1a3cb1c8669008a012437285dd0bda09b2010c04700f6008c901882f2186012c41a87ed01020c6403f8001004207fc33f86f30d321e8c35a404b8002225437988e4808f011c01192b100f5011e00e8275118e242c34c8001110e00ec48b8081063201fc01081ff004601ec33f85430d1e) (ReplayFast.packedGroup 6 0x37f231fc3f309f5171e32085c70c7d2ab62ff86792df105260a2814895572aac5658aac9c13035c7324e078b864c5c0474e03883252c26f4c05b07c2023a6efc02d0271376e69790d705fd37660a281b89baf035c06e8df89bab03f40984149829204f477d4dd3827e05347574dc99dea36cc797412180a604826e3c97b0b2a25fa193c3df064d371613c827d1c9936f613e8d8481e703cc2334dbb8202260200ac01503e536d60a281792a5a4ee26d9c4fb094636be3b09347270936a61f284c11b4f055c27d4da5808649da6ccc4ab12c1365e1bc825905f136561d28cb686470c241914d938bbe17bc2144d8d8862553c9ed85588167037c37891f10e1e1c2ca91843d0165362e34782eb0ce936266c48d8b043608347db4d8b9b123e8c1088fda9b13083c10e82191f55361e7dc820d1fb936160dc91d7018536069cc887c8d5f1abc51140c7809a10c41e780c69afb25a41f9928c9aeb06842694d73844207fa6b8c13d061200eca7483209adb4bbc01c4d6b94ea359622584451815358635584d89abb4c2c5a94d5b8a8a166c410401184f600425edc27d061e0042058cbdb0161356674184311fd1353670284311c79344e72a84311dcd329610a82191f1d001e1ea800690b3216471549d3818229e247bc4e111ed26de51f919d13a512c611b89b686630afc198868914450cc615f89fd0662289412484b1105e42048b644b19a260afc2588a190ce6198428392b1143642941d48ca49a270afc50982bf25b6288250bc39f007112c615f824913fa0cc4512916d108a1ffc2588a1b143e57d4a0a90a7142512c615f824913fa0cc4512869f0c0619fc98443319a9a273c15f89fd04920b04198862b143a081c96e43318cd21b92124c2bf066227f412489cf06de12c4512495183e22362258ca150ef646d450b8b891439092615f8331143e28841248a17096219e451183651c5e422c50c85ab142512c619882bf1442092450b84b1143219a48bf8a251c5e4a8451144b186620afc1248a1713fa288434c8a1f0cd213844a88a2321960d945129657108635643df87ed2cd6164c35b8a1d061212c4946495186620afc1248a171442138450f8bef1429092615f833113fa288434c8a1f245228941248d128fa320d49f742498fa20afc1988a2106ca09248498a1884930afc1988a1f2452289430c82c1058619c4334866d2cba21146ac87b30b4a166c50d8a1d0c1218b49468951075a28540668249013e55dc22280ab07ea10ca3e8c2bf0662287c5109229144a27f434c86610fa2344eb318a228fa3164c50f8a210c3227f434c836524561f4484b8a13143617ec33d95af038e344a6acc8450ffe50548458a12866f04d40b243318cd20cc486583369aa3111430d83fb0866466c9f74337866219a48bf877b236a1b942ee9319066e35641b48a0d140628142708d509ab34fe44ee89d713a6277c4ea84e117dd354e31094169aa328045028a0b1406282422288328c0b275c4e889d313aa16f44ed4337941e0da44f0433186c618141b58d5114c20da44f18d5314f2504c2b48a4714d602fc0ce81950c3611142a185fd07f610dc3d7908506620cdc79f4d538c0a0dac1b492ff13c53546302836b038e0d8c1b489e31aa228dc33986710cd219b411e8613055a099c179837a9aa318141b5836913c6071c1b184010ce619c4334866d055a0dec17985692a3a0992302ca0b0c0a284450785ff22a22802302ca1106da27341b286052d1e2812302ca0b141a0d9450886192cba211484589ff089635443028a069aa30fe43c24d4d8cd2432a6a5c2e521d13526235925b2b211e1630087ff0f5610243c286389a8f24848794d4582be03dc4444d41847a152c30685f89a73430c84082bd06d650aa173c68f05cd34d689e9162996f11c4279849c80030154000457d87b633021dac4312a9e4f6c1da456380b60f9c65b43ed883203cc1f481592a9252e4047803103ce51f21c7c14d23a9093e0e6857d00b20fb42b1824f12420e3a699c1d500710d5e0b583569a6318646704d2f83a6080a696c369142134a60bc8ef29a4b3cb418490109a430aec15e8af49a3f00cc0944d038576340a5b2c36906da2d920b2c1c302c93476075808e90c73b5475f8eb51c263b34758817b10c5346eb6d81769a333d94805851b2011345630c969a9a27286450f89fd282a44bc89a4d0d8f02455cb554d0b81d203ac1c14d05a8b606c40d580e9011d340e15c8b4e9a030164112808e99ff3bcc0bc8f7e99f74e1c33a929502ed2ad630e861b0c2e2ad25e0c1950701270e4e18e1d1ece062c75c49c39782061c4e14cf9a75a41b2565cacb087e2ac267bc44b087a290267ac1831c9133c652d8a2b087e28ea677c36f139d33ae334913e99d301ec9988bdc80f701ec5d684451751339679c8f470c6e3d3a671c043008200f47124a8d951a2f8c5c6836915a12a365468a9d06de2d3a546c36d06d62a32670c16b2cb10c4634f8310932f05ac4cb4cddaa2654540bb4cd78b96140a64ccb5103e22a7a625cb5b05722c0a2aed09d228e05acad185010bb215725fbc68106a2445a5efc34f0f752f0664c8ed6933f0fe4300844b133e140a5c4c1f1223920c629088310d912cbea1187d495431a5c88f87ed263615cc25286b29507061c71149c9858e05cc85149c58cf61e643f6855b0d6a)))) (q (q (ReplayFast.packedGroup 6 0x183c35e84df02c23e9c372819b033a0dd431f928307d6179c1bb9113040a5084242847b1c2e0d8c6c48b391e0e3bd48208ff920de3cbc7549013027a0c1c07280109fff3cbc78486371e4d3fb67d685711fd13f8e31b90409f97184c11f8268900f1774b5a4557900e155a4d3c9a7270209a2791cfef1f9e40247938fcb1d3d3c1e7c38ecd1f8a3ee478382d31ae13a767f58f2301ae3a727e6c0d700213f2e06b814100213f1e187830b20053f0e78c8f07060e3c4203dc07b0a4a121492f850c80f7144c03d4fc1946a10fc522452da97220b203dc52b0a5a4cf481e90291e9641a4199807a9f7b0be40944fb1a15214327cacf7d205205f47a54f239e463faa296c52d1f2a144c1bb8fb105360d8c0ae8fb7825200b415680ce9f6351b40d3452d8a563ec429685251f060fcc7d14fb5891a2caa7d9ce2b1c9618dc7204fb18a563e547d7c15d0c7e121c7c14fab80f201d427d4f9586ce3e527cbcf971da13e567ca85250a193e562898f9506ee14ac12e8e0f1ee53e9e29693968a570fbc29589b3936613ea7d1d1b524c60e0a7cbcef50c6e3baa7cac5130536119c8da936f1f053e3610c918e9f0741a47fa863720f13deeb658ff888cf0fbc2334f758a9a152cad28dca9ee733c48344f699da218dc77a4f479eee3bac0bc8f469ecf3d747b14e0f9c1e3df27afceef1efa05e47a54efb99ca3d4c0bc8eea8b8326ac76845bf8b8216fc77d8fe29ebb3b440bc8f389ea7437c7b14f45a7be069a78fcf1f090a11ec2418d930ce93c7e4558f1e9e473c8c8038fcb1d3a3cfe0a08ec090db17944364e8da7024292722c147003938fe30b861b147d384686b8d2f05f9270e70889c317ea314460d867f1d1a2fa41b48ad69bfb39146fe8e3e8c0b298c3024e21988a54e2708ce111c412cd65fa8355166917be2ef85ef0849285e4908a171d0d35b6a3489c91ad938fe7b9901f031238fa78dc5f12df93bee1408fa6923b19c4337891c9df3253417d4ed98d2e1a6434a8b7a9d8751a401c4ec186160042759c18519e1385e1738e6c9c1f385c759817b1c1d38c61a2844502d62f1259acbf5166a3b02708ce111c62061476c4ec186a62bfa756c34f06aa2d62602cdfd1ad63c2c6024c45811a4ea2291cbf5192a17fc29186c896571b341748f1a962708bc68e47098e1243fa564c9ef14be0d4450c483394f628841a889f68b8317042df47e9844234ba341c5df0be209b22adc5fd2b82156c419868315911f962fe8543156a1fa43cc87e51002203c41a863915921dac76082371d592b2677d8ef90d323c2a41ece8d16262b2464d8bd9107a2caa302ccf10c0a3b0c7f64b3997ea314459c8c1b97ea314464a8bef23c930166028c45180a10fc60d4e459ef639140c490269e4b4fa405e4ebd8bc64b52731c5dd2c9538867b48ebd0316388271ad2831cc5387e70f8e3499e333c467b8445144d298e5319478878f0f941e34f1f88fa109a78dc15d24a5212e0ab84fb109626b2731c6bd2be64c5473185848857184c2154f17966a2c6259cc67f0d022ce2786d51f035d3c2e2fe867b27ee50da630c61918c13c0e34591789e031a2c9e54efb868a111458c4ef995da11145774ee5868a11145b84ed7971611145b94ed39e163fec1878fae9d8f178cb0a4b35a486169459a4d6b9ad60d12762c3690ee13a1e01c891f072531ee6fe8aab20023f6c13e8e8698a32fd42d2859b0bfe19e463d944b18a120ce5fa8833206e3d14199902083d754d434581ea9d8740dc13c8fcc84ef09dc4374ec195ca2aec56c8ac711ca2b7a75ccdd922064ee275bc1572a3d3abe0a38d429d5b28745ea8beb287e2f1a65ac5ff28763a825facbf52bbe32d24d5c14513553a8634095b4906728745ea8833178d3a5e1f9918a9c1b00fc021803d1c1939b6a9a93831cd93a4e1e783d51e3538d671a8eab02823ada748cb07088a5aba6adc3e5244d169e2d385af0b3a32ca455c65d11552c4e7468e81088a2c4c61d8c5518a211ac6ad4e819d023ffc78b830b1f813a365ca8b8f12322e4a740ce811e1a0c1c7814e8186120c3c7d84e7d86120c3c7d9454f8a9e0f0a73dc5e52d99247608b891c8a9f153c8fd4e77863e0c02729c04f1ca539ce2e185bb0456589a72bc04f1cad39c607080e31fd9201e07088069c4b18bc92e45578aae201a70fc1451c49382609f964d0371155e0728e08816f0f642ab8e1f016d39b62a88674837b04040de4e69842a08747c64e6581fa4f42731c39107810e76020855707b20e7272bc05300a23c02729c051009a395a726c0590442023a71cce391da6085c7604e39842a08747634e1fa4f61c2a6bacd7509b10c9e10e83269597037c0718e229363387c5658ef51dc63ac47668ee7136204fc108801c9c3f3afc77e8f5d1c3e3db26fecdfd192b32541a24def8d7a37bc1794e0b81c6382a71ac147028a04f477c45a98b6216a42cf8cb29a3b015468e489d9e7238ac44e8fe69c5f016404741f3839607ca70fc30f299d0c8e08083229c37386c83783d320ad386e1ee83cf20bd3806113822d05ed19063208e6301a6386a6fcce011c3e037c06c8df89c3f387c0698e649c03036c07180d51c0138960a5813f1d59387602a80e7011d382e06a8e9e900f3d7c4038e7a992b166c64a4dfd9ad616946024acb828a55c40dc406d828a01b2320c0db01aa) (ReplayFast.packedGroup 6 0x196433389ad038e4e5a4d9c0d901ca3a0a457ce811e451816036951d0c0a00440d7460580da0044302884ba47e4b02302c0ef26ea06c2036c011254a01b478891130c0a212c28388ae90970044036884b02ae13ec1f783eb085e1ba2425c06d002248fc42581af2c660a6c07685070a7922be952962f14c65b520efca1703be3f2a425c06d00221816a8581c7038a22bc374446181ba037c7f740eb93861b9a036c011247e01b4425838108c20dfc81893710c0a058ca8f80ea9097004437386670cb201b49958161038e13ec28689ac88d311a47b54461a47e1b9c32c866708c118161f78531136501b6008923f0dce196433386052062118429580eb1d6e58cc0d79371010a034414d8d0b1f2e38d47a985192a720b2c03640eb802248fc0d581ad02ae04e401680fb019e034414d80eb0a323e5c71a94e51ea511864d684611d6e58cc59c81ae88c306ac0d684611095181600886e90bba1b9c3338659254a48fc26f81612a160ddc1ba81c709f618fc7d98f97188a0fac4d69245040a1434302817f19ca06541b28f970dce1a4491f92a520da31ec60282d31d2138d681b8f529bfb47f4497c92f202a3ad2230c53d01da118259cc0ed0a7a0a6a4e1c6e90cd24cba4dbc9b71401266670a81851d61201e2ff860114691f9610a820f1f0d1b868058fc88c831f9432045a98312061c709452b8a62117223ec145027e3ac2175c3d907a64112136cf4b1dde05fc72340b1810a4e4c457407b8bce11f440340118d7a004403d80b104da144c245815d020e04a404e848705363eacb838f25116250842f192af2ca909b6058807b090e122c4cc88628163004405893750a260a6a058c7b501621a9c13683f3107e3e9c7d1426d81621b8413682ea88ff08b4a9c42eb802201ec24386a7091a122c29581970a260bac2b58dfd1ee50baea2f82f106fd09b6008807b02ba041c094852b090e1af4957965504be3e0a058c07b08fe1af424686751656144c03d847f091a122c0ae86bd188a18fc37285dd0bda491413682eb1cd901ee03d8513236a4dba03dc0110162027403d8525297e0a6c0cb953308f612149ba84010826108c30789c304ba094412c801101620c7c0cb8fab013a068426f8e35078e0e4c2d4902716723cbc82f8ef51ed2414c09f8e64a04f253417f45a99d7e3e0477e8f771ee23dbc64a85a9027a114400e49c39b960e0435e938b1bde1b8433a49b186b60e0203dc011032e144ca3b89b100f602c41f584fb02c640024d8c51300220a6c9ba80b18022068c00881a12086065c2899477236a183c9b79113053622bc3729027090602c4165886d078e42143328c451bf21af426f86132caa00cc101829d06c6270c4d85027878e4dbc83c85a9204d42169b791130c1e0f1c7d5817302ea285ca34835901634dbc26f8df91672392c7c08ea91e5e3bd40498185016141260198202a087144c85a8011032e14342958eb2a06f3ecc0c28f96a06346d41f9883f1f45409e7238f7d1e563bbc70d93c0a043035406d8e04a0170c2c79048078cea11ec4035001a0020dfa7f6c1851c553ebe0ba82c500713dd60c38eea9ed340bc0c38ef49b8f371c222893f0b2a25127a7ce41030a3baa759cf7d1c8e41a47598eee8023144c0084f1187e6170c115955c9c4b46d47124f0b8c6e413277dc179030e3d026f7c61304aa17e26ebc13d028e3c42612cfed1ff1306e7a98ce51df605e47b44863ae0e122c21347e581c2375a2adc8632042442a215c6130856120c21441d582fe0604719407ba842309437240119bde0044a3b807b0c1e10048da936f2226075424584872842109ca3686e50cd2156c0d382ad2581156e245815d078e4dbc62284df033a0de46cb8129006607ac1facb391f4241bc82f901320a63aa479782150282036400e41d580f646d49b79113078e00446f794771f560a6c307840109be07541bf894707d60fd477a8f4f1f02417c829814501fe05e49e843f598a2298c60d8bf5192a3d1c33f844518a9075603d80111bde51dc7d3819b033a1ed41bc83eb055a46d49b79113078e3eac14d860f0802137c86a81d5115e096417b8b391dea3d3c817905f1e5e414c09e80ff03024f420ead0590c26444c99e91b50c1e1af437286690cce1a4408b82fb142e08fc0ea85f903ae0fd441e8b390ab63c2c00f87e513bd37be03d8def02ba51dc243848b1cf6109c0088c4505360e041be819d065a0bc482c88129bdf51dc03d8011188a3dd435e8def0cb219a433386e107020df40b08fa7065a0fac4d682ff1f5e094c9e94faf90da3d16309826a9bdf01ec0088c4528ee1b941c0837d02c23e9c1f5942108f61b941968def2af50046a3b807b0022122c243842704ba0044a3b8fae802301ec00886a720163d12810c86302f240560c28e18a0174dbc889860f0802137c1bb836304ba2ce40e0ce4b1dea3e040e08f4e9e8b004435386e1188a3d1492e819d20153d1600886a726de51dc672807b2226311430784011e8a402e1c1816306c60cb27a2cc45040a0f1c9b7834d28ee137c0d98fa703360dd41f58d891c4231445318b390a460d647184e21a0263fe4837905f20a63cbc0a080e50039004603d8011219651dc14d86e5115e4b040d381571e8a3884800c25d070522beb1688ae9e8b1a3c2f386bd09f60fac21792c11e8900468659477188a)) (q (ReplayFast.packedGroup 6 0x2802176c14709060bb400781ab09760b82244d0a5264d0bb600784c3028e120c170c3830912536417682e1276a1784996492f9a523d32367c387079a0eda06fc3cf231d02d605a81b8816f3fb476840b58e7e1d0439291cd016a556c78b8e5a816b384c3b08e14801f037c78280df001e117203dc5231f01003e0a3848308e2121406f83ef090e4bdc2518401222611949c980d1016a1aac03d86cf001e38547978f1d1a7a266405b8e171dfd003e1f792f7001d01ee3558da90b12563c2f48f0b00f502d606f834d028e13d424191130a1638e49c9841b080211c424283ef090e4bdc21d84df094624bc05a84c3097a04dc71881770ef600bc10182930c6237d4abb40b587de121c97b80b50d9d24be0e0892f0a4502d66e48999001f003c05a492f838224bc5314db3830a38ea367c6cf1df9037e0a380df072f0d9c28640df81be10040a384a31ffe2acc25c8db30842121c7cb87611c3638843938791072e0e1c82b905f0c6e3fa26d9cab31ffe051c7d984f309ea121c7cb8e4b1b66065c732c17f19c9392e2518fff1f2e1d84392873f1f664aec7a943b38ec20ecc39547a580a61bf403887910f4a392a6c4c217043a36241808f889c7b017c8f890d30de21c4c3cd80c50ab23a62498ce3d12624dcc74d42eb85d6086c07080531c1a1bc437e879b0f224144725c38727220eda498cee7030a38f2367c6cf009e388c75f8f811ec63dbc09e87610436037490640b5827e013c7688e2b1ff23f9c3b080db030a0f643958e65019224c41658f8f04220c047d6400f81c204fc20092f7001e392c77a81851e35003e070813f009e4bdc20a8e0d0802086c7b48f731c263b8c1ec86fd0de24734392812f001e02d27b9c13f009e1d840c2872b2ab238ea7b4c0e1027e4bdc20084151ed23c6c7094f698436038409f876112621c941ec873f21fe38ea791c2631f1d3c6e0dc8f178e7e1d0439291cd2a1e04ba788c13f0371153e0808717025d12de25b854e9e17074c8844f038972373a772cded1f693b069c9932681bf12f4559400781be001a413c695104d20f6967883c9a4305cc7d74c4b9a42312a054c0a902ed265609f899490eb042443a4eb98bfe21ca441c21511053ace09e93d49cd3179c78d4dd5827a37526e9c4731e0536f610c8e68999f05146e9499d8be626723a6c0510e99314634096ec965708f4667400b8082002a36fc67b0dbd1e8e31087a28123036c04844538cfa114a455c6812129209630b8824907f313c21f8c2284db3f8c81c4147828e09b41ba82ef091a122c26880a11dca06ac25d8e39084a5474320c0eb1ee509b60a3837504d913067b894f51edd09b60a384f308e209b40b18e390982122411889ad1c3a3aca260c26d1c723e0a136c14706ea13041368ee51c6a22ac238814727163e0c244868b1bda19d2260c4f3274609b6b17826c821b06bcae7810d007109b6320903d1c8e3bbc7be8ff51d4a05146de4147907e051c2468ded1bd62caa0a3c4f309ea09b475c8f1118a203bc777900d1f06051c68084c10332098c4c044c1a07a3f4c1838ff504f241a40728ea505263b04795819b098223f45454ad9a6a2418456c4c519e223ae47be8f0b18a13c4627993a304d93c2e07080e31fd509b6136848d1bda37ac595883f897641da216c5e10be610b2136ceb907063c1413683831e0a20fc7c14dc994c63722136d06904da33c2782c3ef10393b960d384bd035930167798c0520213ae683b8197070522e67238eef1d4a3cac45c87609cdb3f9478483091fb9399678485cf1da125de2c189769c7303b4ad046bb9c621aec1b28cfa9c6b12ec26181ae9c631afc986400380065242713c7610e4a1cfc6ec4dbd812636f2710d0531e163f9a6f7c309060e3c126cbc27b1c4d31ee73393731c4531467778f7d1ebe3ae47a54b39a0223bcc59c8c0585a63e7a4c0ceef201a3fd4795903d1e963e7407f82d313012ce68088ff71e9a40fc6dd8f2c966b19943318dee956741b49ca8ff693873cb477990111d4e40fc7fb8fd5027a0c247e649ad8d164f9a42ac87b109e030442a48a78b8a16ec042822527ae033a425c6dd10962ffc1b48ba490971b7457346eb8dd622022f2c5dd0bca0a520f3c1e71e0120fe3098427277e4dfc13445ef8bfe58d2212c5ef165617842f98424907b4e0410382c105f117b6083945f057e05da173c2091c720b9c9c143f5939257ac094410f805e074440940eb9efa391c0bd8f4a8023004424385ec80db02740838176803f0fccae685ba80230044036801f107a004400f923f00da4b0441f83f5254a0f1c0ab84df032614cc09c86e901d600b4087848326de1774a9892450a16212c1bb837904b2365c95288fd2daa298c78b8b352401212e07581b3254a33947cb884b2daa0604531484ba54a5b5462885231c62298a41fc06d0022007c4d6883da47e3adcb24460587e620fa2f6c01120ed0fd620e852a803f01b4008801f247e4b040d743a783c615b200fc6050802004491f806d254a137c42589ad083a108429983c70dce1ba40d886590cd21a447888c45272e17b41d392cd0c1e081400f825d06f2096417d83f48fd72f841a78b30803f03bc83688fd107a0c641ba951703ae1fac4538c51003e2aca3f5cc6918aa3b9462e87eb157120f61be8d891c42098c1b186371ef620f24d6c0110dce) (q (ReplayFast.packedGroup 6 0x2f8c5ee935117b138ee71883771c7638f60ca939707ca23f45598c489c77426c1bb8e3115663d3452d816b17b938d67f28f191d2a400c79f8fc49b7b0dac3eb41bd9e7a3fec7899017037a3eea6b8d019205e3b6c7fe8f15240208746b84d899b7a36247c882131fb538c670685169c3f0d1464a94949a9b35345304e1582d62f8a136c26d1fc9384e7cb8e651f6536ee81e8f2b201a3fd46dd8f4a9c1b004426f91b51bff31cc6248c9f0d420ec46a44ddb8446376c1964dfb81a655026e6cccf02923aea6e4c20f04323eb26e2d02101a6399a6d9c3e729e234026c4c21b1b11364e00283951b2502ae12680aa87130e240f38de89b5b022c04184649b533ba480382cf203d33e667c8f7e812b025404b8e049b3b025cb844d97861223e236dca4914b61b6c5154d418d7e0ab48a0837b04ca3af47318d41039d22d61a990288fdf210c3f688450fde169445a86732d612b2652f8a61254229223f5cac90fd62bee564835306aa2bea6a6ca5f149228645028a5b14ae11ac34e82bd2cae150c33f926c874f18341d34d29829a3ca25afcbad184603045af45a78b4e0d1268ec69718f1344e12482fa8e3b038c38e4d0bab360d4c5aa8aa306de2fea67bc5930b8d1c2606d87088c8333c43204c7b81160cb2607d02916cb3df40c48e4696c73df40c38eee95d70d3c5e34a81adba3ab4575836d150121ae435845c96735b945818353168d2bae7568aea8ab74b444fa8a7706a2287a05ac0b50ab50c9e0a7832696275b944fd439387d20f8c1c9429783fa0a5a223c223088d2b665db8b6318651c46511871114f51ad634991270d692b2e33d86b495631fb44de8ba6955f1a7434f8b7693a71864b2c49a9816a32a24c7c23f007124c68a6944e925f2f2ca278be2896b12d45f048bf95d2473c600427584ea285a42bc85714e922e695c955090af287c4e98a0a8f4b3d34724817f1de51e8605c8a168f1332745ec80c117051c46b518a7e896b12d4657464199ee28c2302cca917ba03045c345a794c2163e50280c11431156e618843d18cd09ee13d855a8b17086c109820d1f09156e2ad827904fa37ea2adcd971bfd09ee2ad817f04f609e413e8e5c84f7397c13d8f328ab73714765827b1c9d148e5578b651771130e82e907b0ae23f520efd05903bd130600283d9079a373225ac0c11715112e5fc8b410f762b82217d1a72ac910b634d926d233110965e38b7310122aea1ffd2030c0659d441b4397a29a453c36342a9a10242b203dc27d055101765fc836d15c1007eb71898e801f003c00f82570a9615341a6837306ee53ac2d3805d00f637aa02ec0050086152c2a684a31af636b46b394eb1bba085c0a5805d192a112c3d28f031be501ee2a6860509be10ec1f792f7090e48f42a5854d05c21e8403d41d99c823ddc775900903b23e6a173c3971efd007e1b3801e8383556c38888be828f0ffc06740b59b5220fc2228c0e81630c2476a401f801e0ddc1b98147003e09740588d0b00aa13cc27a82af019e028c28686408163003c00f825d06ee051c25191eb1c6a02d425e850d1dca02c205ac01f22d102c6752905b20d210c445c401f89e6003c0a3837306ee02d468580550946007c25e84bb0972068c27a82af1c9a2c4c96091130b1e02c4243848d09161092058cdc905ce2b2c2ad401f801e0dcc1bb80b51a16015420084f5055e39345898d1d2582033c9b891130162028c261858b0382121c00f41c18382298c49791fc872f3bcc0c28e4885cf3ddc7938e810f123d3c70440b589e60e5c25d84bd001e0ddc0d3825d016a122c243842d1f6902d60078377028e09746fc84b9097612f425a840106e6128c70f8523016a58bc24284831c62383421785f309823854afe8f1f1262182c1e78e3d29ea56646d982e6816b02d463d45239bf24a0405a8f4f1a2606146a64397801e0ddc1cb81ae877317fc8c34397801e055c02b882c85d717fcab69408828f003c1f78586803f130c772400f801e48f40a3800f003e372c1f7848725ee215c002854b0a9a0d3426f82eb1bee33cc1dc83d90a4634ec9e08d2285d7372c1f792f70906128c25e95d108ba10047828d9d1bee359c6918dcf028a0baa170c54b0a9a298ca75401f828e003c241865d0bbe153400f400f85c20dd41cb8147090e058400783f3032a065c0c981c51a02270a35dce171fed18d61698f8e872f051c2418485001e0fcc1cb86ab1a521aea1cbc147072e2ac43bd800f07e60b840b081c51a02067414988c11e0a12e40cd8375028e121c2418485069a137c200850b1a521644457842f04c642942e282091c26385c31a8b3915b226a42228ab896732af42228ad09563003c1f982e102c207141ba8147090e11c48fa808f04562ce400783f305c205840e2847123ea023c11582090ef60dd40a38ab1072d36a6225883e95630fcc0b08d0103320a4c6d48487090606cc26f8401214a3b0447e88c11c26385c55c8abd21562ac270bd21104f209f473c4e15a09a53d482b4e139fba3fbc7688fe91fce26cc7224d3d9fba3c247688d711fc90ed61e783b490b33b7471b817f1e850bb642c8ed085c30b8400783f3028e120c24282ed0d7739cc28642ed85c2051c23882ed0d56143424286ba8be717842f9842885c3003c0a38483090a34a435582e09a5316ec305801e9333291c5218a150182) (ReplayFast.packedGroup 6 0xd4c66c42d9963a0c6cad9865705b231642c986da901f0d4c53a8cd918d51de63bc880e89ff13fc49b8ba68baf11ac0b585d6926f24dc5ac48958c2622522ebc5d71a3924de5b99221108220fe8a38d1c89ff20fc5ad883f09fd22ee33c92392b2120fe41f8be5169522964528840907f34c4410d2a114e913fe1a984ff1741203e235944f253e1a0457f47798d3a05ac67092fb1a2918ee1aa835315f113fe2ff940919b620bc5ba90812cad02960b98a3b1492296c0528a5909fe0ec41a296a10c1e1fe451591b10d0913fe0b980a51492296c52c8a3b14be17fc30d83450cf25a842cd87f3223e1fdc37a880f10521b1431d8c1f2c110e2eaea95e282e742d40b940a5a36a029219ed0c322e605ac19dc33b067909ae0b58cd70a0105ce052826b068a05cc6398ca708d60e2c64f8e450a8a11ac5c388a92cf912262358aaf22290e2e65389830a9a1a9c6248707222a2abc596417384d605cc1c58ca3255e0d142cd854518ee11ac598882117150e2e0b98345071609aa181d60906062a821c5c5ff0cf20e2c957848887171dac41b88350fee1fb45c28aef0b36195a0b9c345014a09ac2a6862b0d4e4c5c38384ff18ee3134598869708d62e2cac882b90faa1f4c34387ed071630840b9865689ff1a9c31584fe8e0f4a9c49b88ba89ff17fc33c84890ed620dc41a882f0fda45cc27f8b77187256cc32b868718de164c8898c1089ff11ac27f95910baa2c4455f8b6886bb4b040d1819d1bf909ae4e9835d18ee2f84235816b068a1a5c5c582bd0ef22b3ca09826b1936455c2a1867b0e0d1de63f8878122ae09aa1aec3450cf220fc2ff877906a60d723bcc345107e17fc33c835d0bfe0d1433c85018d8a20bc8b9816b0a0614042ec86550ef12e162ff867918e2512c6234b1f824a045a57dd5d50c712bbe5bb8b692d422e124e9c3450fd6274c63b8be116624d8423591db0cfa05ac2eb826a93a70d143f5883f0bfe274c5e58cdb1779274e3f58345107e19e4ada882f22e620d40b589d3163e2bbc34b846b28b20af4ae949d3905e430c8b98d0325e11b6e0eb8f0089132c7ca258b1086bb2f2ca258bbc814b029436d8a6113a60d7424449d3814a169a36dc0a50db6274c5308a4925d657ac4eb81672cb5274e0528d4c8db7274c84d86da93a702944e949858bae141236dc0a514be296c2ff80a514c2292452f89ef15f61a0434e898514b5029636d932901492afe352940e814b029436d8e41014a32bc63c868108d62e3435282b9260a4ba2557d1572c892a461fd911b2b21126e3408cc684d731dc5488c4c814b1b6c99480a482e7164c8898c9a814b1b6c95786db014a426c1ad8173259a1984339826b093604a492c81c306fd09ae36d92cd0ce6198484d816706b60904052850d04d62abc5ee8c7706aa2c7a557ce4f155e2f746398c7716ee2c7c5d68abe84d7184c156856904ce09ac0ca945121ba0dea5eece4f2cb12eb62ff86812d851a1e30086868f730ec43d146db8f721b6c5f18bdd068a597442091470c1e2eb2706c2bb0cfa175a36dc3450db61ee47068c791c2a11ac7318b3306ca422c61195dd0fb2469c5c687f12ce22b42731c34f057619f42eb969d0c1e308a706c345018218146988b769a3b05ac548492f83da1df23dcc7b9195e2f8c1a9892f06891ee61a28605068a1ee45f08cab8cf22a24b2e47b9868a12d41a2867906a61ee264bc0bf0525307637a835328112d961a986fa95931a04b214947905e50223dcc619155e1ee2052ce0d014920fe5ee816b18e6329c5ee86970cf20d4c235883f165a331c2808c1d22ae20e490190a7192d20fe2358353057643349828caa8db71a4c68e4489a1161b6a052d0b5068a2b2441f909b091202947d5829b107e31140ba8173069a398ca34837f07022d9401c891f128e14341fe92089cc740049579538907f20fc244c517091124be70a8c79195e4cfc235941a907f0d1425a867906a624ba244d077014a121c286829b188a20fcad082e7205a0974131848915652a0e0c58a829a9b29845248a5f14b6595c42086f50c322864aaf89ef176228ac8538d4c82f33b6c7b581791e81397e9078f629cbb19a49ef4bad9796488c5d64e4f8c324ce2725c1fb27ad274e5248a5b13a62982722d2af165939069578b329c7b0eb450b49d382ce274a71dcdff05cd33fe67f8f4c9c6b02dc7b14b6396c640a2718cf6b1df63b6c714c4872051387e9c08f929bff121c83b4a579e1a06b241fcc731952329cb3d869d2309029626f9397014a00449418dfe814b145c0528a5706f231140b0883f17b357ac1964a57aa16058431f80a506f20d145598604907f058431f950b1c7917b671b8fe501ba38d2052cf05014917ae06b8f3e8bc709f41408fa88b133cdc714817f1d9d029670680a502c218fa052ce311c76029441f89c928d205d49cb8fab07ca0fac50b8e870bc617dc2f59245227e43f433485ed0b122f6241fc0a5032a38ec71884df068a4e5c1f28a57218e422c41f4bd99c3e41ac778902b201e0b3c5834a57868a23f451d8c39189e2ef46248c4d0d2e59ec1a986790f7120fe52b883f1952296c6398e4117b9295e64e8a5718de2f64720d67b19c120fe9a885a5107e41aa052ce3b1c6205841be8e4113920d1c09c80a50361390671d8e312122137c1a2902d1e9a40fc3f58333092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45d2415c45d0a1a419a407d2d115fa2a1457886f3233e4cfa252c59309491fe623593048faf138448c47838cfa26f23bcc6930cfa309a1ffc3ff154d1dbea8e8e0e8ebf19e42ff85008e9f3f647c582d31d9d1b6e7ea90111d4e17ac79646358c6a3f72365ccd32dde2fec6698b4315c61dbc5d045738ae61b5a342c82b14e919de647831b17010f1601b83c48ae71a742b946678cf21a0459244a5a2261292329d66f0a05192e33c93ee8c671914aeb45dba89e1a045828d151761141613f80a50a0a071c1ad909b22820dfc6a5850716c514160e3835b213645041c0837f02ea352c15a80bd0a090a76310829c8baf18b414c45c9856a2cfa2d8d62f28be03aa216c545085916be328969c84ff0294888827e8ae71a4c34f8b7e8a931a5c36d440d8c8a103214bcf6b1c6605ec7a04245848a0a5a282d699150611a227ece472052062c77744a597ea5782231d1c9117d1126a3693df0cce1272221c6790d6510e61b68548853b0ec42a2846b222a328454887d5017e08d43fb892f05391036328864b0ca626121ffca9301822b9218ad5510ebe4cfa16ccabd15720304545427f814a0b64289827f062a2f545e38bf90c3611ac1fd83ff154e5b4c9528691143a2ff41d896a10fe61fe48a391b10f86141421c84b302ce02fc09581b087ff144c9528a1d17122d6218ac31518ca322c68e87d9234e0ffc94b8ae087ff05ac3f88b9e862b4a5c28992a5062a323c5638c8707fe2e0218ac315081a110c22496a1107e1fca224cb9d02d634743c187f0888726ec2218cc8881b31a462f8b7307ff05ac8e84315957622642218ade84ff029416c827f07fe2f445e9867927de20dc3fb8315252e2a6a18acbd317a2144c952831487ff0ffc53a840d252e2b0a206c679046e2df41b4889a87ff144c94b92a5156a144c95292970bfe00441a981c70a7e10ec1ff933f106e20bc3ff9173218618e42cd8ac116f605ac1b4833a87ff2b14642844916fd0c5650e9661169909fe05282d90a260c5494b92a5143a0ffc94b8513254a2ad49528a1d081a0ec42ff854504fe19e4b50943d27dd09fe5528a91194209fc81f440d978a2a644a88b4a87ff2f0c5518b8916a90c5605282d906a6144c0e391a122fe1854315862f0d220c5453a867907fe0af42eb840c8893188c365829f06320e0a206c2bd06a62adc23583690b910ffe33c8353151e2e645b78489249e15145788b6107fe429c5c8431586a600442ff853b0a7e10ec18a86790d8a20dc41787ff22e618e42cd840d057a1292206d59116d90c562ff8353081a0c5441786c50c8a11242218add046e2a42224cab90a0e08dc2ed8c0a862b0d4c8b990c3062a1bccac88ab8862b56445b842d985b2118c18a8c8d19262f5c4b98975188632246308353192217fc33c859b0d2a56d45568837106a1fdc3ff87ed2c1a15cc31c96090d6608341d7844911a90c5623182d9062a31046438bd5233212b642091472d550c5623182d9062a2f4493a8bba862b0c5461e8c832d56455c423916106d62df2231c2d908c613f46668c6d138e3004669844387621884350854508d60fec68e87d50fa61ecc3fb87bf087210cc3a78811095a12cc31984430b3e562cb3a96210e2608ec06144fd88c60b6427e8c6717f60d4c45d8a748a8f455c41c933e89fb13f45e48a1d076217fcac887d50f661fdc342943f1022512c5dc8bed0b2619dc88044fd86a617fc66d835308d605aca04804b105e45cc28285d921062dd2231c4fd0a8e31943128bf908c634722a3c0a505b213f4630854724f22f1a2a3cc610d3a1b5c42091470a8e34741a6816b2d1e10922a3c69d0dae21048a38d1d0d3a1b5c420914708d605ac28285d9217a2dca27ec69d05b213f450e854717862d5423583b12b2258dc3ea87d30fee1efc4c5877c8a8f187c89b8841228e564489b88410dea1dac57c8bb125622ea48538bbe89fb0b641a984fd0a8e18942d795910fae1f541b587f717321df41d881ed055a325c65045af86a61a7465887d70a930dac547454786a636f45b744fd98c2338216cc2d909f913fe30d843f11d6004c43e843489fb13f45eb8c9306a632344a38c4307f605ac97144fd89fa2f54b628c8e89fb13f45e88c3d06a60e5a27ec5ff062a45445dd431586a60e5c18a43138d3e0c4a18ac35316ce0dac34f816b06290b6616c80a486f75ae463443158bfe1864895928f108219249d2410386a617fc895810310821bd454342d989fe0b6418a84fd180233546368cd30d4a071c0b58d1d0fa61f643f691a70fe22ba4156836328260dec66183190cf650ca27ec6a50ef22f1c31288a50dad0c5618a84fd17922fec5ff85ff0cf2512a18fc593063e2fb227ec31506a60af4352880f0cf2129499f44e58b260c7a252c82f22e620d423595f6862b1a9418992a117ca2f12189c2bd06a60dac69c959d15990b6627f86a505b20c4c6368c01168e3354b7286da86271a942b78779121e244c5e38bf916022ff4312867d05720c6c36b86b5108a210c2c985a50b6216bc3d987ff0eda1fb45f586b709ca444c5db83f7087e13f43428437094a12ac06b88a906260c5437f854906de151a3bcc2bd06d60d5a16cc77905b22c0c5e48bfb06aa336216cc4ff0ef20d4c62586a5101e0b646338b430db711ac0b58e0d2b210b6633c83532b6a20d43b487ed05b2) (ReplayFast.packedGroup 6 0x1e761c383cd0f3a0eda541c65f258d059627a81649503088c3a343ff87fe2ba2495c4d70cbe19cc4954a2b86121ac4a9349598d261a7c4ac47e790761f9c29089d3868a4cfc25a4985951a261429049c7937a197c24e49bd890632e23eec7eb167217543ee86250d26212c9a647dd8fd62ce42ea85210fba4204b23498b909626f454049858fba262c42590810cf2261204fc06b093a196c04f49bd8636207a45cc7eb1672175428f88b90fba212c8b749a982b646924cfc225134d18ee026863a8e03135426b86ab07850aae15587010eca0f3c1ea8e930e521d8476f4149999e05224c5c7df0fba1bd484086c7130b471c23188bf22c62a9a31dc27d24a10c960a083248bab18ec57585d493070ef43184479832611e426b465f8cb2197c26b492789aa016c35593d9124d25d611e896704d1256634d8b9a9177348496646b9835e23548ae95cf013a51a44e488bb259a43cc01c819f21f60efc2b48630864b0c2419244798ce611e435c474386122562001c04f0e7e1d0c392800323e125ce07690e2829305246e681431d5523560d781ad026e57fa45dd5cf2db60d6c96694690cd2249a3fac8d51176418c1ec90468e97426c1209516854b36cc2c187f480330a9469b876500a21d2c3c98f511eb600647ac48d587b623524b3d311220e0a4a4a3c207040a00bc04280ce8f931f24a38493b96aa10e45d04621811604a20dec84b03790d3e1a78620926f4ef4b7082070d5633ea0a3c147085115761a7855c925f5bec64c491386363b4a487d18d1a6e1d140df8f6091ab0f541ee904e9187230c7f8820d1fa1230e108821b1f4922ee1eb83df209522a601f80431dc12296579839715d9226e0ff958f0c6117262e49374908f339c6ab434f9ad602d46748693069e1eec060882995562a3a408cd930be6042a087c1cd021d203e11191088fe7146c2be47d98af618c205ac0b513511f5e5a0880f14e91e8e5a08a7506b6203a3a6c59b0b4a2b4a35cc09d227e05da33bc4d1090e135a031c3db00c5199ea3493bc8c43157458345d58c762c6a2aec5191d224c3a0bfced51e7605fc71645499e82075476d449b9dae2e7a1d7c51720590aa622285210fbe1f748a382a885731114b544099a16a141424d809905722c3c59383af16422c943338b230913166c9f791311d710ebe3338b231aa24fbc1d68837262a1ffc42342b98132141415c8b1b168a2d041aac44511ed0ae604c849b0a0a0ae41aa95910faa1f4c3d987bf075e29d440c8b3a875f0fec30d844511ee10cc1d88b3c86ab18ac35393172b221f4c8ab87ed10724ac41aa8a75166e19e491a90c128222c221aad59122ae20e43ea854d0bfe1114a04868727e623dc1a68b0b15fe51a44e48d468573026424d82b9162d0bae860893b1046172c8c942b98a0a0ae458a87d716310ae658c8b170d2e19e427085ff08d64fbc49d88350b261efc948409989360ae42448505013246d46438c8b191e1a5431083fb12da11142cd87a3075e0bac5ea834f0aba1ebc3ef87f3101a10dc28e85212c1a171c27481b70e990bae2228c8f0b3619f45c086770cae5794ae58829158e07b43ff862f048e0a5414f85c681330ae4244850525d220bc8b9870302ce5aac2a483fb06aa1a0430d85ff0ed611146a88bef283e20c441b882f196a0bac3288655036e06d43d987ff22e6086c40284370e06206c04c80c318a21c4c3588967271d152684d8bd0891314146208c3d187e0d5499f88390dee20bc8b988350fda20dc3d5899f18062d9c61f95b30cae504461d42b989360ae424485488b231464286845d2449159634b881124e21ae22a4c5050aca56443ea87d30f661efc2c885d517f24b442a48a748bab56448b987dd0fb2469c3ea87ff0f660fec30d84452d5210cc5fe83ad069e4c5463a85930b9a21ca2b2c5052b221f543e987b30f7e1fb42b285918b22331440c8a748b230fec30d844511ee10cc1d88cc88acb159453a867d26ce5b2486045658d4e18ac3ff87b307f6186c222868711ee10cc21b8c33075a02fc98a85910b2621cc2e385fd053e32fc8908e8c8913122415cc49b0aca14142358c690d2e19f427091b516e6317c15c89bd0a8a4d7a2b2c3550d024ba441791730aca17541358bc29057164c1d69315143917562ff92e9105e45cc1aa868108d609ac8c885d5157e2d2a2b2d2e9105e45cc8c090ce8937126c2b28b23093615945878b2924ea2c9a2b2c49b0aca2c6c5f28b468acb126c41589310ac92266a0890c08acb126c2b2850510562d0c30d85ff088a226459c8cda9133230cac883fb19b61f541a687b326962724a34843302ea38f2415cb1d162e595c3d38841069a18ec8a3934b02ce44ea2b2c49b0ac9176e33c95968acb15944988b0d0aca141421e85190a2e20aa2b2c5db1639126e2b2849b1926323cb638c411926323c312909b02ce15ce1fd8d5c8937159428292e9105e420424d88990c4a15ca44ccc3f2cba30f224dcc430936306497488370ffe32346488eb9089e164c8898c8089374ba441c86f7106e1eac1aa860724ca126a2b2c8990aca2f942828c6918ca138433e965726a2210c62b87ed2182164c8898bf3181922662b28cd50a0a31b4270867d2b222ac43e945658d02513c28284890d024ba441a87ed18d613844de8b74885f0db42178564908f164c75c483f887a)) (q (ReplayFast.packedGroup 6 0xacc1ce807923ea19a49668cdc82ff017414c80a928b60d3c1bb81c301321dec156909b105a09442a4885902fe42d44c54251813213cc035847104a209843c382df133a1434a2886590cb6134c4c185f8873b11c4159882d09e6197c26a8de909390d3e02e8299038a070c05484d12bd23edc0d8429981520a6480082e685330dfc26881ab020e0d6c148cd1b0355097e0be8eb4815342d405481972136097c04c80a9032e01741bb81b30a221dec148854904f64b42148c05d01520ddc0cb825f01321dec28882df0a1a108c209819b038606cc15982ad04b2429414884df264e22e46b8429184a20ab4238806b28a2196432d84d90bf2016c31883bd1059097e04c80a9032e01741bb81c3036614443bd83f504be10ec78285b3055a1f74556425f8132097c05481c30252042401380330ef6144402e8377032e0fd40cd819d03660acc156882d278607fc148827b1d1e3d04811834f2046128c1d285f3084e124c872901b1b1a4072148ca7525a21f5c489893b2031097e05481c3025203ec0168027006602643bd851100ba0ddc0cb83f50232066c0ce81c50366128c05680bd0e6a0acc1568259105a07fc1e5827b205205bc12f427b84661faa12fcffd1d1e3c5480c87a920461f9406c873c84672ce415485d48153150405441d9994e32a418a8c4882cb0ea4345849c81d73e6c826839d20dd02a604c851100ba1dec1bf82ad04ae097412f80a90b62003c24284830ada112a054c0990ef601741bf834d0a220ab419e825f04ba095c15a82b30b22429422580eb03424ef40ff80a90b0e438c6d690ed155d02a60b392251a321f94054912503b23c1c222830705b22d2c8448b748153124408380a9085103ae04c85111bfa03ac2688491034e033c0a3802d019b36b4094407b94ea4b4483f860480bb42d4148837d06b60e0c06681950326071c04c877b06fa09ec03d805d047a0a6430a85e9052607b42eb89bd00c2271c4b384df001e13cc2428f050ada29d462d84b7046501761be8383038e143430980cd0326059c04c877b04f601ec0e28575001e0594242848314ea1f5ca3186cb207e1a4c97d805c8aeb0e0c04c8471019a06540c9827b00f6197c26b8663126d0a4613d9076819b426c066423391fa15d462940cd84f641dc1be8383038e14343098743047a0264238827b00f6070c066813703320a4c98889670bae25d473490e70bd242940b78765090a54dc33a40cd8a1a184c11e945b0362033448e87a309e612142418f051a0a518c3d288a71bea09a4119829127a51e9611e82632736087c14a47a3924e271a3b2c5bb0d091d0e04c877b00f609ec1be85ed069a207a2f6c2630f491616238865f28a10b7e7778f4b030240a213dc383032e426c1c1819d038e026402f827b06fa08f42eb82710336065c03d84a30aba259c05689810fce14340b7803f1bae108485285bb1b1218d4153800f0fea34dc4d980d71d3d0a9e15387650e521d8477b8f191b3a396a13dc383038e02643bd837d069a066c0ce819700f606cc16f850d04f6184c0b785ec85bf26049c08a9a84f702643bd8383038e0df41a6833d033606740cb807b0a1a416430982df05da05fc42c89030b0a384c22282d9133e09ea2c2c84b0f460c6c49d42df8a1a184c04c84710ef6098c12a8413214a112c00794511542196c330805b05be045c2c283bf1a65112e1a68a750f461b2c349844b25f646140b596b680f742d403d468595661a1239ec1410e851c165558fee85bf18c42dd8dcb0bf101ee1c195e9213601ea103c5e5165501ee04c83830e7a081c11e807b038e071483b850d0e0a134433b848709221aac26a90d721c625ba103c07b0e7a02641c181c72bd213440e281b120ee143424384910c261354871814680f71cf404c8383038e1dec0ce837d069a157419e82df01320e0c0e181290e7a06741be855d00f61dec0e3834d067a00ccaf484d10366184c2f68207153649fc7c1420789a2128c249849110221aac2658207115e2aac22289c28abb01844ba407b81320e0c3bd81c714ea181403d82df8a1a11742ae906880f70e0c1be834d01321dec0e3819d0e7a13440d986130bda0b7c54d807b0412269a2f6c43b2726269c4c242df8706124424986130132070c094877b0fae067439e84d10232204421486ab1d8e081c0eb85ed2b3624ec96c82de8e7b02641c195e9023202b484d87e68e6b29d496881910e6a1cf441d933f173e2fe469c8cd28fcf071c3bd81b306fa0d340c887350e7a420441d87e713a62adca048ed7088a44d46364ab794ea4cfc24d8bf90182334a55ac51b1dda3d22103c205040e022468f4ab19f2e1d847ff4aa189b235843188b348977026425d84871bd62a82557c47109e635d432c939d196e0e94286407b9fea3a94723807b2079270e70b82d985b22a6249bc93713852a0e70b8fe51f5a0a04741416582ca13cc66e49c788e2271c5414aada03258fc4254aab9fd23a0c7f38d8d1e7122967df85eb1fc1207e81f8c05103e229457a4985930a17b231acd3d0c6a3b4219eca8d067912de25f84b6954337b47da8f5e95373cac7e9900d1fea17ac752433d868a274c4179081067a4cdc5f14a939e9205ec721492ba80e24aa33bc4710ced2a3e761817695171cac397918d0f9a585c7aa4a878b0659021cec21707392a1673e8def1e1d) (ReplayFast.packedGroup 6 0x524a2aecd930a1907de03a81f68a93152410e82111afd15266d5820f1b1d007e00283950a961534b6f801e8a835b7c532452d802228c225dc5251be50a2e25d828b1b051366288946c841735ec1058d90890b368c2424489891235dc6af44bb80a6013467e44b7800a0f541eb8dd089330bbc00c447d88fa357a247c4ab1b19118e8e3846323bd12260a7814d1aa912166af81431a4d11fe028804f1a5511f667681891b6111e6673884719be060c69f444b8a32144413f443984663e52211c34512f6165c4bf43c38466303a1d2c30f243d0d761658dba869f4e24759433dab0e4e649d74337a072146c81d42aba68e3aca153c67909110a5e542903c852b3f0c184842284f71a3c72e425f899e51b212aca931ef108fe31490ea84670d8c00c42079b92361a0f3ccf31ace05ec6a741df8926494a0eccd9b19be355c0c58d0e836b03dc87141799f8a3f1c78c40a982f202a412f8ebe8293022c046832c826f2b6461b40eb810a0224a474099874a0a5a02ecd6d02ea00e200cc05d01d6057c19695670132006483b4099a16a03ac0e380990a1a1074075805d06f20dd4077815f065a08a43a580eb00ba0de4a6c8019026d026604c801901d601741ba8149066e06460c9909a829303ac0e3805d02be0cb411883790032143420e8137956603ac02e837500324b4481640eba16a01740a4809908fe13c40758381026e13440c84137813203ac09b84d1003233fc4d895fe81d703ac0da805d0292058c1968209044640f47778f2b1efa3fd47e9813d036f0c3c44640eb803203ac02e41b5836a052424381b7178207640a48487032302640a4800f0ef60d6c02e814902c6536419682230452079c89282070321076604c8149036a121c0db8bc1001e120c3bd826306b6095402e814902c60064a6c832d2b2a02341118405207e06449eb83c30986316a0dbc01919fd06d600c81ae83231b2c49d836f0d9610e4551414980ba00640a4819121d20b9a0c8c1491bfa006426881aa829300640a4853f0a7655fc20e951d035905260a4801901320644a8e81b5033e16120dac1912a3a05240da841d1ebd06d60c8909b2a3a02643bd81490032017467c8585026a4a741a2805d013204d41968231183618120b7d0b502dd064604c80190292064446a835b16c5064602e969501321dec00c819121360d6c9ba84130d71064604c801911a9052600c805d09a203ae87481aa806b084409040198032065c02e90e9006a03ac1b3809e81d700d400c81a3032e017487481670132145404f834d06e60d6c2ae93bd150238d48928e1710960ffc16c86790d8e20bc8b9870280f7035c5ed4035806a0174b4a801926ea183c04c851106b614540d18373277a2a041498263214a01ec007844a80f700d41a6805d2d2a00649ba860f013214441ad851503460dcc9de8a8105260cf40d08e5304c643a43e095ff01f6429412a84710c26100404e819709460524035849928a2155c91286590cb6123c2098d750bf21f6422587f501d63ffc5588f53036a2a2c461403580ba5a5400c93750c1e026423881a1032e43a4288851509460e041168259065a54e48528dad28a22d8c01a8661091e1fd496695ff00f603ec0c8907f069d06463f585d5046611147ba4019803201741ba90910132017400c815f065a08c4111851106ea0de4114957b25ea559c056808d103a082484d8191033a15a40cd81b30a2a128c16f850d0842079c0db8f971ffe2ac413d8e21027a1cac81187211d1d06de04c851509464b4453a87350d961f5c62d8fbf205e3f8434982a717be24ba0c8c09900ba42d408c851106ea0de40af81b30a2a26a4196808d2ace2074056873504f6408c7f08637205d006685a8018806b08c463d85c48033026400c84cd097a131c0d284d1026a04dc02b851100ba4f2419682b304523d7c286827503be514411f91b88033026428881a7006a1214b3c909b0a2a017425196951bfa3d7c1ae8471013605bc21082ad123a3d1c1c08f6701ca0d3413187c10032137c0b1894b09e654e40078917041229d455b8e5703b220e415586f708fa147a00cc485214a3d9c7a380e5047a09c46fe8f5f0842104c200814928a2196c9e993cf0c5a16ec60d84790b1629d400c8ab503b100d602e9259005a056c0d3909b01321444251969513520cb406781e70566088c114939304e208f4ae383810bca0a54595834d09761854056951d080200d42489071244a3cac834857d1e9500d604c847100ba056c196808d24b200d41e184d90d22088c72b89a90a224e4c28a8e1b0452082407d81190632128c0c888410dae312c25b8e211ea63ffc02181b5192a3394738813f1982243a0dac1b7036a58aa25bccd316865bbc45541918dea1cdc4e98191036e06d40758ab70a3650245fa9074890b14343b7447987ba0f548294427a0263bd41698fa088470c3c7dc43a5874a5a4479843a582fa062470c439d9eca3cec0bd8e2c869f409443b8f14866f090419b8ceb08f10cde26a805b12550a666cb90af29bd05feabf809e81533bec0c08f30813f11a42d48e2303163afa02ec0a900ba02640bf81c709e214fc29d8507069e0cdc04f82e684a340846e28e22813f03e427884710ef60974a5c852d017a5a3c159826112860f8c1f4802f1136027a0bfc299069e05fc0c9805d038a070c04c84710152))) (q (q (ReplayFast.packedGroup 6 0x5ac0578bfa867700642ae8679081a4fbc4179173218602bc1a9833b063e4d8c291431f8cf21542057c67927de20dc3d58bb9063e0e54057440d80322fec6188c6718120d4c206926726c62b8a2aec01917fe30d46358a75174a0d4c0b5860707f2186c15e840d295208dc1b1968f15cd154605793ef106e0e54a7e418d8a0e06322a4d299140115062ff91510a9655845b843b7870e0eda280c3530a0112de30c861f1989063625b818c88ef17fc3038a30831b456c0c6423b93fe0304519418d88ee08ec237818d0d5d13fe1b58cee8813201c51a83f92cba21143d58fc10811004e33c923b106e1eac0098a4688ef11dc84d42e185c213042e585ff2292293a260d1510982290223bc4770a7d121630c8484897712ec53b8a350a9229ea25dc3b925f627d223bc23b0a22059c23782e1084612143f186d688df295453f8a37246a29f2226c3fb0f6d0efe33f8be8863f2fec5dc80131791079e1ad81e722f5063e28c85110a0906360c683bf0cf20c7caa888410dea48ec0c743bf88462944521846b08fe58da18fca39246a289a0c6c18d14f908ee28c915b0a090176a34805c8473136c15f8540846b2fec8a88bc2837f5af466640c3a55e0062031c0050cf24fbc41b87ff08e2128c2ff868f093a030c42a899922a228dc03188eb2c0229cc53585930d56565492285e11b15030e11a80c2831f28dc9508a28831b19e451b923314a9030e33c93ef106a1fb441b87ff0bfe217c1ac91671856454460340af8cf24fbc41c873b105e430c8b988350fda20dc3ff87b30f560064347920b02321444251851907f208d44cd8063063e0d4c0b5969d102a063c0c6864d08de11b411b8239047602bc44981bf0e7e1d0438786ed0f22030c27f89550182234218fc67927de20bc84088370ffe0064347920b024e11c49b285ff143a1aac26983bf077a0c7c30c915109922d2c1b78a990c5a0abcae2847700710c7e5e484bb11d60c7a031c67927de20d43f688370ffe17fc48c88d9104a578cb048051041a1134031454dabd60d640ba8a8e8a972ffc8a88bc4846b0fe42ff92eb2bd64a9c0b382351182152c32386328a970fe42ff93ef124a4b8441b438b8d2a166c1c596ce8a930fe432943038cf24fbc41a87ed0c2e166c18188d888fb1a5423e45418cc219a433b920a80c7053c03144d982f6529a260d151037a289a25dd601179112de289853e891314642824485946a2ec4529447f94420dac506447d8c2e597a0f3d2eb06b617240f344798b4a47ba217c21b1a6d108e349969685f31b648b0869f14110b8630c828b8c4a2902134c627085d06de10681b680cf141c033424582f64dca105c0ad1b89079e1ad8d40803f022c00f41d98c5a09120ded12d17e2460a059c04d0165043608681ac818f03546c2406b81b2031a004c0091319019e3058962803f02346be400785960c9a002cdeb247a0014003866f0cca019c2998079272e47d40cb801f04660064af58db71b8213741998d4e800f48f40034067800a5c349bb805b00b2015c2a68de71a765b8c6cc8dce800f007c0028025000e52fc033401f800a152c2a6887910e22184432801f0cf24ac434a859709be510a033c00500ea01cc03b80790be219c41198479227e337200fd70d26ee016c02b854b0a9a2174438886110ca165c6144007800e00149bb94a50466007c24381d90701007e9bb805b00ae152c2a6970d2902256c2118c28800f00149bb805b00b2015c332866f0a9a001c8fa801f0a6222f46b1401f800a015402d80070cde19948fa85191a0e5c54282885a800f00149bb805b00b2149429380071b96019c00f8df71b6e0964134947a80cf149c00293770a4a001c6e5805b00b2095c00f4007ae1a4ddc02d80570a9615344b28993134a5bec61440059be6177c32e820b212e11fc033936b0032001c0cd83792de6082cb5386650bce17c433880051a2235e424395e9291244fc6b786e5106606f2033c47f000e0de4b79820b2d4e179c2f8867105f6121c89f8d6f0f6a01aa002d36b000a0e542a596df13e1001e00384852d4e019c24382e1291629d2033c0072d4e1214a5a8005072a152c1708540800f5a9c003870d098211fc1458485090e082c00280430ce2006416581e705f2122412c847908fa3684156963d0a920684033832729de5bd46df41e7890a52d410586831162079a003d6a7294a082c2ef865d212e1214105800703cd121623f820b090a0766338801903b2096417f447f841611fc2f885df296e0df2003c0071162157223fc20b08fe152c2a685bb032e348c6a794a5030236da242c54b0a9a16eca52447f8702082eb5382332949001e00385271be5001e25d800680d7522c4258dc0800f292c003853f09b201aa003c20b000e1464035848500ce12dc00280430be2177c2a685510d0652d487a847f0ada5a9ca45854928f6470c6f1456d88fe121403384b7000a010c23e96a7291615248e142699ace0624679420b800e01ac45896a7294a079e6b38db702fa353a003c5190a7e15b4035826906e6122400396f11bf2068412b96f308fe12dc00280430a9615342dd948b1ad2470c6f340078ada01ac13483732de6095c24481e7000a3774679820b000d09a62f885df0aea52d4134456d8ada01aa2bac54b0a9a16ec6f0456d8a96153412e85bb1b9629d4a4582ef2d2a) (ReplayFast.packedGroup 6 0x22448b8fad06ea43641948fe1061e00644f282d51da243a479c83f50695001e2f9808d000e187c71540078646182478481410412022404680f7000e3fe41158d011f1e3eb418580ad1e720404096872d0eee220c76884911fe902b618c86091e1206547418fe50c6a005416595e8800f00f418c82090c123c240568f39032a3a0c73680d3000e3b4469e8615299d001e3048f09009e122caf480071fe502b605686091e123f9408081671456365c7f9872709161c6c76882ed27090c8e18c8209011a18247848fe70ca63fe41ec865900320b2c32d8f390c663f941918ff5090e486a32dc03d0c123c240a08319009e06547418e6d01a653ba32cc3d9007a18247848141063208240278ff50cb63ce40ca8e831cda196406994cf29de03ec76882cb28cd196e3048f090202196618c8f091fca39b451594cf0cab3fcc2438ed08ca7022404680f71a023eb43048f090ca6040407e8f391da20654af48e831fca0b2c00a46538c123c24044808d01ee34047d6830b04563e3c0a08209025a1cb43ac8777119e220c19082711da20b2c094802d1fca0a04abc8e828c6717cc176861fa5ee3fd230ac2cb003118260cd8ff68bf30fc468045f39fea18542f98f0900ae137c2fc80128be73fd42f98fef0a4e3fda2f9c6091fe60f6c30f8e830be63fd428c801300b63fa425593dd10ed18263048ff48c3f17cc7fa80550c12004a30acff30c1314947fb439180620e4479245418a8257fa2fcc5291fed17ce7fb85291fe917c6291951c8bcf547474145e58e821c6c9c2424984920c522efc3d91ff117661ed83cf07aa3fcc7f48fe709724a222ebc0fd271a0b4cacf45d58462242a2e9c88f1cb1174630e859b15f659822e5c16b132e2504326865522ae568c2ec85d1217d17261b5869f2d6516be3e484ea8b1f0ccc0b8453f82020c3c09640b38126013406d803d0166478229cc27d018d115618784552a01142e1f992d7011d142673c830b1cb5136665384e114e91306009853a8813088420444bb8a2a0292256d5eb0031107e3bd80a4865f02d42888344816b144428a841f095a313c1fd832f1952186c25d83652116298461180b51c2a140c3ea87ff11d61e1464e44ad81821454288832f09822da430284ad2cb91306288832f0b1d12ee00c8a60883f107c2888515097629845c68caf065e385497244bb818214445b480c10a220cbcaa88b8b16ca163a20fc5110a2a0cbc33c84b50cfa144428a84bb083e00644f7441f8cf61914323832f0f12182420f850b0c0a2d7c30084c1189e29841fd861b02d6575a260c0c1229a2da225dc2370cf619f4288851509762b445999413193912ee2ec85d3229510de06a80e3086d12de0098538890b28a485a8c17090a2eac1a98c150ebe304a242c0c3145111de1d884e11a9111be8ab86f70f86433c28f851d0e3a462221ac0af086a278a057c0af13ae273c9fc89cd057a1dec4ea86a513be13844ee80111bca11ac2d586df102e27444ec8823113102be057846f13a902be25190b5086a278c28992a5015e277a21ac435139d11be4e7877b13c610d64e680c113bd108e2ff944a802b0c240a094cd05021dcc3928751002a23e2204d38113450fe630d880086f7108c52a869714f90b8617096fb15b6169456e42e195ae1d3456a42478486263a11dc679288908e6292801283cf06344f18d2d1449063627f89fd06da27320bfc77b0a2614fc94b892d14ae077cabc8ddf035504e611d8a128027142400940ed82fe02a2009c18d00264a5c293877b047203b4abc9633005a079c09c42398a4e295c0f3c5071259077e0519578815f27844ee89d513b60c0c4e640638d421ee2009c507015e004c53f818d0a4e29dc0318a7b0d261abc50792af081240fc25d839509fe059c123823880c7121453b4013815e06342938013080210747bf90731c9205343844013815e063429381e705c2004c23b91511331004e21d8a7d0cf228dc1fc8a11144a11c428c8a7903be004c35593ef072a291c2698837105e018c30d83ad0f561ecc8618b13086a32b4379886e85c3079c057818d0a4e0b8453c8a5508d628dc1fc8607144a10ec28c8a472446443c30d8df11efe41cc3ea9675029a26448e541e7815e0634293843b06f611bc23b9151148629045008679256a079c27f446fa13622ec96695ef03bd0dee23784770981077e51b8a7914fa209453940af8a0e030c057818d0a4e10ec28c81df0a0a11c456c837b07f212dc0b58bf917fa1804b2e884509b23dfa25bc6250e0612dc3ea86ab0f664aa225bc959096e1d9a0efc0c3015e30dc6008ba718da334c00c816b0c02186c1b1968f15d208dc3f8877f0f02540c8ab85ae800b00140ef427b800a09ea224c0050891171600292528b63001438345a9800a362a2c8c0051f69162e0028d46849f00141274585800a59522bac00510cd15b600289048abb00143664551800a55da2a5c00511590a2600282888a8300149c342f3800a0bca088c0050221148e002924088230014208410b800a042a206c00521e50cee00290e4863f00142fc4315800a19d2057c507015d0b6e2ff82da815f0634293843b0a32006428292af015e0cec18a835301820e5c5ae831f16dd0c5619d86790d263dfc97c817d062a1bec8c18bc2867729d42a085ff108230742a540af80324abc21d855d0676)) (q (ReplayFast.packedGroup 6 0x6e3048f091fee065c79c8101008a3fcc03f872b0f3e06747418097009e000c02883cb07e20fa41f18fe71fd2010c1c383b7003615bc61281c9040501467fb80f70c123c240cb8f39020201147f981431fca06747418003038622cc7178fad05260a04187884d02d60dc2022c6091e123fdc0cb8fe5033a3a0c001816100a2022407b804481133fdc0cb819d00a2000c044805b116502267fb819d1fde26cc3048f09032e3a0c7f4870503960f3c1d9848b1da101461f783eb07ca1c12022ce2f011e3eb41498281110900260c18e2a800f0734a4f4003808a0c641c1800307b23ce2001c003008a17cc00380511ec6182478481410202022405284a3025e1cbc3e680091fe615f42758fef07ae02b2004c0511ec618242f98089014a001c00484bf016502260288f630c123c2408080b701123fda059c045063208246cf837d04c6164431a40898c123c240228141094604bc396875900120c641048089010a02340ce84b91d063f94059921b045634047c78fad050207ca05bc0511ec618247848101008a0c6410480b71fe60df473680b309c208cc50140f39fea10747f740b780a23d8c2f9808d272d02ce784814106323f9473695251b2d024620e8ff480a306cc0ee4007800610040b380451c56001c7b18e5f029656043ad4007828a38ac0018009008a082474180071ec618247848141020201443a9872b07b901460288fef07aa0f6c7f38ff3251212e47fb405180a23f9c20a8ff480a3194c2ef40079d06017c7158003080200240228209010a17cc0a58245293a024422090e31fdd000e0048045010a02342f980511d06001c22f8f630296059c1048085011a3fbc05b80030165037e2488fe681673d8c7158e5f0165000e7b180bd00620f0425180031e1213347fb400381aa052c080949100061cac9db938d1e463f82003c0511d06017c004804504120224042808d0be6182478481410202001c71580bd006203cc7f789b3016e0f04251812f0e5655549c68fe71f1e08ac1c44007808a037c0038fee81bf034c01e80450c123c240a08209016e1bc439283dc816f0f5405b40518012011410485f32a3a25f47158fef007a11840288f630c123c247f2804f028204046cb872b2aaa463405bcfe707b63fd42418ff280a300242f9897d1fde547471582091fee069478485d92a9900260468fe900a202dc79c80091ec601143048f090202037c3958715084238ac7fa85f311164bdc741954f1fdd10867fa80b71e7200f40228fe900123d8c3048f090202037c395814100a2021404685f30842117c230442180a608248c683d10841037e30483dd1e11002605b8fe900a60114104814b001238ac907803d01b6155c06f8fee8aaf02340428209008a3fa402880b7001238ac90785571d0617ccab945578296157c2ab8fee8abf0f3c05945578be6117a210c3cd1fe6120c7f340099fea01140a581b300a23fa4104808d0be64bdca8e850d1fde3a0c21083cf1ab20022210c0511fd2014c0228209011a17cc97b951d0d123fbc2ab801901d60f3c7578ed0816f3fd421080511fd202149ba80b707b23d8a05bce2b1e12011418c80db1cda157c2558ff3090e3b4405b94ce8abf01147848141063208247f28e6d132a382439680190eee551a210c60903bb011418c91a91ec502b620c8fe680a33fd47f48053008a08240568e2b007a07747b186091e1205040288fef08c20f3c8c683d90e563ce408083dd9b2e3f92028c04503ba3d8c3048f09028202b471584011fd210547f3805101a6051474143d9832e3fda0eec0ad1c5610047f480450412052c06d81dd1fde105400e8fe683bb3fa402983cf0122157c79c870f03ba548c1ccc2ed1d0507761768d58815b10047f48045083a10847f78fe703ba02b47b141dd9fd201143048f09028201440a289b2839735640a2c19d1fed02b60a580e300a3082400e4045811202140468fdd122e08a41188fad1f1e3fe40e580ad1ec601141ec83dd1fde07747f4805108023fd42108fe71ef60e1c1cc87970f1e1d643cd93cd29f209c49608d5880a33fbc11883d904523e3c042808d0112245c7d68ff5041202149ba8f3900a205340a2865480a3038c02080510de21c3caa785e683bb3f740568f6307ba3fbc0718231008a0f641148f8f008202140468089122e3eb402882090c3e1bf43a48ff503ba4dd479c863309221702319cff91f1e56247f341dd9fba08a411880451fea3fe40ee84212d9507767ee8231008a0f641148f8f008202140468089122e3eb402880ad1ec60f747f780e30412187c37e874903ba0b2c00c918e8c3f04fc0a681451e123fcca8d8ed087bb011404685f30c3d0f667fc85f307ba0f647f7946b1fcd01160228fdc83eb38ac7b180b71cbe06240508fe0808b02b47b18e2b04523e3c0208085011a022448b8fad039608c41048fe5008a3a0c0fa8f09069706947fb41f5841202140468089122e08c41148f8f1f5a072c02080ad1ec638ac7f280451d06036c7fc813f03ea3fcca76872b0a7e0c8e79c82ed83463fda0fac13f1c56036c1188ff9010a023404489171f5a08a410481f51da202dc2f281b883eb3e3c020805109163f9c1ec86fd0e925622022c0db1f5a01447fc809305025404389875527c607d4187856f184a3c240228ff3029a5a92056c6091e1208a47c78085011a) (q (ReplayFast.packedGroup 6 0x2440508e8f016e399c09f81871caa3a9492c80b300d102de01d8e8900b239e402b8e5b06f2000474a82931c2e2212050c03b1d120dd40508e668123016473c80570122396a034c2cb00763a2402d8e9b00b239e4178806911e239ba059c41d1c15028602c8e79009a00ec74480571cb6009ca848e55027a097400081b71d2901360268e671c0a016473c80571cb601d401380a1025239540c2809081433814026820b1cce00ec74480571cb60b2c05082ef1caa03f40c2924c8143015c72d804d1cce381402c8e791d1e0624048c853061e3a52026ce0500763a24013804d1caa496417882ef06f20992026c03b1d1201641ba83791d1e0004149818b1c2e213201dc03b009a016402b85091cf2083c72d81410c520c82034c3cd07a23a642458ea2807701d401382cb007639bc03482631d1e0b3ca394069859600a401d8e6f009a016402b85091cf2083c72d814100b63a6c02f8e05007a01a472a8dd5059e1cac7478257000203744d08121079a3aa4a8c8e9880770b2c01d4069859607da026c0571cb6016c74d8ea709563a8c251807500f213ec2928ea4807701d40139474803717946ec4009a97e4bdc0168620800715ec9cf4001809a3a0c191804d1d06006c7f780091ec600ec71580db000647340008ff300d23c2409f85f3020205ec3ad840112fa3fa4028c71729e5006e01d8003239a00047f980691e1200247b1801b1e7222743f984a309564a247f4403b80023fcc0048f6300763fbc28d805080770134741803b00023fcc0348f0909563fa42f9809112f901462f980b300770134741951d00023fcc0048f6300d23c2400d8f390fe603ca00dc04d0731000e0268e830006026c3a080011fe600247b180691e1204fc7fa94bf1fde038caa940038e8200247b1804d1d0638ac06d800305da397a001c0091ec601a4028400180123d8c0348f09027e01347418ff7034600ec3a080011c56397c87f4001809a3a0c0048f6300023fbc7fb80691e12068c79c8101027e00ec393812d1cda058c7f2853f1f5a1d042ec80e3009e000c0738e1d12220fac7fc8fe700861bf410b8f8f003606e201dcff5090e1c6c0268e8300123d8c7fb81a31e724ee4768400180123d8c0348f09009a3a0c001800102ba058c7688fdd01fa3f94736803b0e5a1c9c39287770e361cfc441811b25763e3c7f082631c5501a6026834b1d0501360348f39014200247b18ff5090e3b4402680d5016e128c7fb81a11c4e3c22050c009070202dc25180691e723fdc0d08f0900123d8c7f9814d009a03540dc8e090e7e39b439280a10ec23b4205bcff71fca013405f80030be6145c71280af236a0a041028fac8167128c052404d80d23ce40268f0903423fda026c0091ec63fd40268ff3090e3b440c380b2809b01a479c80091ec63fd40268fdd03ea55fc7f7813f01aa17cc28d83db02e6128c2d7404d80123d8c09f801905963fd40348f3901aa01342f980b7025e121c7f981331fde55fc71581891fc20bd4652877529c2037a099c13f0a360f6c0b984a323d204ca097c0b700320b2c76882ab29a102de18c812b1cd90226251854e80d30224034827102ce02fc00480031b3e3f940d382811f5a02dc0829669040a30b49e440b780120e0a044c16700123d8c06a8ed11ece0224056c71b0e823762044ced100124ee47b1406982ce00247b180d5119a1c3c39f806900123d8c466870f0e7e02b47ee93b71fc208cc0048f63119a1c3c39f80891e1204fc9f040ad80123d8c46680891e1204fc387873f01aa06e40048f63003205f41778fe0811302240048f63119a1c3c39f816701aa02fc0d680ad1fba052c9db81b9016708cc7f040ad84be04146cf88752cd2131c18a84931fe902260048f63119a1c3c39f816701aa01a67688f671bb101467888f088037059c0048f6300323d740be82f51fc100263048f091fee065c0ce8f391d063f9408080091f5a0a4c140830f00361c4c39487551b2e53444678fdd1da23e3c1788045803210d200dc6091e123fdc0ce81971e723f9400d80091f5a01147f98e83050217cca6f80d1136656847f74045861e3a0c14084a3028612ac29f8fe90e5a1cac3ac871529be01a44d981f91fde15bcac940098036128c3048f091fee065c79c8101033a3a0c027800300b200240288037039207640e68f8f079201047f484ab1fe60114459405180b2000c459800904e2006c3048f091fee065c79c819d1d06013c0288ff309563fa41f183e707c23fbc7fc8fe71366010ca6f87132b0a3f74407931080a33fdc0ce8003032e3ce474183ef07d60f947f78fe71fd20e1ca9f83b4808b025c1f783eb1fde3f9caa78387249500260048ff302c201647fb819d1d06065c79c8003040a15bc0e288b312d20fbc1f58fe91fde3f9c1c383b480133fdc0cb8f39033a3a0c04b86091e1204047f28003008a1cac3998d971fba111c9c081ff005e07141ba8fe1102600242c740458036128c3048f0909563fa40228ff91fee0674001808907c63fbc4d9805081130164459404587ce2a1c2c183c480373fdc0cb8f39033a3a0c04b86091e1204047f280451fe601fc395871500363fbc4d9954f2a02537c7f48fad04e225dc7fb81971e7218247848101008a3fcc03f872b0e2a0674741801b1fde26cc7f280972a023eb4a6f82711ff20146a7693811f1d) (ReplayFast.packedGroup 6 0x9dc289845c84ef05fc85a81bd06460d7c13b8513097509de200851925b620dc484827686bf05fc85a8513097614542d58a5282ff10040bf845d06bd05fe200877b002205fa1b8d229015d0d7e191906c84ef0fdc30d86010f561ecc3ff88050816484c13b812e85d7117429582ea869716543dc41bd8642290c3608323080206f422e8a3b25b620e437b85210a3a06cc26f850d244906f61a58a430cf206f4287923314710d2e1a581bd837a291a1a5ca430646180491f92a5086a28fc2e88a00866f071c1234323880233c421f8337148e144c21f8337148e48fc21a8a01254a28fc191895114850cde191843f148619e491d843f0ec6290a191c43f064342d4522430fa16a297a157c679064243042c9830f0d2e138435b86c3106a20e43fc87bf055e11ba190c6791046451c37a92bd23210c3e3038603146e444c5354305949e0c3c524830514aa0a160088284861f42d45298a510cf217fc1828a551472354415393ef075a293441b93150ffe4a6a182ca511a2e4ca452986930cf24be40b3909b1a2d0a1628981c7050a14ea02ec9c900b90bb609782dd10150bae29a801285c304bc52342dd87f60fe2163c1b1035603a406742b988ea0b1c18a42af860a4622155c04505561a2455342ab85561464154827f08690aa615490b5154d0aa615482ab953a2a8c2ff8aa50cf21b0c41b882f0ffe4204b2e8aa9153219e46a882a710563ae2154c2a905562a5c8a98a98855713c41548511038e082c21d8aa50d262a8c2ff82b1153e2a642d289892c8d0aa64638aa8851f11ac216405b8172016a0f7c4450f9e5aaa0bfc1c702fd048634d836d268a21143ff87f70bfe100c33c859b018211f4b0695e30242228c0f782a307a224a2142c1c70ef6004400942758a6e497c511425f8d1e1fba12ec0390a45024633c82ea802b005404840e7802a039a05bc015016d095e00a850a8473005411c4247802a1302122c01511e9082e00a84b683f300541234013802a004a02ec01500b907d600a854c83e700546a241dd802a22ca0dcc0150b6106de00a967e835b00543d041a7802a09d20c7c0151df1062e00a8e86830f005450b417d802a162a0a5c01521f104ce00a8894811f00544804079802a222203bc01528a9019e00a806680eb00541d04073802a250a02dc0151279016600a82ae80af00544164055802a1ff201dc015124500e600a89208057005448f4029802a00e2013c015011d00962c9849505c1005609980190d12009c0998505004a009c0148011005625c400a895280574c5c013818712d6009c98b8187004e00444a78015802a07d402d805500ae11140a585d2805304cc00c802b0052234a015c025004e04cc014893512ae254c3528c270f4e19fc1a9893f06be23ea014c01503ea07ca012c05500b607d401480158266006434481a70056063c01381f500b2015c03c8025262e00541ba837924c606b40c580011ffe0e941364015804a4c5c03a80730056009c0fa805900ae01dc03c80150a1a00ec703818b22263f0c7408dc71f8e3f5a01dd317004e016c02c805711c605f43709004804b04cc0c780251372238c2e48906804b069c0c7805900aa077401283790526000470b889f1956225a012c1a7036604cc013802b02e617fc01d802506a602d622288308077063c0998027005605cc0fa805900ae232c05a88fa802b0154099803b00320b2c02c8057207a3f4c79580152019069e0d3818f818604ca05ac4451d0100ae0c78132804f009c0e380270a22573a013c1330466009a014c8fd1291009e0139091005204cc03a807300ee01e405a81ad0056337405441ad80aa04cc01d81f500b626d4483894906a6408c0c2c431203902d60fa805500b600a41a28939016a23f2015c1f500aa016c84880290056254c47e851503b900ae09980290056137424388b4805711c40fa805b004e4244014813300ae06146b0907f06a6009450e82a7121900a6a0280190265009e09980190d1e497c0fc85150366015401d81f500b600940d681b9036e0c3c46d88e3055223ca012c027004a00a4015895323ce255c655894e83f304cc03a8073003201dc03c945b255e33720d3c07500e6015402b807700f233740d341f7a8760a3a0fac1f50266063c0e395ce83eb01cc03c846481db03b45b1417d92ca05f44a441f380b6015447e41dd83ba272a0f5c13f1a5107764778915018227020ecd07318c641720c5d31703150616354818483970c3c9d395008373015401d805b00ae2f3c79041b7a07210c481941ad80aa00ec02d80591f9210c47e7418b91ce3b6446b88d311be11dc46d41878cf24fbc41c86f7030e25841538934830f138415c891912890616238970a816b02d447f41838b42167453a417d876226920a5c89120a904ce09990b510f105163128572826704cc44088690c3217fc0a2816722a9051684d86eb026721a402c8133130e2132099c871262e21942cd807700f2170c02c885303e23f5a097c61b05b90486349942f0991046e2cd847d2baa171a048c0910d1903ce24a8b5081cf1a3c4a6831481bf182cae640bf857a0da411b861d23a2166cb3081f102ce1dc43fd812b0df20a140d840b78a5208e2059c01913ed028619b8f6c81230e8c1234069a4b208a401981ea809b360408e403b80763a2402b8e5b00e6009c012804d017a))))) (q (q (q (ReplayFast.packedGroup 6 0x14028c19720590016816801700f23d0403d901d2052132c26280091e2a0404028901b1c5240941eb81430946005c0ac8db9000a1a3c2d4807f06763e4c395872f05ca1f347fe84ed271a58fc068890b045e0df203dcf4100a2406c1c380091e2a0404714902507ae050c251801700fe21dc1d187270e561cbc3c8879f0f9a0adc1cd855909da10042cb843d205e408c07b966680f314a48144017802e01c67149024802f005c80d8051892240a2010c21b042e01c47f0401789be3dac04a801700123c5409f839507ae00847f080f100a201ec7fe815b0112175403c901d20fe12ac1c38cc12a763d042009374811340bc10b82111f263efc1788e7680f7005c10a807184b23e4a010cf6b01c2014410c80211ff9014626f801701aa002478a8f6b027e013ca70872b00a241fc814957f1e824bdc08083e329e64072028c0091e2a3dac09f804f29c21f2c3a283d70375008610d8213041a3e4c7df82f10222496200bc0091e2a3dac09f8e3301b640a42438491204a406c1eb801720fe01c47a08099020201ec044802100a24072010c0012b26008410d820d205e160c7df40218012008478a408980f640a4243801720fe4094248901b07ae3dac71980db01aa002478a813f009e03e404484ab203a0f8c2d983c1036e117c81783851ffa100410e8da4811301ec0388099060901ee71980711e823dac0048f150132036c09f808880e340a4243801720fe12448128e3301aa40b40048f151ed604fc0d18e8f012601ec07f90190a723f8407c85b300e2438c80e407b80123c5409f80091e2a0ebc80c8667236a564c80e80710b665bac000807b1f7d03fe7b58017001240b48148107090e41fc24890250926120471980db007a035478a804f1b7203fc80e833b1a963ff400c82cb057e1174193840502ee106c81793590aa103fe81280091e2a0eb40388d6107e216ec06f845c802f40a4248901b1c66035400b8401080e11748114017a052121c812849120360f5c06a80091e2a3dac09f80bf02e6128c00b953a81ab40b411c9028818f4a2480d4017802e21da04ac0db076a38ca004c0092059012629990288013066c7b5838d0012025406a902520fe0dfc0d08f41203206940a68e8f012e14e47f0822d01f201240638271050256347df40d583423d047b580d5205236d42438eda812b06847a080951db603fc7b580d5071a539204ac00928d901067fe8215049e3e4a004c04100123b6c01f8f6b01aa04d41d94041808212f481284cd203a0f447b584a301aa0e34288838f205205bc83f404182aa002476d84bd204a133480e83d100a63dac0a684a301aa0e340d081a51e8240647478095071e03fc29c907f1fc20c3c039901b205e01344d585ad23c5002600484c7099e36e47b580d5071a128c25e9025099a40741e8804102a205340d081a5071e3d0480c8e8f20fe0254814853909263f8418a80f9036e0b940a44009898e133c6dc8f6b01aa0e3425184bd204a133480e83d10a220e3c80c907f2052124c1248008808336e40208f930b52134206ac0d5034a3a3a0a8c15107673ff425e9025099a40741e880531ed60534251838d071e3e3483f8fe100e6463c10e902e871b3dac6dc83b709a206840d28e310d1e4bcc04c805f1d1e409422580d5029a40a4248838d0902406c02183c50766133c3e585a9062a46347c982e5042a3ff21e2d46d076f06840544071828612ac80d902f07a600f402783b71fc20f2443e87950f1e1e2c3cd86cf0ade15c42d18fbf078a01c21e4c04f205e406c2558143076e3f8426f83d3007a0f243cd87c509da58fc2d686f101b60de47b543c9876e3f841e9803d0d9e15bc2b885970b323efc99a83c5a9c6034c74743b787a600f406e821b0dfa1bc499a87910f3621f42cb86ce876b038c06a90292046530474743b3a052128c8128013071a13ac83f841d1f610e361e583db25ee408a179c0392c3d093e7fe8db9041e086410e8fbf1fc240bcb5d824f0586049417d422587a20f5c80e838d203504468178581039a15841128db901f6044478a82f308ea0c5469794d9293e15bc81283a320390bce6dc858108ea0bca1d2c16309f50e8ea7993b109561b3a0ddc4eb0376128c0b941d1871a4d6420b949f0b06074490a831e861f08b41f480f900910ba65c58353169d079633482e90b8902fe05283a10a2a0c3c21a81e51432296c951834514b202fc502430f861e0e860f285a6861f48a405241e5a55e0c3c1a2867914b628144f7831b03ca10d4af28a590742298425d92a48743296c1a2830f073319e4b2941e586b60ab48bd8bc10ad1016602c823d0c263d1413380bb03ca009a1c4c59314c6444c51742858ef60a12191c7ed0f321a3cb588673138906f619181bd216a05fc1cc9153064606f485a817f07320e2453e439994fe180430d8a7b0d26591c42287ff07ee1ecc21983ad11d629a431c859b14e21a2c2c986af2892457a1c4c6790c3618049f788370f561ffcab788eb0c720e542728a6a84ef13c412342738a2602920bfc277216a05fc0de832304e602bc1c48a51073249bc3d743998c5e0fdc30d8433076229bc353835e87131004287845d068a14348df427384e61454528427387ee186c300838914de200c1d884330f621eb488f880b0efa09cc31e43898d4e18ac1afc6870faa488a13bc17f0802) (ReplayFast.packedGroup 6 0x3daa002c00301123a3c06c80d3204638cc816852f02de40a2001c0091e2a001476d80fd027a00d400d902500123c5401084ab203a128c00b902307b6001476d813d007e013c6dc871f231a001c7fe85d7041e086410e8f931f7e3f8481781cd0b062a1c001825b20fa0a1c18f400780123c5402780051db600fc09e801b204a005c81183db0e3e463401084ab203a128c003907f06f2000410d820d00f5008600d902500123c540028edb01fa00dc0108718806f002478a80051db604f407e8035823a185408f40218e4a01fa00bc0091e2a001476d80fd027a00847b580ed002d00860038519004206d480e4021800e146400d902500123c540028edb01fa04f402783d1095600f401080f7006a406c01b845d0802185419e4037803640940048f1509560f440028edb01fa04f48f193d1009a10042d69667205d00d61f482090082057c0134021800a3b6c0048f1501da36ba003c005000e00848168037006a06740d180a8806f006c81280091e2a12ac80e84a307ae031a01ac0051db6002478a813d00423a3c00384a3003640b401b80351ffa175c7c990250956407401f804f02e602dc29784fd01de096400082190bd64a248e18fbf07224eccb1f4037800a2d8c11c8172806b006c81280091e2a0084255901d205a128c00380051db604f401f815f02e602dc29784fd204603bc2ea901906f240bc0008637043618ea010c007003640940048f15000a3b6c07e8877003640940048f15000a3b6c07e813d07b60f5c1ef83d1044a408c80d902f203a03b40f98ffd004204c4393871b006a48047594035a962380c20a84fc8043002478a8db9061607447df4007806a006c81280091e2a001476d80fd027a013c25184ab203a047438f800729c2031a003c0091e2a001476d80fd027a047439187cd00364094255901d00de13bc0108f6b299e0c747fe8379000d00860048f15000a3b6c07e94e48037002478a80051db603f400d851900423dac04a94e5003600840028b63016e40b2003c001041a086c1098fbf205e001c7c940218092006e8168037032e00848118f6b01c600dc021800500362d8c0d184831d1e406c0048f15000a3b6c09e804f0032406433382cb1d661c6438f870f0e4a55540e5820901e1006e01090231ed6038c00d40378042408c0028edb1e8200dc7b580e31b6900de7a080430042408c0048f15000a3b6c09e804f02c2011c16f81d501de120c01b901b033a00641ea8e8f20320b2c12b809708aa3acc8178fbf0e3e032470f40479e82002478a80051db603f409e811d299e1c643878731033a3a3c80c809700a20da40b840438086065c0048f15000a3b6c07e813d008e047438c870f008609c401090231e82024c028c0d929bd011e02182710042408c0028edb00123c540238f41006e067400c8e8f05960d3ca6f4047832e010e13880212046002478a80051db603f409e8f6b01c636d47a080431d1e005c234809d00320b2cae18eb3080a1c640c7870f02c6011c6ad901c8087001476d8f6b01c636d40d18f40807b00fc6a1918d00321c7caa1403781c603640498f6a80430fbc002802101da058407b802700323804194837c804300842518035800a3b6c0048daf1e290086002803500420fbc9cb403587de4e5c076402180123c540028edb01fa04f47b58095002d006e0048f15000a006c76d4017815a0472002c017000a01447a0400580123c5408080170042408c00280352a16005c010902300123c5481294f3205a407429781b4806b01c400b80d500123c5408080170042408c07b8159012e00d403280d301ae38cc7f08073006e406c1f484192a92009c0758031092a0eaa01bc0212046005c0ac8073205e1cb43bb872700123c5401b8fbf007a40741f180551ffa0c2ca41403d8ae20e8a01bc0170042408c07b815900123c540278db91c9a08841f1901d070e0e8c377856f039208041468287082215d201ac09700123c540a1872b0e2a1c9c08080170042408c07b8159009e537c13880371fc201cc81794ed1f26089c01383e907c6406c80e8043070e0e8c01a86ef0ade3efc0e48200806f002478a81430e2a005c010902301ee056402794271f7e17e481783df043653b4a7087531f26406c1f68e328043001403c8f410042034400b80f5000203a474780ef1c6600f4714902507b603140438431203a0f0401b808501b6537ca13827101e307fc7df40db802e00840778e33000a01e47a080d101ea00040748e8f007a38a481283db018a10c480e92892036101c04383c1070a1c4c3c982b6818b002478a810126b61c4c394958b29e6086c106901d00f740bc87b8fbe804338a40109029204a0f6c0048f15028601e47a08101000a013c248901b0086036c747809701b2123c39086f10dfe4074395870f0fb601fc09680c5205a129c078807b205e111427090190b6e16d418685550aed03c600b815900123c541f3890b0ac6340411788a51ff9036e00b8089833a40b2010d029204a01e47a0801702b2002478a8209011238cc248901b004240bc485901d091e03568168093833a3a3a044d0290112101c248901a8113082400b80091e2a40940a180791e8204040ac902d033a406474780891ffa28ac184902f1bf6242c0c24089802e0de4000827d042607047c982f1003101ee05b80a480f3014400b4005802e)) (q (ReplayFast.packedGroup 6 0x3fc14980470336070c00180f1086a0064019946d05fe0dd417e40038332001407f8293008e064c0cd946d01e210d400c95eb0556043c00185891e6e098c1998fde800710d4a3685ed0556000c1998f4c8007035c001410f9cc2481c19982631d1503fe07f8363033603fc1ba80c909a2043c86b8c04821f00140cc819b008e03fc1ba84d1021e04463169310821f032400c9381086a043c13e874e821f3a1472882d31cd5041e2f4968a81ff03fc00281c5020a07fc111801e820b4e04087826481ff06642b440fd86c6001a07cc3530466001a07bcb9101f22e0c07b8b970ef62dac8da8b79088a2e3c1fd87b7172503e607b8285172d03de07b80fd105e281c07c932917262d440b5814516d503f6840965d172503e65ca888727e64abc5a840f78032281a07ac1891efd03ce1958329004d03c62f18e7504f239fa076c5f7049a092c0c5401b8036215a071c0e306ea4242071c00506ea001c071832901da03aa077c693211a147c2908cab09ce13a486d40ed86ea2724114909b2ace55ec369854a81d7023c11882290d5e0d4429b855b2796114ca7d40e985e20992071c15f065a0dd4002831901c61abc0748679000e1b542b49413178206744cc8625207e3d3435a83331436169442b40e982be001419680e30d5e19e434986d5086a06349a288410dea4fbc42b40e3abd64bac9538195086a111c54140db892a052c34640d9837a28da06ac293150610d2069c59301210346238856c8193006404740c784320c9205bc241068e02dc07782412a2e007c0af8229255e0cb205bc0b7003d0316531948514e902de120943904ca073c89f40b1a1d2496408490a2815f0064347849f08ea11cc00c81f506c613f4aff82de815b0d6400340a98d26097cb2e40978cae2842047c9eb011e27ec4fa809713ea06f430789e8812f49d44fc409593d6023c4fd932913f249d44fa4093aaa244bc227408f93d61dec4fa8011011e02fc1398336811f279404784350ef627b44fa84450c3646d44f983fb07621e34308408f8ef627b44fa844521961a9c059844d13e502261ad801e810f28d40de8a76810b118c45f407f8a4e05ba034c2f100d101ee33081e480f319f44ae407387fa502a01fc6bf057100ce336827a803f0df4002837e80170d4c1354005801646d41bb8005003e071c14f877b00e2029401980190d12008401f8b9f09362e745c08b730762046a01fc353143a2d2c1538b548067002c3bd8305236a007c5048a010762283485a8a0f053e0ab40578a0b0bfe0e2a005c07900324abc344807900320b2c0e1803306ee001400f81c706f20ba415682b300ae10241e5803f06a6002c5ad403f91da23a45cf91c720063c647e28141041e53bc228903900e6023c01f80208017001414f835305562d5431380211192231403e800b0b2603ca03cc1c300660ddc002801f038e0de405f8a1110a2213c03c8a0f00f627f40328351055a0acc02b818d0812282c1e590031e323f140a0820f29de114481c8073011e00fc506407b803e283c84d8a0b02ce0ee203cd329003e284403c82ad031901e600f8a0d06ee431c503829f27e2282a019c2ad0066066c0c8801f1422063481f406593fa27941a88a0e80931f1c53e403386ee00140c9819b003200cc98c8261006d00ce0e381530032064c0cc819b06ee0de402482fb1c0219b416181dd055a00cc13d4049820a071c0a981930332066c1bb8379055a015c019946c806f33d47a6403380321024adf916920b2061c1dd8028803f071c1bb837903660a7c00f81590066006402482ad0d12015c2048005006e51b40cd877b00de11c4279969300ca0d145468605096a00fc460859300f901960328079143a0d4c0b581ef084a333203cc1f11f8a212c1b7836911b23002037c2a906a60ffa032cd0b207d015623884f3077a3582028d011060e3f52024c0c30065010e692903e8067007c1bb83790066064caf48055006d00ce032801f02b20ddc1fa803306f20ab4024840900a100ce00f815906f2134409480370066010a032d1b5003e05641bb83790ef651b401b822104061fa486b80331f7900de14a8178803f007c1bb8379000a00dc0328295032601bc0c08f35060e3cea037c379006e019414a8193213601ba038d2cb032e4cf2037c37906ee00dc6898005003e01e48da90b5055a10d42ad836913ce287416b82cf03e2572c4194065806e0ddcb14806f00e244fc0328079855a012621a84ff009101c60e9804280df0ddc1bc801900ab0ab42044037806e065c81f403780aa007c1bb800506f2400c16781c7006e011c78c85cf0946019428b903e80cb46d415690d480ab0de4028c179008f066c81f4043855a35ca020c1bf1991007e00f8edd06f20c1c76a401f9d9a01041bb8379003e010c76e401f81ea054c72682210336006420482fb1c2219b4334867304f60ef400f84d28087010c023404986d22892023c377000a01040c98eb506660de476a9629068e0bdc76482cd13cd010e156938080833b747588379016100fe801903b0d62410201ec66114b900de7a181811db900d627b805680432e8c1a98b56803706f409c40178c3a185c56f400b8b4a1864301869325624d748f7807d047620dc41a882f07ae084c3ff87ed21020b6c56586d901ca053c166800b06de24a2004c3f31a01001e0018005012a) (q (ReplayFast.packedGroup 6 0x6641098d35250d01f630c80c1109e2144504859b2cda01f433c87ed2c120c64349859b0886053c30c911f2c060f44b06820f024234dc072808d069a007a061c33910820d44327919f2141008600c802102e208cc95780ff0555008601080c301d206ec0e0802d068a047c0d981ee823f0a7c98e801881d3006414f8363070200840618285068a00641b181b301d203fe1a9800681d317fc5e284450a421f843ef87ff0dea21cc958960e80430064957802102ca06ec1b685ca804300641b1800706a62ffc1a9801906c60a7c1c0801f038a070c36e802101b60efc95a40e394a2030c00c81bf17a60d4c0748ac501c620bc86186f316fd03a661f81bf17a60d4c00c96ab22ae504c41c920318f902d62ff80b481c706fc1a992b1266631f4853848481ab451c37a9118805b4a5c28c88c70a261b9ca24827f236a0a140e38247005a14c41e3843501aa29b40f88a4111fa251c7ea40d58a3209fc505402d848e14f401680ff14ad00b60ef9579035600b4a9b40c5870206545414097812e29f205ec3630aa6012453e81890c0619fc19187d0816300945a4405185862c7a012c025177202c45098bb3226a047c42086f50ed62bdc028811f0cfe2a2203cc68b00f102c65da82ab176600945dc8399023d0246288827680d311ac88a87d30f7e02449b388191055009608f8bb50cf22ecc2ff8ba90ef6512c2424009838a071c004802502b202c400884fb2506123431f848b09be007c18c8069031a293c53a8a4114da15ac33c80c50ac902c6a858025017e0024245815909f618fc1f2801f00c2272407690fd016101860028305005e038c53a847f04d900be0c482af14f9002601283751bfe121ca85819d032e001406a800900023a9481e90791e9640347c1821d1b390096113801f044e071c00c848b000a009417880f307de121c4318e7b0172204a012c487044a03a4b28822702b202f40168129090e00bc121951d09be000c0d8846704520bc4172832900c22a04133957b044209bc2ae84af1f0616fc2fd858d0d2229d40a28025047508a62338569045231143a342299d3a0a5c2df882881d3089c00c80e9003d089e24392470932000c00c800506b90896244851120ed088e47e8104844317842fa8266843f04e415e9260825b06dc0968153029616f48594219a8a2042a020d0b50081005e85a801680df42d40374021a16a0082032d0b500c9021e85a8086842f42d426c4213a16a1c42106d0b52dd104de85a8136841342d441f4207a16a0ffa102d0b50949021685a8084840742d425a4201a16a156a0ffd0b5106507ee85a8bf483ef42d4b7241f5a16a566a0f9d0b523b9079685a89ba83ab42d44df41d3a16a25b20e8d0b5178d073e85a8c40839b42d453d41cba16a32fa0e4d0b51865070685a8c68837f42d464741bba16a2ff20dbd0b5194d068685a8bd4833342d45074191a16a294a0c7d0b514e1063685a8a76831742d45a04189a16a29fa0c2d0b516e5060685a8ba682f342d46644173a16a2e8a0b8d0b515c9059685a8cd482bf42d4626415ba16a317a0abd0b51575055685a8c0082a742d46454151a16a32ea0a5d0b518c9051685a8ae0828742d4636413fa16a334a09cd0b517f104c685a8c0c825b42d4617411fa16a2eda08ed0b518ad046e85a8c7e822342d4534410fa16a2faa085d0b50a1900260b08008806b13e401a4107a7de20dc3ff87b30bfe111494c881b0ca25862082ca27037a2902080c51705cd03fe0ab81ae80a748fc0ce8e24809f014c02784b281fb042c164831481d703ac53a40f181e6007a077c14d07a210ba075c1bd146501e63f687690cae576c03c40d986a603f2025c6c70d92191c32485cd00960cfa06bc5930b4a125407b40c78c062992054c3fb07622cbca2c408d8bfe07da03dc019017d01860b1863e80ab02a407b4051a8262eba023d6ab2996113a021c641017d006e00d80d910ad00ce019801f006600140e181c50086011c00c93c701a9011e003877b255e1a242b48047150601bc06a4047820a2a02021c0330ef6010c046819d000a000c0e181c5008e006434784f309aa37a41dd920b26ca0bc40fc875704c9011e0ce80330ef6010c04681c30006071419680db00aa03148d64043800e00140e181c5004e03cc1148019016e0994a8e809b102608f430980430da220cc07596e8808708c41148005016e09940f38857297e09b2019c033033a065c0e3823306ea000c00281c3008607741b3800101aa011c138805109e60184238850d06c6032403d8165060203142dd842680f741240944061a07a3d2c8068f2b1d4a040406b829880a30014019819d000608cc02181dd0222011e00280d500aa0812021c08d006606740cb81c7046602fc3bd834d000600140e181c5103a0d9c06a8d010086290453c839714ed010e06a821f0ef6128c1368fff1b5e3e5c021810700c207ec03d8567018a572483784451331010e1ad81e680670d9c0028375000608cc0e380bf0ef6000425181b3116e3cb481f90110086031c10c80331422213c507867d01dd00ce1848141047d000e0018199000a03fc14980470326066c078843500321a3caf580330ef642a403780068067064c0cc800501fe0a4c0cd804701e210d400c95eb00060dd41b2877b07fe212c00082071d4e3d340288d9d19562a52001c199000a) (ReplayFast.packedGroup 6 0x11ac1028d52802700f40118013003d008e01e89c900ba51a401a802d004600e401880710ce64502018c03d28d22724011803900ba0e7c9f44023807a272402e8035055a00b422e8043086a40d4018944928d206e404780730252020c6b980cf004501ce80f8ee91ba636a416a8d091f3100f601a877b002900d600f803d006a058c957929c806b00f401a801f259a4d2c6a59176807b00d415681e7207900d6156801f002600540f3803502c613cc02b4035800a02441d080a105d6100400280a11eda40ec81f807f029a1c2471b4013856a0174239822d259a4d2c6a58013021601cc1cf803d02c625a2009c005006a004a044c5930b4a586a043c681020d01ee00f802f070501c61c9858680d700cc00a402f80f608cc043818900f6021c044806b0466024c017809718f20cbc0384097869a19e4ada88370ffe01ec040829f05c1024e119807b14f900be25180a500f6021c119802e80e301c45f14089846601ec53c4087810e0d6c53a869304660ab41b180a90869021e119829f069a02fc30c80870bfe41848a88a42810f073419080872cba024c222884502221ffc67b9112810317fc1b18019031101ee3bd807a80d701aca20807b86b608cc00a407186b201ea035c3630032023c1ad82ad01d210d40f38857246e084a030c033001100a600280b6801300a400a80090111014e50e8bc30e722f42014c00900320d8c00f4009838e3c140198161188a0a6c4b48053012e0dd4052800900c201ac5ec89c928d205d40c3400980e20dd49cb83eb02c2311414d896900a6006400489c901da43f2004d39707d60024057847b00320014003800302c2311414d8969017a01cc0148051010206540cb8967270223f454182d8817b02c41a9813680e3014c9cb80a507d6311414d8009012e1004035810b015d01ae0b0896900c22f640ca81970445014e8da83c70012025c0b0939707d60524002800306ea01c46ed8015015e11ec0298197017a014408582c105c6069a029d39707d600240388015015e3114029829b236a0f1c37485dd0182065435d88a900d503060d8810b2582051a05ec47b032e045c08580730051025e11883f303b901ae7ea8ea71e5a3bcc83d84c320da4174108813d00d501e6686834080c7451c37a916b2229016e0b5969f0097443402540558a0a005600a8304809329f41b1805514d6001c07286130312012421a92d303ae11e2024ca110d3203a415e836300aa29ac00380e5080201240c486790bfe21fc30e80bd0a0e44cc470823b26ba02fc15082a308da13a42738da480ab062433c85ff00c603a200ac055002a29f453c805b06c6001c07290a700aa0054251837b14fa29e403c80bf09c206242ff8049047501e602a801514f229f402d8363000e0394251837b214e141c05e8a6a80c7504c21a8a1103ce0af485380e52d0d016e00a805514f229f40c480e9011e0834aaf883500b6012430680791421016e02a8015031203a4047955f106a1fb404b40298c264aac02d8028802b03a40318435002a03041b6869d0c4e1b64420805504260ce404783632b5103060748063086a0db434e86270db2210402a82130672023c37a88450ffe0a7c42b85ff12f2164c24a92b101ee03045334015817e1a740748063086a0db431386d910821bd442187ed108a1ffc02a80a906c6084c42b85ff01864ac453381e9002a04940404015802a1282061c69d0182138406b8442815303a404787bb040201940ff406380aa084c07480630186023c1b18569263e067481f406380c603a41b589311401018e109805580c603ac01691b5017e015453a8a4114da138447280d314c90156031802d017e46d407485ff1c7e01545218a6f088a15140548cdb066a2a4202ac0630bfe00b405f91b501d6100433c869709c2015436288350fda1acc2cd838881d7128c0758105005a02fc22e804309c2176c296906481a7034c8894063864200b405f91b5031e0634043844507f6047c03194110221047e350834a818f17fc06340ff892a298a074c275144219e40748a130c0e03fc5128693143e1864072944c81ff03fc01680be81d3288413a811f01d2289402a8a1e823f287c07f80bf023e0a14512411f84ea17bc51040ff81fe289450f817f016209d450a811f0d0219fc04790a71435047e2ff944b020e0dc418240ff84ea287c2ff84a881d3288408f8121011e210437a88430fda03a407f412190821bd413a90a70cd5047eaa88a1481ff286c889859303b503a6958827481a302ec013405580ca023c02a80bf0cf24fbc41780d10bfe03a441a87ed106e1fdc072834d0c26429c51e85a50d4611e418281d725a64a8c4db40e9a2e60fec88a85030ca20cd416e40d18d1e0cc450a806901a20c1202ac055142a49d40168a2480ab17fc01680e500ca023c1a68507214e01545088a6b0d3202f202ac0c100a903960de8087020a19e4032808f00364fbc41b87ff01ca0a1405f40e5889e3ae4afa8a2c80cb03941a88065143a03a43bc81f681d34a8c50a867d08460c12072c065031e084c01680bf254606441aa8320811b1a2c1d483a70266125a032c2cb01ca0b2c2b780e9011a07dc33e95cb03da261c21a81f100c903a633e85ff01d24accb0440e98596039618d8064811b063c2cd80e50c320664046808f06361ad2072c18f0b3619f4047808d8daa)))) (q (q (ReplayFast.packedGroup 6 0x4c071805500620fec30d944b00c6111401d867f0f5e10cc1d890a7196500c6071846b0bfe31745e285450d422b240598015214e00c201cc0130072015401c88c7068900e68da800d00261dec6b285ff01c611ac01e83fb0c36512c03180390c8619143d787bd0fbe20340278a91086610dc28e812f10e6206c1e883b109c60d84217403d8bfe038c028803d1789014666d89af181500c6018944b00960efa018cbc518aa19fc280400d8026014402992a3001a09fc0e6400d8382004c0dd800d02e208dc00d90a7039a072c01085430bfa0bb2006d2a30c561a9c00986bd0a464c0446e81fd001a097400d81a3034a00c2029c02d00a2004c02985fd0396429c00d4053868a07040bc8051002606ec02981710c5e48a414e80e280a70fec0bc85450962202c102887280a307240e0805102f200b41a285bd0ef6038a028c1c103921a9c31592a306be038a020c84b00a2059402081e502e6005c0b881bb03aa07cca2b8d3503e2202411b82bd108a210c2c9859f03f6060c0b690bd0eba1db424a8283062e0c4405982a302820b44147962a80a3014400d805315ce2ffc665804900420d4c31140538036212c4ac9457108a1fdc029810314de10d469a859301fd014e1558a1d2b56583c69a405190962e945ab895902062832026c6932c45011620a8cf88087004c00d4025a55e006401240299956290a012c013007e00a4012403f86c60d6c00d402781ba0384711401b8032032400a80e900860d343bd801b0a2202fc0118027007e084c07486810bfe246c5fb864d0a9100fe1a6887b10fe06240408a470d02035430d8445016a35445f7880d0c7218f407080ee804f0aec1348189010e291a00dc019002a010c03580c9069a03a43bd8023009a10d411e82ad0426266400d8ea10c3620bc840803f09e2082c22c843b08b6011465a8135004e392c9a182f900fa11fa01fc0bf001e01ec01f8cf8809b03a413881e72132469c41d884900463a840c49457033101160d58291080a04543804043800e008c00c80c901d20d4403281cc807f0524b4a8464807719e434080b2802751248658013255e011201cc06322e100d6207810a802709c495792cd06b646d484d9123003203141ad801280530d6c014403188ea0142011c023038e00b428c80910a0a00541ad8025806a0e02011c0230ef600e2011ca75004a00640188a790032008c33c803b007e48ec958933f25f20d440b3909b008500fe417908105162d4a01dc03b105e420468a8b528077008c95892db007500c653a869319a22e82012d2af10ae008c53a802501b22fea012c0230cf21a4c847969f17862d5401f89330062009201fc023264600fa025c3fb06a605ac02595a280872f9c01880b0807f08d40114039807e029401c801514ea010c0118679009a151c00540438046010c5e8404d94ea008c1a98053008701a45e14039a55e029453a8019149e290401c88f70062010a01fc04d14f2323400c802300b600fc4d78353255e2fea02dc0190046180c33f92b10a0220bc5fd917300b90136011804d149e0064029805b015a2f42029c01900460d4c9578bd0809b2084011403f986200c465e403d86a6005201dcb0900622cda01cc023018e02545278a410d02512c01140318d16182c85283a90062429c01d81e3007a141c01f847508e600ac01c81f9017210a44358f4506b601c201fd113075200ec345849d07e600c401e8507214a078c2a98e97272e18fc09d803f0af21a9c2bf80530a2e00e42098ef320ba414417380fb009900fe01d803d0a0e444c1d4868b093a00c431f8dad07e6369c14d9397214a3a5c0f190a7007e10ac02980b90bd218ac316857b062a145c0678187022606a201fc03f0071014e01d803d0a0e444c018863f1b5a429c852842b081a098c039403da14a078c09989ac8077046485380312226164c1d490a500ce022c1f983f107ce16e40468507007a43b4084807510da075c26d803b004600544af805280eb098c129834900e708040034067a14a078c889822b07521a2c03985070266125c0ae80d100cd01ce88990a50456170c0f18031214e1a2c039803f007a15ec0be807080e7444c852822b0b8615bc1d484010d4e15fca368517007a417482881230f3a13ec0ec403f807e01c600c8014807b42940f183a9035a0334179403b96462cec39c8b168063429c0188471214a444c11583a90d1600ec24e803d0cd21aac2e1808b21da090426d403d875211c4345803b093a134435f911324aa00fc18a92fd01160b1406f857b02f900ee35f82b108e24294889822b0752182c34584f309ea3a5c01386ab007e0c54162803b00ea05f4a2e80bb273650e471c8343015500c685380312226429434583a9214e00f49518e96807b11c424e80310d7a1aa407e40318046006406480e914162fdc53c4023831a00c409f802302961aa400c922924c209140a2813903ea08dc03c4031831a008c0188139003249841ac92eb00ee20f40a29231216500c62e49260804749840188023027d00c60188153007a05141b7894122ae063400c805d88ae57aa01ec03125d600640c64031804604fc0a9813906d6087c1ab818c8047054c01681b7004629d410b814b00621a94ac88d490fa60eb43f693150f06164c0c590c10cf6429c0a84031841223da011d0b30296054c0168217025a) (ReplayFast.packedGroup 5 0x78417882df0216184c014802b262500a601f800b000a003c0128019095a40fc18c8007000200840088084804f06c4abd82650da6026c2f882c6804b00fc00f400f804a002c0c9803b004e003c002803320da111401483e71565009e030800a801f002c0ca8193004e003c47e84d50053076401440278016006400ec1c501e1003e0058375001606540c9800500021a1415286da80170064005931f0466007c18c8007255e013c08590a7001e01bc00e8011010a006c2e58237030201e40a1401d90960cac3478041004200046e18057185a3652007c00f0016145a00dc10f11420552008c64b0cf232ac1a98835011201349b4400b801e00649578049009e1454085800d214e004400b864b0cf220d441787ed22e6002c5dd86a3177d005e00b81d08023004422288f70236011c0d040118c9619e45f7883709c21ffc227804b1799003e012800f0076004401c8cfe8023003c00d804f0216100420a841d013237f417a803d05de338c7248255073a3d340a7817b1ede3d5c1eb8215002225cc7b8801d004e00bc000401180be399c12891f10e1658c2007c03b0022003c01681df19f100b60078011009e121c960802c801f0044051801b009e48fc0658035090e37d4202810b2a0e039c02184f3001e13d402c40438216040435684132c0d00d60cf803b009e33e46fa957f006a25cc22e804308ca100420a828907e200040138f7f20f6414482e81eb04360072008c405277a00440278487035e043475b809d001e027a008c011009e00ec0858045277a006c67c93652afe05dc72480a7272601ec257837301ea001a008c04f0076042c022801b0d1e004402984871bea00b42a086ab007e007c02883a480a7013c01d810b008a006c3478cf91bea06bc03d8dad089230b4905404589060112008c04f0216006c008957f083638ec6fa93650b0a0b9c0938a570ef618c2008c04f021600ec00d8cf9007237d40288011001e027c00f80bb01e5004600d868f002200b4356854080a3022c2798a56809f009411983c3087201b45b14049804a00ea021c41b05d500ae0858219017200aa01ec00f2e0d00ee20f8345040600ec5f1802324ea2ef201dc34501f2080a01ccdff19f100b600a803f013d00a65dd81cf16ce0c4c621401580460054012801b0ef6012401685ff22a200a2016c77b004a084a00ac0250029005e006802d08e21aa428a92a324521b8c0ad801702ae17742cd803929ee135c1d6910507ca137c413811d0d16573201cc12b030a0af4762402d801a073c0c2802d02be13840e7846b057a1a5c36f811d0b5604c48538042806300fc003400d8ef600e48da800d0bfe)) (q (ReplayFast.packedGroup 3 0x1bdc00581b30a3e138428a8bba800b0004009803b0c9620e437b800b03661114290400391ee0682000c00b0032000c11981970336067400392f3007600140008033038a070c030801d003e0f2c18c800f0012007c18c805f25e615a406d8085040e3d0c81d801b1e320a84151816909d213840e9962a801f0044004c56900410016002800a8007000c019800a8007002c00480030032542c0079077021610549b2802502ee029c002803f1e890096001800b2a16006483b810b082a4d940da80ed254d003eabf90768013000c004816f20ed002601b80308007002c0198009000600140078df500321a3c01f8025004e) (q (ReplayFast.packedGroup 1 0x4c01d80050012111400581b30ef607bc00140098002004c00b40058002004c1a9800516960024952877b143a0c0c5dd40098002004c01d864b1072) (ReplayFast.packedGroup 0 0x150046000428c8505000202440e380018466000400680070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32455 : (runProg 6 (evenMask 217) (s32455,get4 s32455 0) p32455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s32455 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7703 u95 95),(R u1 Z4 1)⟩,⟨Z966,(R (R (R Z4802 u78 78) u91 91) u103 103),Z966,Z966⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z6725,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4048 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R Z5193 u91 91),Z1146,Z1146⟩,⟨(R u106 Z2169 106),Z5806,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2953 57),Z6980,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4398,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,Z5338,Z1340,Z1340⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6078,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3353,Z7220,Z3353,Z3353⟩⟩,⟨⟨Z658,(R Z4658 u120 120),Z658,Z658⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5479 u91 91),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2648,(R Z6414 u95 95),Z2648,Z2648⟩,⟨Z3595,(R (R Z7488 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,Z7757,(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z4823 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,Z5691,Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z6791,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4254 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,Z5230,Z1189,Z1189⟩,⟨(R u106 Z2188 106),(R Z5844 u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3013 57),(R Z7028 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4489,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1415 u32 32),Z5385,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6162,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R (R Z7277 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),(R Z4693 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1744,(R (R Z5505 u91 91) u120 120),Z1744,Z1744⟩,⟨Z2674,Z6494,Z2674,Z2674⟩,⟨Z3647,(R (R Z7566 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2035,(R Z5723 u103 103),Z2035,Z2035⟩,⟨(R Z2885 u64 64),(R (R Z6873 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z291,Z4310,Z291,Z291⟩,⟨(R u121 Z1270 121),Z5280,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z5861 u124 124),Z2224,Z2224⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),(R Z4533 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),(R Z5413 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2506 u128 128),Z6250,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3470,(R (R Z7361 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R Z784 u32 32),(R Z4724 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1813 u103 103),(R Z5537 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2716 u124 124),(R (R (R Z6598 u64 64) u95 95) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3721,(R Z7599 u95 95),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4028 u78 78),(R Z7834 u47 47),(R u4 Z146 4)⟩,⟨(R u86 Z1118 86),(R Z4888 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5746 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2934 121),(R Z6929 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4354 u91 91) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1315,(R Z5308 u120 120),Z1315,Z1315⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3254,(R Z7149 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 Z1535 86),(R (R Z5450 u91 91) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2601,(R Z6334 u46 46),Z2601,Z2601⟩,⟨Z3545,Z7429,Z3545,Z3545⟩⟩,⟨⟨(R u86 Z895 86),(R Z4782 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1848 68),Z5570,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z6678 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3761,(R (R Z7651 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R (R Z7722 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z970,(R (R Z4808 u78 78) u91 91),Z970,Z970⟩,⟨(R Z1945 u46 46),(R (R Z5659 u103 103) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),Z6734,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4210 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,Z5207,Z1158,Z1158⟩,⟨(R u106 Z2176 106),Z5810,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2979 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4409 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R Z5359 u120 120),Z1347,Z1347⟩,⟨(R u106 Z2386 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3373,(R (R Z7237 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z666,Z4666,Z666,Z666⟩,⟨(R u1 Z1668 1),(R (R Z5491 u91 91) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩,⟨Z3611,Z7501,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4840 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R Z5699 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6826 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4270 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),Z5234,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2197,(R Z5849 u120 120),Z2197,Z2197⟩,⟨(R u121 Z3037 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4501 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1431 96),Z5389,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2484,Z6178,Z2484,Z2484⟩,⟨Z3425,(R (R Z7286 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z753 79),(R Z4698 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1755 106),(R Z5521 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2679,Z6514,Z2679,Z2679⟩,⟨Z3674,(R Z7575 u47 47),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R Z7805 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4869 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,(R (R Z5734 u103 103) u120 120),Z2040,Z2040⟩,⟨(R u57 Z2918 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4315 u91 91),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1282 u91 91),Z5292,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2230,(R Z5866 u124 124),Z2230,Z2230⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7094 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4540 u103 103) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z5419 u91 91),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6274,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,(R (R Z7391 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z811,Z4730,Z811,Z811⟩,⟨(R Z1817 u103 103),(R Z5541 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R (R Z7617 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4036 u78 78) u120 120),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1125 86),(R Z4892 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2083,(R (R Z5750 u103 103) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z6953,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4361 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1320,Z5312,Z1320,Z1320⟩,⟨Z2261,Z6002,Z2261,Z2261⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7159 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z605,(R Z4610 u124 124),Z605,Z605⟩,⟨Z1564,(R (R Z5457 u91 91) u103 103),Z1564,Z1564⟩,⟨Z2609,Z6350,Z2609,Z2609⟩,⟨Z3566,Z7451,Z3566,Z3566⟩⟩,⟨⟨(R u86 Z908 86),(R Z4787 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1857 68),(R Z5574 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3775,(R (R Z7672 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z4812 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6746,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z175,Z4234,Z175,Z175⟩,⟨Z1174,(R (R Z5219 u91 91) u124 124),Z1174,Z1174⟩,⟨(R u106 Z2180 106),(R Z5815 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2999,(R (R Z7005 u46 46) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),Z4414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,(R Z5366 u103 103),Z1363,Z1363⟩,⟨(R u79 Z2434 79),Z6114,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3384,(R (R Z7247 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z678 u46 46),(R Z4678 u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5495 u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6446 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3633,Z7520,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7773 u47 47) u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z4845 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5704 u120 120),Z1984,Z1984⟩,⟨(R (R Z2857 u103 103) u120 120),Z6846,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z249 u22 22),Z4291,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1216 96),(R Z5261 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2214 u47 47),(R Z5853 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3072,(R (R Z7052 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z517,Z4510,Z517,Z517⟩,⟨Z1449,Z5401,Z1449,Z1449⟩,⟨Z2491,Z6210,Z2491,Z2491⟩,⟨Z3441,(R (R Z7306 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4705,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1782,Z5527,Z1782,Z1782⟩,⟨Z2684,Z6550,Z2684,Z2684⟩,⟨Z3683,Z7582,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3991 u78 78) u91 91),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z4873 u78 78) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2050,(R Z5738 u103 103),Z2050,Z2050⟩,⟨(R u57 Z2926 57),(R Z6898 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z334,(R (R Z4327 u91 91) u103 103),Z334,Z334⟩,⟨Z1301,Z5297,Z1301,Z1301⟩,⟨Z2235,(R (R Z5870 u120 120) u124 124),Z2235,Z2235⟩,⟨(R Z3208 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4546 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R Z5425 u91 91),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,Z7398,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R Z4772 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R Z5555 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z6654,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,Z7625,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4040 u78 78) u124 124),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1129,(R Z4896 u78 78),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5797,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),Z6965,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4366 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,(R (R Z5323 u91 91) u120 120),Z1328,Z1328⟩,⟨(R u106 Z2269 106),Z6022,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3323,(R Z7170 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R Z620 u15 15),Z4616,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5461 u91 91) u103 103) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2623,Z6377,Z2623,Z2623⟩,⟨Z3579,(R (R Z7473 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z935,(R Z4793 u78 78),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z5578 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3784,Z7680,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4819 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z5679,Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z187 1),Z4245,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1179 u95 95),(R Z5224 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2184 106),(R Z5840 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3003 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z440,Z4420,Z440,Z440⟩,⟨Z1394,(R (R Z5370 u103 103) u124 124),Z1394,Z1394⟩,⟨Z2454,Z6142,Z2454,Z2454⟩,⟨Z3412,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z736 79),(R Z4683 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1735,(R (R Z5499 u91 91) u120 120),Z1735,Z1735⟩,⟨Z2670,(R Z6482 u47 47),Z2670,Z2670⟩,⟨Z3641,(R Z7553 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R (R Z4850 u78 78) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2003 u47 47),(R Z5718 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2880 u64 64),(R Z6859 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4301 u124 124),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u57 Z1239 57),(R (R Z5265 u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R (R Z5857 u120 120) u124 124),Z2220,Z2220⟩,⟨Z3076,(R Z7073 u95 95),Z3076,Z3076⟩⟩,⟨⟨(R Z543 u91 91),(R Z4528 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1469 u61 61),(R Z5405 u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2502,Z6226,Z2502,Z2502⟩,⟨Z3455,(R (R Z7342 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4720 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1790,Z5531,Z1790,Z1790⟩,⟨Z2695,(R (R Z6568 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3696,(R (R Z7587 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4002 u78 78),(R Z7824 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1114 86),(R Z4884 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2067,(R Z5742 u103 103),Z2067,Z2067⟩,⟨(R u121 Z2930 121),(R Z6914 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4342 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z5301,Z1310,Z1310⟩,⟨Z2239,Z5958,Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),Z7135,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4594,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),(R Z5429 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2581,(R Z6314 u95 95),Z2581,Z2581⟩,⟨Z3505,Z7415,Z3505,Z3505⟩⟩,⟨⟨(R Z885 u22 22),(R Z4778 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1834 4),Z5566,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z6666,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3741,(R Z7640 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4044 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1134,(R (R Z4900 u78 78) u120 120),Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z5801,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4378 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,(R Z5329 u103 103),Z1336,Z1336⟩,⟨(R u106 Z2281 106),Z6042,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3339,Z7191,Z3339,Z3339⟩⟩,⟨⟨Z653,Z4650,Z653,Z653⟩,⟨(R u96 Z1649 96),(R Z5475 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2644,Z6394,Z2644,Z2644⟩,⟨Z3589,(R (R Z7482 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z942,(R Z4797 u78 78),Z942,Z942⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5582 u120 120),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2752 117),Z6716,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3791,(R (R Z7687 u64 64) u128 128),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),(R (R Z4804 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1925,(R Z5654 u103 103),Z1925,Z1925⟩,⟨(R u53 Z2758 53),(R Z6728 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z168 68),Z4190,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,Z5194,Z1151,Z1151⟩,⟨(R u106 Z2173 106),(R Z5807 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2955 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4400,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1343,Z5339,Z1343,Z1343⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6082,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3355,Z7221,Z3355,Z3355⟩⟩,⟨⟨Z660,(R Z4660 u120 120),Z660,Z660⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5488 u91 91),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3596,Z7495,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R (R Z7758 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z4824 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,Z5692,Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4258,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,(R Z5231 u120 120),Z1192,Z1192⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4490,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1418,(R Z5386 u120 120),Z1418,Z1418⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6166 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3420,(R Z7279 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),(R Z4694 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1746 106),(R (R Z5506 u91 91) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2675,(R Z6498 u95 95),Z2675,Z2675⟩,⟨Z3649,Z7567,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R Z7800 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2036,(R Z5724 u103 103),Z2036,Z2036⟩,⟨(R u57 Z2914 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4312,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5281 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z5862,Z2225,Z2225⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7087,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4534 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,(R Z5414 u120 120),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6254,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4725 u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1814 u103 103),(R (R Z5538 u103 103) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R (R Z6600 u64 64) u95 95) u128 128),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3722,(R (R Z7601 u46 46) u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4029 u78 78),Z7835,(R u4 Z147 4)⟩,⟨(R u86 Z1119 86),(R Z4889 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5747 u103 103) u120 120) u124 124),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2935 121),Z6934,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4356 u91 91) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,(R Z5309 u120 120),Z1316,Z1316⟩,⟨Z2249,Z5978,Z2249,Z2249⟩,⟨(R Z3258 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4606 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5452 u91 91),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2602,(R Z6338 u47 47),Z2602,Z2602⟩,⟨Z3546,(R (R Z7433 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u86 Z897 86),(R Z4783 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1851 68),Z5571,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3762,(R (R Z7656 u46 46) u95 95),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R (R Z7726 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),(R (R Z5660 u103 103) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6739 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4218,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,(R (R Z5211 u91 91) u103 103),Z1161,Z1161⟩,⟨(R u106 Z2177 106),(R Z5812 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6998 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4410 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5360 u124 124),Z1349,Z1349⟩,⟨(R u106 Z2391 106),Z6102,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3375,Z7238,Z3375,Z3375⟩⟩,⟨⟨Z669,Z4673,Z669,Z669⟩,⟨(R u1 Z1672 1),(R Z5492 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R Z6434 u46 46),Z2661,Z2661⟩,⟨Z3613,(R Z7509 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7766 u47 47),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z4842 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,Z5701,Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z225,Z4278,Z225,Z225⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5247 u103 103),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2198,(R Z5850 u124 124),Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z7038,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,(R Z4502 u124 124),Z493,Z493⟩,⟨(R u96 Z1432 96),Z5397,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2485,Z6182,Z2485,Z2485⟩,⟨Z3427,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4699 u124 124),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1761,Z5523,Z1761,Z1761⟩,⟨Z2680,Z6526,Z2680,Z2680⟩,⟨Z3675,Z7576,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3963 u124 124),Z7806,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4870 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,(R (R Z5735 u103 103) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2920 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4316 u91 91),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1288,(R Z5294 u120 120),Z1288,Z1288⟩,⟨Z2232,(R Z5867 u124 124),Z2232,Z2232⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7098 u95 95),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4541 u103 103) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1499 u95 95),(R (R Z5420 u91 91) u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6282 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z6642 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R Z7619 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4037 u78 78) u124 124),(R Z7840 u47 47),(R u4 Z154 4)⟩,⟨(R u86 Z1126 86),(R Z4893 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5751 u103 103) u124 124),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2939 121),(R Z6956 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4362 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1322,(R Z5313 u91 91),Z1322,Z1322⟩,⟨(R Z2264 u42 42),Z6006,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3263 u95 95),(R (R Z7162 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4612 u124 124),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1566,(R (R Z5458 u91 91) u103 103),Z1566,Z1566⟩,⟨Z2610,Z6354,Z2610,Z2610⟩,⟨Z3570,(R (R Z7452 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z914,(R (R Z4788 u78 78) u103 103),Z914,Z914⟩,⟨(R u68 Z1859 68),Z5575,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3776,(R Z7674 u46 46),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R (R Z7732 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z4814 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1959,(R Z5676 u120 120),Z1959,Z1959⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6747 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4238 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1176 u95 95),(R Z5220 u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2181 106),Z5816,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3000 57),(R Z7007 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4415,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,(R Z5367 u103 103),Z1364,Z1364⟩,⟨(R u79 Z2437 79),Z6118,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3385,(R Z7248 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z732 79),(R Z4680 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1706,(R (R Z5496 u91 91) u124 124),Z1706,Z1706⟩,⟨Z2666,Z6450,Z2666,Z2666⟩,⟨Z3635,(R (R Z7530 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4846 u78 78) u124 124),Z1018,Z1018⟩,⟨(R Z1998 u47 47),(R Z5705 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2871,(R (R Z6847 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨Z250,Z4293,Z250,Z250⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5262 u103 103),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2215 u47 47),(R Z5854 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7064 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4518 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,Z5402,Z1450,Z1450⟩,⟨Z2493,Z6214,Z2493,Z2493⟩,⟨Z3446,(R Z7323 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z758,(R Z4714 u120 120),Z758,Z758⟩,⟨Z1787,(R Z5528 u120 120),Z1787,Z1787⟩,⟨Z2690,(R Z6558 u47 47),Z2690,Z2690⟩,⟨Z3684,(R Z7584 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3992 u78 78) u91 91),(R (R Z7817 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4874 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2052,(R (R Z5739 u103 103) u120 120),Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6899,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4328 u91 91) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z5298,Z1302,Z1302⟩,⟨Z2236,(R Z5871 u120 120),Z2236,Z2236⟩,⟨Z3209,Z7126,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z577 68),(R Z4548 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,(R Z5426 u91 91),Z1510,Z1510⟩,⟨Z2560,Z6302,Z2560,Z2560⟩,⟨Z3500,Z7399,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4773 u78 78) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5556 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z6657 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4041 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1130,(R Z4897 u78 78),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5798 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),(R Z6967 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4368 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1329,(R Z5325 u91 91),Z1329,Z1329⟩,⟨(R u106 Z2270 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3325,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z637 79),Z4617,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1643 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2634,Z6378,Z2634,Z2634⟩,⟨Z3581,(R Z7475 u46 46),Z3581,Z3581⟩⟩,⟨⟨Z938,(R Z4794 u78 78),Z938,Z938⟩,⟨(R u68 Z1864 68),Z5579,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3786,(R (R Z7681 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R (R Z7747 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4820 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1964,Z5687,Z1964,Z1964⟩,⟨(R u53 Z2809 53),Z6781,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4246,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1180 u95 95),Z5226,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2185 106),Z5841,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3010 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z461,(R Z4470 u103 103),Z461,Z461⟩,⟨Z1398,(R Z5371 u103 103),Z1398,Z1398⟩,⟨Z2472,Z6146,Z2472,Z2472⟩,⟨Z3413,Z7265,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z738 79),Z4686,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1736 u42 42),(R (R Z5500 u91 91) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z6486,Z2671,Z2671⟩,⟨Z3642,(R (R Z7556 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R (R (R Z7790 u64 64) u95 95) u128 128),Z35⟩,⟨(R u53 Z1043 53),(R (R Z4852 u78 78) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2030,(R Z5719 u103 103),Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R (R Z6862 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4302 u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u57 Z1242 57),(R Z5266 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,(R Z5858 u120 120),Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7077,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,(R Z4529 u103 103),Z546,Z546⟩,⟨(R Z1470 u61 61),(R Z5408 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2503 u128 128),(R (R Z6230 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3456,(R (R Z7352 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z780 u15 15),(R Z4721 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1793,(R Z5533 u103 103),Z1793,Z1793⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6578 u95 95),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3716,(R Z7588 u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4008 u78 78) u103 103),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1115 86),(R (R Z4885 u78 78) u120 120),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2071,(R (R Z5743 u103 103) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2931 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4344 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R Z5303 u120 120),Z1311,Z1311⟩,⟨Z2240,Z5962,Z2240,Z2240⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7136 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4596,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5430 u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2582,Z6322,Z2582,Z2582⟩,⟨Z3539,Z7421,Z3539,Z3539⟩⟩,⟨⟨(R Z887 u22 22),(R Z4779 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1836 4),Z5567,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6669 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3756,Z7641,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4045 u78 78),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z4901 u78 78) u124 124),Z1135,Z1135⟩,⟨(R u106 Z2163 106),Z5802,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R Z4380 u103 103),Z387,Z387⟩,⟨Z1337,Z5333,Z1337,Z1337⟩,⟨(R Z2293 u124 124),Z6054,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5476 u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2645,(R (R Z6398 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3591,(R Z7484 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z950,(R Z4798 u78 78),Z950,Z950⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5583 u120 120),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2753,Z6718,Z2753,Z2753⟩,⟨Z3792,(R Z7688 u95 95),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R (R Z7717 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z968 u91 91),(R (R Z4806 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1931,(R Z5657 u103 103),Z1931,Z1931⟩,⟨(R u53 Z2759 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4196 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R Z5204 u120 120),Z1155,Z1155⟩,⟨(R u106 Z2174 106),(R Z5808 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2977 121),(R Z6989 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4406 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1344,(R Z5352 u103 103),Z1344,Z1344⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6094,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3357,(R Z7223 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z4662 u124 124),Z663,Z663⟩,⟨Z1659,(R Z5489 u91 91),Z1659,Z1659⟩,⟨Z2658,Z6425,Z2658,Z2658⟩,⟨Z3601,Z7499,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R (R Z7762 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,Z5693,Z1971,Z1971⟩,⟨(R u53 Z2820 53),Z6798,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4260,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5232 u124 124),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2191,(R (R Z5847 u120 120) u124 124),Z2191,Z2191⟩,⟨(R u57 Z3015 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4493,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1419 u32 32),(R Z5387 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2481,Z6170,Z2481,Z2481⟩,⟨Z3422,(R Z7280 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z749 79),(R Z4696 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1749 106),(R (R Z5507 u91 91) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2677,Z6506,Z2677,Z2677⟩,⟨Z3651,Z7573,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R (R Z7802 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4857 u78 78) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2038,(R Z5732 u103 103),Z2038,Z2038⟩,⟨(R u57 Z2916 57),(R Z6879 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4313 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5282 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,(R Z5864 u120 120),Z2226,Z2226⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7091 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4536 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u95 95),(R Z5415 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6266,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,Z7386,Z3472,Z3472⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4726 u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1815,(R (R Z5539 u103 103) u124 124),Z1815,Z1815⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z6626 u64 64) u128 128),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3725,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4032 u78 78),(R (R Z7836 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1123 86),(R (R Z4890 u78 78) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5748 u103 103) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2936 121),Z6940,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4358 u91 91) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,(R Z5310 u124 124),Z1317,Z1317⟩,⟨Z2252,Z5986,Z2252,Z2252⟩,⟨(R (R Z3259 u95 95) u128 128),Z7156,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z595,(R Z4608 u120 120),Z595,Z595⟩,⟨(R u96 Z1539 96),(R Z5453 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2607,Z6342,Z2607,Z2607⟩,⟨Z3547,(R (R Z7443 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4784 u78 78) u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),Z5572,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),(R Z5661 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6740,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4226,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,(R Z5215 u91 91),Z1162,Z1162⟩,⟨(R u106 Z2178 106),(R Z5813 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2981 121),Z6999,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4412 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1353,Z5362,Z1353,Z1353⟩,⟨(R (R Z2398 u78 78) u109 109),Z6106,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3376,Z7242,Z3376,Z3376⟩⟩,⟨⟨(R Z675 u46 46),Z4674,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1689 65),(R Z5493 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z6438 u47 47),Z2662,Z2662⟩,⟨Z3620,Z7510,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z4843 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R (R Z5702 u120 120) u124 124),Z1975,Z1975⟩,⟨(R u117 Z2845 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,Z4286,Z228,Z228⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5251,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2210 u47 47),(R Z5851 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7042,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4505,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5399 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2487,Z6190,Z2487,Z2487⟩,⟨Z3428,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4701,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨Z2681,(R (R Z6530 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3680,(R (R Z7577 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3984 u78 78),(R (R Z7807 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4871 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,(R Z5736 u103 103),Z2046,Z2046⟩,⟨(R u57 Z2921 57),Z6888,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4322 u91 91),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1299,(R Z5295 u124 124),Z1299,Z1299⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R Z3205 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4542 u103 103) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R Z5422 u91 91),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6286,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4769 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5553,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6646,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,Z7621,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4038 u78 78) u124 124),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u86 Z1127 86),(R (R Z4894 u78 78) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5752 u103 103),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2941 121),Z6957,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4363 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R (R Z5316 u91 91) u103 103),Z1325,Z1325⟩,⟨(R Z2266 u42 42),Z6010,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3317,(R (R Z7166 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z618 45),Z4613,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1568,(R (R Z5459 u91 91) u103 103),Z1568,Z1568⟩,⟨Z2611,Z6358,Z2611,Z2611⟩,⟨Z3575,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z917,(R Z4790 u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3778,Z7676,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7735 u95 95),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z4815 u78 78) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,(R Z5677 u124 124),Z1961,Z1961⟩,⟨Z2806,(R (R Z6763 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z180 1),(R Z4242 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1177 u95 95),(R Z5221 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2182 106),Z5838,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3001 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1365,(R Z5368 u103 103),Z1365,Z1365⟩,⟨(R u79 Z2446 79),Z6126,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3386,(R (R Z7256 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z733 79),(R Z4681 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,(R Z5497 u91 91),Z1712,Z1712⟩,⟨Z2667,Z6466,Z2667,Z2667⟩,⟨Z3637,(R Z7533 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R (R Z7783 u46 46) u95 95),(R u65 Z32 65)⟩,⟨Z1023,(R Z4847 u78 78),Z1023,Z1023⟩,⟨Z2000,(R Z5706 u124 124),Z2000,Z2000⟩,⟨Z2875,(R (R Z6853 u47 47) u95 95),Z2875,Z2875⟩⟩,⟨⟨(R Z251 u22 22),Z4294,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5263 u103 103),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2216,Z5855,Z2216,Z2216⟩,⟨(R Z3074 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4520 u103 103),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1455,Z5403,Z1455,Z1455⟩,⟨Z2495,(R Z6218 u46 46),Z2495,Z2495⟩,⟨Z3451,(R (R Z7331 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z771,(R Z4716 u120 120),Z771,Z771⟩,⟨Z1788,(R Z5529 u124 124),Z1788,Z1788⟩,⟨Z2691,Z6562,Z2691,Z2691⟩,⟨Z3686,(R Z7585 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3993 u78 78),(R Z7820 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4875 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2055,(R (R Z5740 u103 103) u124 124),Z2055,Z2055⟩,⟨(R u57 Z2928 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4334 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,(R Z5299 u120 120),Z1305,Z1305⟩,⟨Z2237,(R Z5872 u124 124),Z2237,Z2237⟩,⟨Z3211,(R (R Z7127 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),(R Z4551 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1519,(R (R Z5427 u91 91) u120 120),Z1519,Z1519⟩,⟨Z2574,Z6306,Z2574,Z2574⟩,⟨Z3501,Z7409,Z3501,Z3501⟩⟩,⟨⟨Z859,(R Z4775 u78 78),Z859,Z859⟩,⟨(R u4 Z1831 4),Z5557,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z6658 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4042 u78 78),(R (R Z7848 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1131,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1131,Z1131⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5799 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6968 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4374,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R Z5326 u91 91),Z1331,Z1331⟩,⟨(R u106 Z2272 106),Z6030,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3331,(R (R Z7172 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z639 79),Z4619,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1644 96),(R (R Z5463 u91 91) u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2635,(R Z6386 u46 46),Z2635,Z2635⟩,⟨Z3585,Z7477,Z3585,Z3585⟩⟩,⟨⟨Z940,(R (R Z4795 u78 78) u120 120),Z940,Z940⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3787,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R (R Z7753 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R Z4821 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,(R Z5689 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2810 53),(R Z6784 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4250,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1181 u95 95),Z5228,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2186 106),Z5842,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3011 57),(R Z7023 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4478,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1403,(R Z5372 u103 103),Z1403,Z1403⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6150,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3415,(R (R Z7271 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z740 79),Z4690,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1738 u42 42),(R Z5501 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2672,(R (R Z6490 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3644,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4853 u78 78) u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2032,(R (R Z5721 u103 103) u120 120),Z2032,Z2032⟩,⟨(R Z2883 u64 64),(R (R Z6868 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4303 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5267 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z5859 u120 120),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7080,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4530 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),(R Z5409 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2504 u128 128),(R (R Z6232 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3458,(R Z7353 u95 95),Z3458,Z3458⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4722 u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1799,(R Z5535 u103 103),Z1799,Z1799⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z6586 u46 46) u95 95),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3718,Z7595,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4016 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1116 86),(R (R Z4886 u78 78) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5744 u103 103) u124 124),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2932 121),Z6919,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4346 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1312,(R Z5304 u124 124),Z1312,Z1312⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4598,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R (R Z5443 u91 91) u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2585,Z6326,Z2585,Z2585⟩,⟨Z3540,(R (R Z7422 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z888,(R (R Z4780 u78 78) u120 120),Z888,Z888⟩,⟨(R u4 Z1837 4),(R Z5568 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3758,(R (R Z7642 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4046 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R (R Z4902 u78 78) u124 124),Z1137,Z1137⟩,⟨(R u106 Z2164 106),(R Z5804 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2950 57),(R Z6978 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,(R Z5336 u120 120),Z1338,Z1338⟩,⟨(R u45 Z2313 45),Z6074,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3351,(R (R Z7201 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z655,Z4653,Z655,Z655⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5477 u91 91) u120 120),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2646,Z6402,Z2646,Z2646⟩,⟨Z3593,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z956,(R (R Z4799 u78 78) u91 91),Z956,Z956⟩,⟨(R u117 Z1903 117),(R Z5584 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z6719,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3797,(R (R Z7696 u64 64) u128 128),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3809,(R Z7719 u46 46),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R (R Z4807 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z5658 u103 103),Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6733,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4198,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,(R Z5205 u124 124),Z1156,Z1156⟩,⟨(R u106 Z2175 106),Z5809,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6990,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4408 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5356,Z1346,Z1346⟩,⟨(R u106 Z2385 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3359,(R (R Z7226 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z664,(R Z4664 u124 124),Z664,Z664⟩,⟨(R u1 Z1663 1),(R (R Z5490 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6426,Z2659,Z2659⟩,⟨Z3603,(R (R Z7500 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7764 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4838 u78 78) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R Z5698 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z6809 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4266,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5233,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2193,(R Z5848 u120 120),Z2193,Z2193⟩,⟨(R u121 Z3036 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4498 u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1420 u32 32),Z5388,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2482,Z6174,Z2482,Z2482⟩,⟨Z3424,(R (R Z7282 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4697 u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1750,(R Z5508 u91 91),Z1750,Z1750⟩,⟨Z2678,Z6510,Z2678,Z2678⟩,⟨Z3671,(R Z7574 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,Z7803,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4858 u78 78) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2039,(R Z5733 u103 103),Z2039,Z2039⟩,⟨(R u57 Z2917 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,(R Z4314 u91 91),Z304,Z304⟩,⟨(R u121 Z1280 121),Z5283,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z5865 u120 120),Z2228,Z2228⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7093,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4538 u103 103) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1497 u95 95),Z5417,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6270,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,(R (R Z7387 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4729,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1816 u103 103),(R Z5540 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),Z6630,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R Z7615 u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4034 u78 78) u120 120),(R (R Z7837 u46 46) u47 47),(R u4 Z152 4)⟩,⟨(R u86 Z1124 86),(R (R Z4891 u78 78) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2082 u120 120),(R (R Z5749 u103 103) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4360 u91 91) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,(R Z5311 u124 124),Z1319,Z1319⟩,⟨Z2259,Z5990,Z2259,Z2259⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7157 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z599,(R Z4609 u124 124),Z599,Z599⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5455 u91 91) u103 103),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2608,(R (R Z6346 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3550,(R Z7444 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R u86 Z903 86),(R Z4785 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),(R Z5573 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3764,(R (R Z7666 u64 64) u128 128),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z7730 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4811 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,(R Z5662 u103 103),Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R Z6744 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4230,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R (R Z5218 u91 91) u120 120),Z1165,Z1165⟩,⟨(R u106 Z2179 106),(R Z5814 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4413,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5364 u103 103),Z1358,Z1358⟩,⟨Z2433,Z6110,Z2433,Z2433⟩,⟨Z3382,(R Z7244 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z677 u46 46),Z4676,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),(R Z5494 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6442,Z2663,Z2663⟩,⟨Z3632,(R (R Z7511 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R (R Z7768 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z4844 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R Z5703 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z6839 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z243,Z4290,Z243,Z243⟩,⟨(R u96 Z1213 96),Z5257,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2212 u47 47),Z5852,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3066,Z7048,Z3066,Z3066⟩⟩,⟨⟨(R Z515 u15 15),Z4506,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R Z5400 u124 124),Z1447,Z1447⟩,⟨Z2489,Z6206,Z2489,Z2489⟩,⟨Z3430,(R (R Z7292 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4702,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1771,Z5526,Z1771,Z1771⟩,⟨Z2683,Z6546,Z2683,Z2683⟩,⟨Z3682,Z7578,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3989 u78 78) u91 91),Z7810,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z4872 u78 78) u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2047,(R Z5737 u103 103),Z2047,Z2047⟩,⟨(R u57 Z2922 57),(R Z6892 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4326 u91 91) u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1300,Z5296,Z1300,Z1300⟩,⟨Z2234,(R (R Z5869 u120 120) u124 124),Z2234,Z2234⟩,⟨(R Z3206 u128 128),(R Z7115 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4544 u103 103) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1506,(R Z5424 u91 91),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R (R Z7397 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),(R Z4770 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z5554,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R (R Z7622 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4039 u78 78) u124 124),(R (R Z7842 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u86 Z1128 86),(R (R Z4895 u78 78) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5796,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2942 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4364 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,(R Z5320 u91 91),Z1326,Z1326⟩,⟨(R Z2268 u42 42),(R Z6018 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3319,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u45 Z619 45),Z4614,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1571,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1571,Z1571⟩,⟨Z2613,Z6362,Z2613,Z2613⟩,⟨Z3577,(R (R Z7467 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z924,(R Z4792 u78 78),Z924,Z924⟩,⟨(R u68 Z1862 68),(R Z5577 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z6702 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3780,(R (R Z7677 u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R Z7739 u95 95),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z4817 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1962,Z5678,Z1962,Z1962⟩,⟨(R u53 Z2807 53),(R Z6775 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4244 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,Z5223,Z1178,Z1178⟩,⟨(R u106 Z2183 106),(R Z5839 u120 120),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3002 57),(R Z7013 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z436,Z4418,Z436,Z436⟩,⟨Z1367,(R (R Z5369 u103 103) u120 120),Z1367,Z1367⟩,⟨(R (R Z2448 u103 103) u109 109),Z6130,(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨Z3390,(R Z7259 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z735 79),(R Z4682 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1734 u42 42),(R Z5498 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z6470,Z2668,Z2668⟩,⟨Z3639,Z7550,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7785 u95 95),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z4848 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),Z5707,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z254 u22 22),(R Z4298 u120 120),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1235,(R (R Z5264 u103 103) u120 120),Z1235,Z1235⟩,⟨Z2217,Z5856,Z2217,Z2217⟩,⟨(R Z3075 u64 64),Z7071,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4526 u103 103),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1461,(R Z5404 u120 120),Z1461,Z1461⟩,⟨Z2498,(R Z6222 u47 47),Z2498,Z2498⟩,⟨Z3452,(R Z7340 u47 47),Z3452,Z3452⟩⟩,⟨⟨Z773,(R Z4718 u120 120),Z773,Z773⟩,⟨Z1789,Z5530,Z1789,Z1789⟩,⟨Z2692,(R (R Z6566 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3691,Z7586,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3996 u78 78),(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1113 86),(R Z4883 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2056,(R Z5741 u103 103),Z2056,Z2056⟩,⟨(R (R u57 Z2929 57) u61 61),Z6904,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4336 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1307,(R Z5300 u124 124),Z1307,Z1307⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7128 u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4552 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5428 u91 91) u124 124),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2576,Z6310,Z2576,Z2576⟩,⟨Z3503,(R (R Z7410 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z4777 u78 78),Z864,Z864⟩,⟨(R u4 Z1833 4),Z5558,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z6662 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3739,(R (R Z7632 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4043 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1132,(R (R Z4899 u78 78) u120 120),Z1132,Z1132⟩,⟨(R u121 Z2123 121),Z5800,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z6969,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z378 68),Z4376,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1335,Z5328,Z1335,Z1335⟩,⟨(R u106 Z2279 106),Z6038,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3337,(R (R Z7187 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4649,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1646 96),(R Z5474 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2639,(R Z6390 u47 47),Z2639,Z2639⟩,⟨Z3586,(R (R Z7478 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z941,(R (R Z4796 u78 78) u124 124),Z941,Z941⟩,⟨(R u53 Z1874 53),(R (R Z5581 u120 120) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3789,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7755 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z4822 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R Z5690 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2817 53),Z6787,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4252,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,Z5229,Z1182,Z1182⟩,⟨(R u106 Z2187 106),(R Z5843 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3012 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4486,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1404,Z5383,Z1404,Z1404⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6158 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R Z7275 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1743 106),(R (R Z5504 u91 91) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2673,(R (R Z6492 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3645,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4854 u78 78) u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2033,(R (R Z5722 u103 103) u124 124),Z2033,Z2033⟩,⟨(R Z2884 u64 64),(R Z6870 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z281,Z4306,Z281,Z281⟩,⟨(R u121 Z1268 121),Z5278,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z5860 u124 124),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4532 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),(R (R Z5412 u120 120) u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2505 u128 128),Z6234,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3469,(R Z7359 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4723 u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1805,(R Z5536 u103 103),Z1805,Z1805⟩,⟨(R Z2715 u120 120),(R Z6594 u95 95),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3719,(R (R Z7596 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4026 u78 78),(R (R Z7832 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1117 86),(R Z4887 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2078 u103 103),(R Z5745 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2933 121),(R Z6923 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4352 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨Z2242,Z5970,Z2242,Z2242⟩,⟨(R (R Z3237 u47 47) u61 61),Z7145,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z589 68),Z4601,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 Z1531 86),(R Z5447 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2598,Z6330,Z2598,Z2598⟩,⟨Z3543,Z7428,Z3543,Z3543⟩⟩,⟨⟨(R u86 Z891 86),(R (R Z4781 u78 78) u124 124),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1838 4),(R Z5569 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z6674 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3759,(R Z7649 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4047 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1143,(R Z4903 u78 78),Z1143,Z1143⟩,⟨(R u106 Z2166 106),Z5805,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2951 57),(R Z6979 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4396,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R Z5337 u124 124),Z1339,Z1339⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6077,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3352,(R (R Z7214 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z657,Z4656,Z657,Z657⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5478 u91 91) u124 124),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2647,Z6406,Z2647,Z2647⟩,⟨Z3594,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4801 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1907 117),(R Z5585 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R Z6722 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3799,(R Z7699 u95 95),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32455 ok32455)
