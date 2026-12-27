import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138547525812268) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8412679163596036030510) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 124804636835862) (lf 14698569923) (lf 14698569923)) (node (lf 2023639) (lf 1153022670414479392) (lf 2023639) (lf 2023639))) (node (node (lf 81000834017446539126980612) (lf 783713199668428830) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416606359) (lf 126451354222644) (lf 12416606359) (lf 12416606359)) (node (lf 1826911) (lf 114361826566204) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 936856486444302384) (lf 3293449) (lf 3293449))) (node (node (lf 1269901) (lf 9371909846634584522782) (lf 1269901) (lf 1269901)) (node (lf 69823216705567) (lf 9371909871923351961676) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076843046387410583718) (lf 140746884349964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 1044939574134669374) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 8053702700) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1144034160576168026) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 8560009908611962896406) (lf 7584211047) (lf 7584211047)) (lf 3482023))) (node (node (node (lf 106501) (lf 1035930175722176517) (lf 106501) (lf 106501)) (node (lf 34637770711055) (lf 95665565597742) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511405016791359471638) (lf 124805307924512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329366109) (lf 972891879459455008) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 783713206178758790) (lf 783713201815928862) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974287171734) (lf 9371864826031473524794) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451359) (lf 1022439174357893188) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277079) (lf 8560289146082511536176) (lf 3277079) (lf 3277079))) (node (node (lf 34636831121423) (lf 1134993975838375966) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228325425) (lf 9372081008709192351820) (lf 4228325425) (lf 4228325425)) (node (lf 128108608659657) (lf 6493974567954688507918) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440975) (lf 1044953874765250648) (lf 3440975) (lf 3440975))) (node (node (lf 15302197413) (lf 1035953265466703916) (lf 15302197413) (lf 15302197413)) (node (lf 5302214667) (lf 1135033558257041510) (lf 5302214667) (lf 5302214667)) (node (lf 1657386792662171696) (lf 8560262110191096102934) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3187075))) (node (node (node (lf 335889) (lf 1144026464598868044) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 963882476215304244) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 846767996055027750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902398014) (lf 8560118002699601379364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14027202705) (lf 1134993975837884446) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 8412697184591615311930) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376071201) (lf 124809066020952) (lf 6376071201) (lf 6376071201)) (node (lf 3309863) (lf 999913478834339896) (lf 3309863) (lf 3309863))) (node (node (lf 88521357615247) (lf 1144009971319816236) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 1144040757645852750) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 936849887092736014) (lf 614443) (lf 614443)) (lf 3539291)) (node (node (lf 3288670247) (lf 918829986595897390) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1022425976460066828) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 1153018271965249562) (lf 2007251) (lf 2007251)) (lf 126452897726469))) (node (node (node (lf 5033271307) (lf 119855828107354) (lf 5033271307) (lf 5033271307)) (node (lf 3959857203) (lf 981902372551442484) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 1044959919931719728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105598) (lf 7969822198936891752496) (lf 2105598) (lf 2105598))) (node (node (lf 5973155865) (lf 918821192918990878) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 1135009369001164858) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 8560009903114404757516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 1044949475376562236) (lf 3522869) (lf 3522869))) (node (node (lf 122608365592727) (lf 1035930175722176556) (lf 122608365592727) (lf 122608365592727)) (node (lf 98530627489893313900199942) (lf 9298194958719975735382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 999877188910809102) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424615)) (node (node (lf 12416589993) (lf 9371783754641110941742) (lf 12416589993) (lf 12416589993)) (node (lf 114912656949392) (lf 1022424877082640398) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564533) (lf 6936768493214165762080) (lf 7852564533) (lf 7852564533)) (lf 86870479274014)))) (node (node (node (node (lf 286731) (lf 963865986829303854) (lf 286731) (lf 286731)) (node (lf 33538124849165) (lf 8412697177994545545262) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449541) (lf 124804905271322) (lf 16443449541) (lf 16443449541)) (node (lf 13872496543863466033208) (lf 1153024869437767712) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 112159850864778) (lf 86866653446174) (lf 112159850864778) (lf 112159850864778)) (node (lf 12416508055) (lf 138546787516468) (lf 12416508055) (lf 12416508055)) (node (lf 6376087583) (lf 124807186972732) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 972891880533196848) (lf 3244301) (lf 3244301))) (node (node (lf 1548449) (lf 9298140884738121613342) (lf 1548449) (lf 1548449)) (node (lf 17114325179) (lf 9371927886321861476428) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 6493929531958414721038) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 1044949475913433156) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 1026938369496236076) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1035953266137808996) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 8191147084731138834454) (lf 8523735143) (lf 8523735143)) (lf 3391859))) (node (node (node (lf 122887) (lf 1135009369000722437) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 9372080992216517935150) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050138345532) (lf 140751448309792) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3288473615) (lf 783713204634501150) (lf 3288473615) (lf 3288473615)) (node (lf 8120639541) (lf 1035930175722340410) (lf 8120639541) (lf 8120639541)) (node (lf 69825364353055) (lf 1022435875957178438) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195163) (lf 7969840217733447778360) (lf 3195163) (lf 3195163))) (node (node (lf 34636696870935) (lf 9372080983420424912926) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094107681) (lf 117655797940302) (lf 4094107681) (lf 4094107681)) (node (lf 1049465172316979368) (lf 720654011879129102) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359063) (lf 17181573212) (lf 3359063) (lf 3359063))) (node (node (lf 10847144904496058220550) (lf 1144039658134208556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698504387) (lf 1144052852273938544) (lf 14698504387) (lf 14698504387)) (node (lf 958563) (lf 6493974574551758274586) (lf 958563) (lf 958563)) (lf 3416479))) (node (node (node (lf 598057) (lf 126452897726542) (lf 598057) (lf 598057)) (node (lf 7583703087) (lf 112157702848564) (lf 7583703087) (lf 7583703087)) (node (lf 8120901719) (lf 1022435873809694758) (lf 8120901719) (lf 8120901719)) (node (lf 141304358953151) (lf 936856485638996004) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256524826167014998022) (lf 7896044219945569435678) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 9298140900131284402234) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520355475488) (lf 17181728860) (lf 193520355475488) (lf 193520355475488)) (node (lf 3440941) (lf 1153040264211398712) (lf 3440941) (lf 3440941))) (node (node (lf 105014166282391) (lf 117653515960364) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681079912863791333380) (lf 138546787582030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056429) (lf 7969849201842958352398) (lf 2056429) (lf 2056429)) (lf 3408225)) (node (node (lf 3825541157) (lf 95665028235310) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 1022439170599796748) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7969849208440028119066) (lf 2023603) (lf 2023603)) (lf 783713205641134110))) (node (node (node (lf 10403029131) (lf 125352379449351) (lf 10403029131) (lf 10403029131)) (node (lf 3959840787) (lf 1144031961552699444) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 846777891659677752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 1153022671488221232) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 981871586225799198) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723570810925) (lf 9372080998813587701818) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229092) (lf 1153011673955860492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 140750105575484) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627843104918) (lf 1144016568389681196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023044291) (lf 1144031961552978006) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 5903651740395191353366) (lf 7584194637) (lf 7584194637)) (lf 3309929)) (node (node (lf 3154485291) (lf 918829989012013102) (lf 3154485291) (lf 3154485291)) (node (lf 114912656949392) (lf 1022435872199081998) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023543) (lf 7969786161343779700768) (lf 2023543) (lf 2023543)) (lf 1144001175831429150)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 8486529190285791756334) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134154915823812) (lf 1022418281220735008) (lf 134154915823812) (lf 134154915823812)) (node (lf 1040507) (lf 855771896305139744) (lf 1040507) (lf 1040507))) (node (node (lf 81605370651179753903570950) (lf 1035914782559272990) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12013854871) (lf 1144052852273938484) (lf 12013854871) (lf 12013854871)) (node (lf 8523604047) (lf 140754334220348) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 140751448440880) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1026907584512950302) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9371972922318135263308) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642341) (lf 8191029986742780477454) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 999913479773864006) (lf 3293511) (lf 3293511))) (node (node (lf 29140078338083) (lf 1135024762163740716) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564335817) (lf 125352379547748) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 936853186164539414) (lf 8523735087) (lf 8523735087)) (lf 3252619))) (node (node (node (lf 1171591) (lf 112159246368844) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 981886979388424244) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 1022420480512458788) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606975724) (lf 1153043561135718432) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9731956877) (lf 918821190502875166) (lf 9731956877) (lf 9731956877)) (node (lf 1515688) (lf 1144016568389845050) (lf 1515688) (lf 1515688)) (node (lf 140202699579551) (lf 118761215254616) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490079) (lf 936853188446240824) (lf 3490079) (lf 3490079))) (node (node (lf 52231030431771) (lf 95662746484780) (lf 52231030431771) (lf 52231030431771)) (node (lf 1441185969646010400) (lf 119854284357710) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 909421) (lf 1153011674090078222) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 999917870841036888) (lf 3178841) (lf 3178841))) (node (node (lf 15503532199) (lf 1144040757645852716) (lf 15503532199) (lf 15503532199)) (node (lf 51132458688581) (lf 1022401787203895308) (lf 51132458688581) (lf 51132458688581)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931)) (lf 3539325))) (node (node (node (lf 1646727) (lf 139647037456462) (lf 1646727) (lf 1646727)) (node (lf 91882494582086001678942224) (lf 117653516173364) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384969) (lf 1022418282294476848) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106334) (lf 8560081975002093977638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777031044682629126) (lf 837756399626174494) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224218816401005428890) (lf 1026922977675739194) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 140754334498910) (lf 811075) (lf 811075)) (node (lf 3457327) (lf 855787289467928636) (lf 3457327) (lf 3457327))) (node (node (lf 122608365609119) (lf 8053489708) (lf 122608365609119) (lf 122608365609119)) (node (lf 13758931139) (lf 9298140915524447191126) (lf 13758931139) (lf 13758931139)) (node (lf 2056431) (lf 1153029266276384782) (lf 2056431) (lf 2056431)) (lf 3514795)) (node (node (lf 7046897705) (lf 837765193437495342) (lf 7046897705) (lf 7046897705)) (node (lf 1062962225558880396) (lf 1022405085873045518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 140751448260634) (lf 1728691) (lf 1728691)) (lf 837756401169678366))) (node (node (node (lf 11476787339) (lf 1135033558995271782) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 119854821228596) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331803290) (lf 1022435875017654328) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3416479) (lf 8191201142220318539824) (lf 3416479) (lf 3416479))) (node (node (lf 12550627467) (lf 86869472296990) (lf 12550627467) (lf 12550627467)) (node (lf 4228341807) (lf 112158239735884) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 1153018271025725452) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 1153030369009254462) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1026932871938015276) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789254) (lf 9298185953719744233562) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693613) (lf 8191048005539336503318) (lf 7315693613) (lf 7315693613)) (lf 3441003)) (node (node (lf 3154468875) (lf 963865983540903982) (lf 3154468875) (lf 3154468875)) (node (lf 5839151123) (lf 140754333843470) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 1153018272367902752) (lf 8523800679) (lf 8523800679)) (lf 112159246352428)))) (node (node (node (node (lf 1335435) (lf 918836587625283642) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 9371972905825460846638) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106488855) (lf 1022424878290599968) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 936856485370560544) (lf 2089211) (lf 2089211))) (node (node (lf 6420178585566483398790) (lf 1144001175226777630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855785096216887446) (lf 8486421110491804434490) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825364451415) (lf 1022425980218163268) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 1153040263674527792) (lf 3293455) (lf 3293455))) (node (node (lf 52229017165851) (lf 1035914783767707678) (lf 52229017165851) (lf 52229017165851)) (node (lf 1144019321196232862) (lf 112158240014412) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642313) (lf 936833394418073614) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 999907975236386886) (lf 3457357) (lf 3457357))) (node (node (lf 11275640994) (lf 119854284357676) (lf 11275640994) (lf 11275640994)) (node (lf 5302231115) (lf 1144039658134372452) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 936857584211116054) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 204807) (lf 1035940073541779532) (lf 204807) (lf 204807)) (node (lf 8781442908838841073806) (lf 102262634922036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116066455) (lf 1022435873675477028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703804) (lf 1153018272636338212) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11879456909) (lf 1026907583170379806) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 963872582355566650) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943790238) (lf 124809469624414) (lf 139652943790238) (lf 139652943790238)) (node (lf 3162407) (lf 1153025970560024632) (lf 3162407) (lf 3162407))) (node (node (lf 52231030431759) (lf 1035923578652311596) (lf 52231030431759) (lf 52231030431759)) (node (lf 4765294659) (lf 1144039658134208590) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 7010555459613533536270) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 140752387293276) (lf 3391835) (lf 3391835))) (node (node (lf 15503581351) (lf 138546787581996) (lf 15503581351) (lf 15503581351)) (node (lf 51132458639373) (lf 1022413881831981068) (lf 51132458639373) (lf 51132458639373)) (node (lf 679987) (lf 1153009475872096282) (lf 679987) (lf 679987)) (lf 3441023))) (node (node (node (lf 109962438246534) (lf 117656804851798) (lf 109962438246534) (lf 109962438246534)) (node (lf 11879694480) (lf 7516831796) (lf 11879694480) (lf 11879694480)) (node (lf 51133398278171) (lf 114361021259824) (lf 51133398278171) (lf 51133398278171)) (node (lf 9408965512754617893054) (lf 1153025969352065062) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410071) (lf 918821190637289502) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 1035930176930496570) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 936826797213990924) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 1153030368875036732) (lf 3375413) (lf 3375413))) (node (node (lf 122606218076303) (lf 102259816349740) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026932878649893058) (lf 1026938370838528086) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1859755) (lf 999913476015767566) (lf 1859755) (lf 1859755)) (lf 3457381)) (node (node (lf 15637749927) (lf 8486340039101441851438) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879339945998) (lf 1022418280012775438) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121131109) (lf 8560027928508030550048) (lf 8121131109) (lf 8121131109)) (lf 981871589245796382))) (node (node (node (lf 7453250302387237781643) (lf 138547525812344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950764785700) (lf 125351842578484) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8389369947) (lf 855787289937690684) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 855780692398161968) (lf 3178761) (lf 3178761))) (node (node (lf 981886983952621706) (lf 8412679154799943008286) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341871) (lf 8412679180088710447180) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 1153025967607234572) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473729) (lf 1044949475510779966) (lf 3473729) (lf 3473729))) (node (node (lf 270361) (lf 1135019264605519916) (lf 270361) (lf 270361)) (node (lf 5973286983) (lf 9298194960918998990938) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 7010483406417541988374) (lf 16980484325) (lf 16980484325)) (lf 3375473)) (node (node (lf 11745452171) (lf 95665565319214) (lf 11745452171) (lf 11745452171)) (node (lf 1794259) (lf 1022420479572934678) (lf 1794259) (lf 1794259)) (node (lf 17114783959) (lf 7969822190140798730272) (lf 17114783959) (lf 17114783959)) (lf 119855827861548))))) (node (node (node (node (node (lf 90119) (lf 139647037456428) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 8486466139891008454702) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564352197) (lf 1044959918186889238) (lf 14564352197) (lf 14564352197)) (node (lf 66527500640313) (lf 7010609512704666730528) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887797121270329483268) (lf 86864908615710) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819308711) (lf 126451891093556) (lf 12819308711) (lf 12819308711)) (node (lf 6376087639) (lf 124808529936444) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 1153029268558086192) (lf 3326217) (lf 3326217))) (node (node (lf 1548443) (lf 8412697169198452523038) (lf 1548443) (lf 1548443)) (node (lf 69823216607263) (lf 981896876469731404) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870067985174806694) (lf 1153043559793541132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 140750239793214) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 138546787237932) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1135026961187274842) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 1153009475603660822) (lf 8523751535) (lf 8523751535)) (lf 3506545))) (node (node (node (lf 303109) (lf 1035930175722176519) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 1135002771931398190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038389123694614) (lf 1044959918857977888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347548) (lf 114359947460640) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1187857) (lf 7895990176750040891422) (lf 1187857) (lf 1187857)) (node (lf 1107989973884518550) (lf 963872580610670650) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364418639) (lf 1044959921273897028) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 1153043562209460272) (lf 3293463) (lf 3293463))) (node (node (lf 52229017165839) (lf 1144001175227334686) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228325409) (lf 981902372551442510) (lf 4228325409) (lf 4228325409)) (node (lf 128108608659625) (lf 7010483402019495477262) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457359) (lf 140751985573976) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 125351842578476) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1144040757646000230) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792662138928) (lf 999881586957320214) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3219847))) (node (node (node (lf 598033) (lf 117656804573262) (lf 598033) (lf 598033)) (node (lf 3288719405) (lf 981896874993221684) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061472918) (lf 1022424878693253158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544365527102) (lf 936852087592419364) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812127763) (lf 1144001175226843166) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559987) (lf 8486484160886587736122) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241853473) (lf 1044959922616074328) (lf 6241853473) (lf 6241853473)) (node (lf 3326247) (lf 1044949475108126776) (lf 3326247) (lf 3326247))) (node (node (lf 105014166282395) (lf 102258474123308) (lf 105014166282395) (lf 105014166282395)) (node (lf 8338874188302428700867) (lf 8053981262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 1153022669206519822) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244381)) (node (node (lf 3825541159) (lf 95662746533934) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 124808529543180) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 936849887898042394) (lf 2007219) (lf 2007219)) (lf 86864371630085))) (node (node (node (lf 1812062219) (lf 1135026961925505114) (lf 1812062219) (lf 1812062219)) (node (lf 3557187619) (lf 1026938369496236084) (lf 3557187619) (lf 3557187619)) (node (lf 104576584816600607743361050) (lf 140749300326448) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105596) (lf 828759094633889840) (lf 2105596) (lf 2105596))) (node (node (lf 1269787) (lf 918821193455861790) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1144016568390123578) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076771388835266596) (lf 1153009474932572172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 140751448539196) (lf 3309881) (lf 3309881))) (node (node (lf 122608365592719) (lf 102262098051116) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217785703672605851654) (lf 117655798153302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 140747018567694) (lf 1941613) (lf 1941613)) (lf 3457383)) (node (node (lf 15637815465) (lf 918829986730311726) (lf 15637815465) (lf 15637815465)) (node (lf 114912656949392) (lf 1022425976594284558) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549861) (lf 7010555469509138186272) (lf 16980549861) (lf 16980549861)) (lf 1134993975837704197)))) (node (node (node (node (lf 548875) (lf 95665565057031) (lf 548875) (lf 548875)) (node (lf 90671650296583557193433100) (lf 981880383795314734) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777861) (lf 1022407286104293408) (lf 1777861) (lf 1777861)) (node (lf 13872496543862660726840) (lf 7231979448788838760480) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1171471) (lf 963857187447603230) (lf 1171471) (lf 1171471)) (node (lf 16577405079) (lf 139646433361972) (lf 16577405079) (lf 16577405079)) (node (lf 6376054863) (lf 999902478013808700) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 114361021202480) (lf 3260685) (lf 3260685))) (node (node (lf 12684894349) (lf 9371927861033094037534) (lf 12684894349) (lf 12684894349)) (node (lf 105015911243935) (lf 8486529206778466173004) (lf 105015911243935) (lf 105015911243935)) (node (lf 66528037642343) (lf 7010438366023221690382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 140751448604740) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 1035945568885194796) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 1035953266674679908) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 1153018271696814102) (lf 7449927759) (lf 7449927759)) (lf 3424627))) (node (node (node (lf 188423) (lf 1135009369000722439) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 918836583665713204) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (node (lf 114852565098911132447113276) (lf 1153040262600785952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214731789) (lf 9297942726354516951070) (lf 2214731789) (lf 2214731789)) (node (lf 8120639529) (lf 102262098214970) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 124807858061382) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244315) (lf 8191201146618365050936) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915351) (lf 95661001654316) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094042145) (lf 1135024762163740750) (lf 4094042145) (lf 4094042145)) (node (lf 1049465172316979368) (lf 8191075022739054264334) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 1044957173300133982) (lf 3424599) (lf 3424599))) (node (node (lf 10847144907794660253702) (lf 126451354222636) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698504331) (lf 138001326563388) (lf 14698504331) (lf 14698504331)) (node (lf 958547) (lf 6789122479731647971354) (lf 958547) (lf 958547)) (lf 3441021))) (node (node (node (lf 79791760605869320014184452) (lf 9060614222) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 112158239719476) (lf 7583703085) (lf 7583703085)) (node (lf 8120901705) (lf 124805710577702) (lf 8120901705) (lf 8120901705)) (node (lf 141304358887647) (lf 999889283538714660) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 84023517438318590189256710) (lf 8043618172535514284062) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150620029098) (lf 9371927876426256826426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520355442720) (lf 1044959923018727518) (lf 193520355442720) (lf 193520355442720)) (node (lf 3457325) (lf 999900278654992440) (lf 3457325) (lf 3457325))) (node (node (lf 122606352326807) (lf 119852807651372) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940559313576148996) (lf 1144052852273938510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941707) (lf 8191210130727875624974) (lf 1941707) (lf 1941707)) (lf 3440993)) (node (node (lf 7046766629) (lf 95665565106222) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697860) (lf 1044959917515800588) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056371) (lf 8191210137324945391642) (lf 2056371) (lf 2056371)) (lf 86864908500997))) (node (node (node (lf 11476770955) (lf 1144039658738401380) (lf 11476770955) (lf 11476770955)) (node (lf 1532083) (lf 1026940568519524404) (lf 1532083) (lf 1532083)) (node (lf 122610245001371) (lf 1022420481854636088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 7231970450385677025328) (lf 3260675) (lf 3260675))) (node (node (lf 10671579275) (lf 1026907583170592798) (lf 10671579275) (lf 10671579275)) (node (lf 16980091067) (lf 963882476215320652) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 6936768482219049484300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 1153043563014766652) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627843104910) (lf 112155421147180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 963880284776317062) (lf 8486529214475047567450) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194605) (lf 6789095455934860443670) (lf 7584194605) (lf 7584194605)) (lf 3342697)) (node (node (lf 3959791659) (lf 918829989548884014) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 124804099964942) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 792721501521838112) (lf 8523817079) (lf 8523817079)) (lf 95666571690028)))) (node (node (node (node (lf 1138823) (lf 9060335668) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1026916380069101614) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 846764697520144416) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 8191210140623480274976) (lf 1007707) (lf 1007707))) (node (node (lf 81605370723237347941498886) (lf 86868935147550) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819161239) (lf 918836583800078394) (lf 12819161239) (lf 12819161239)) (node (lf 6375989279) (lf 1022424880303865918) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 972874282710007856) (lf 3211535) (lf 3211535))) (node (node (lf 18144022454295) (lf 9298185920734395400222) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325167) (lf 1035940071998275660) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 1153003977508569102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 1044949476047650886) (lf 3342663) (lf 3342663))) (node (node (lf 55528894308389) (lf 1144031961552699436) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 1135032458745348196) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 8191210135125922136086) (lf 7449731119) (lf 7449731119)) (lf 3375481))) (node (node (node (lf 1237127) (lf 963882479503720524) (lf 1237127) (lf 1237127)) (node (lf 131403384938639) (lf 1026922976333217844) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631447) (lf 1022424878559035428) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872513900345131196) (lf 1153049058693939232) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805715087) (lf 86866653511710) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 8043744288718243676218) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 124809066971224) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195173) (lf 7969849224932702535736) (lf 3195173) (lf 3195173))) (node (node (lf 34636696838159) (lf 963865983540641836) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441185969645944864) (lf 1135026961187029070) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 893003) (lf 7305658328797149446158) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 8560289168072744091736) (lf 3277145) (lf 3277145))) (node (node (lf 11745419427) (lf 8053981228) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 1022405085738827788) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 720660608948895770) (lf 974899) (lf 974899)) (lf 3359103))) (node (node (node (lf 1384593) (lf 981902375571374166) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 119852807864372) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564376776) (lf 846773493613166640) (lf 14564376776) (lf 14564376776)) (node (lf 9445881521099734106302) (lf 1153018272770555942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429708439) (lf 837756400163045406) (lf 14429708439) (lf 14429708439)) (node (lf 9224227823600260169882) (lf 9298185936127558189114) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 140753059471464) (lf 811043) (lf 811043)) (node (lf 3506479) (lf 1153025970828460092) (lf 3506479) (lf 3506479))) (node (node (lf 87421577519247) (lf 138546787024940) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840311491) (lf 9371927891819419615318) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 936857583674245134) (lf 1958091) (lf 1958091)) (lf 3375461)) (node (node (lf 11342766245) (lf 7896044228741662457902) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027648652) (lf 1022407284896333838) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 7010501426313609642016) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 918821194462494750))) (node (node (node (lf 13624270987) (lf 9060679792) (lf 13624270987) (lf 13624270987)) (node (lf 11363464596172608782372) (lf 1135026961187029044) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1126020317460381850) (lf 124806918537272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 1153024870511509552) (lf 3514795) (lf 3514795))) (node (node (lf 14698111115) (lf 1134993975838097438) (lf 14698111115) (lf 14698111115)) (node (lf 4228341791) (lf 1135019264605536332) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798918) (lf 936849886958518284) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 972891881472720958) (lf 3375425) (lf 3375425))) (node (node (lf 2214846489) (lf 1035940071326973996) (lf 2214846489) (lf 2214846489)) (node (lf 1035945575395639430) (lf 9371972930014716657754) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 1153006177068728342) (lf 8389501005) (lf 8389501005)) (lf 3457387)) (node (node (lf 3959775267) (lf 981880382318821422) (lf 3959775267) (lf 3959775267)) (node (lf 6107586627) (lf 1022405086409916438) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 7010591498306157215776) (lf 8523800663) (lf 8523800663)) (lf 9060335660)))) (node (node (node (node (lf 1597579) (lf 102263641718842) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1035923579323858990) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 1022425977802244128) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 8560172043696106668064) (lf 2056411) (lf 2056411))) (node (node (lf 711647915559436422) (lf 783713200071098398) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1107989974287270054) (lf 918836586081779770) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909938719) (lf 124808530001988) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162391) (lf 999895880608481328) (lf 3162391) (lf 3162391))) (node (node (lf 18144022421519) (lf 9298194927933650157598) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228358201) (lf 1135019264605814860) (lf 4228358201) (lf 4228358201)) (node (lf 66528037642281) (lf 7969687072256372719630) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 1153043563685855302) (lf 3490125) (lf 3490125))) (node (node (lf 125355601207458) (lf 119854821228588) (lf 125355601207458) (lf 125355601207458)) (node (lf 6107537483) (lf 126451891175526) (lf 6107537483) (lf 6107537483)) (node (lf 62129856913457) (lf 114359276371990) (lf 62129856913457) (lf 62129856913457)) (lf 3473785))) (node (node (node (lf 204805) (lf 112159246647372) (lf 204805) (lf 204805)) (node (lf 8781505959783715651726) (lf 1135009369000722484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571270) (lf 124805576359972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 6936804524210208047140) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 1035914782559338526) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 963872582892437562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943757470) (lf 127558584238184) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211559) (lf 936856486981173304) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614550798358) (lf 95665028186156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13356277955) (lf 126451354222670) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 936845489046159374) (lf 909355) (lf 909355)) (lf 3440987)) (node (node (lf 8486285992611741450374) (lf 139646433427500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468941) (lf 846753702403866636) (lf 59929625468941) (lf 59929625468941)) (node (lf 111830139851395718072385586) (lf 7010555466210603302938) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473791))) (node (node (node (lf 1138699) (lf 1135024762902249558) (lf 1138699) (lf 1138699)) (node (lf 97318457376912) (lf 8053702708) (lf 97318457376912) (lf 97318457376912)) (node (lf 51133398212635) (lf 124808529838128) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249059068) (lf 999913477626380326) (lf 17249059068) (lf 17249059068))) (node (node (lf 5972893719) (lf 7896125284738862252062) (lf 5972893719) (lf 5972893719)) (node (lf 8389107771) (lf 9298194943326812946490) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 1152999579327774732) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 972891881338503228) (lf 3391797) (lf 3391797))) (node (node (lf 122608365592731) (lf 963872580610506796) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 9371972927815693402198) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 1044949472289554446) (lf 2056395) (lf 2056395)) (lf 3539301)) (node (node (lf 11879653541) (lf 837765195719196718) (lf 11879653541) (lf 11879653541)) (node (lf 12322920488879339913230) (lf 846754801915494414) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121131061) (lf 6789149504627947126816) (lf 8121131061) (lf 8121131061)) (lf 1026907585519583262))) (node (node (node (lf 1155085) (lf 139646433427463) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136868) (lf 125352379449396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 68725718605901) (lf 882808887701962812) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 8191210149419573297200) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 963857189192777758) (lf 1319067) (lf 1319067)) (node (lf 8523341855) (lf 963882477960216652) (lf 8523341855) (lf 8523341855)) (node (lf 135805189808295) (lf 936856484028383244) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522881) (lf 140751448555582) (lf 3522881) (lf 3522881))) (node (node (lf 270353) (lf 1144026463994478636) (lf 270353) (lf 270353)) (node (lf 7047028807) (lf 9371981937213971415130) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 936836693489877014) (lf 15906676941) (lf 15906676941)) (lf 3408241)) (node (node (lf 12550758563) (lf 1135002771931119662) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 1022424877619511318) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 828750298540867616) (lf 2089207) (lf 2089207)) (lf 125351036813317))))) (node (node (node (node (node (lf 548871) (lf 95666571739182) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 963865985285799982) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777875) (lf 846761398985261082) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 936852087323983904) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13758472331) (lf 837756396002181150) (lf 13758472331) (lf 13758472331)) (node (lf 12819308695) (lf 1135033558256894004) (lf 12819308695) (lf 12819308695)) (node (lf 6376087631) (lf 972880880249536572) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 936857585955946544) (lf 3178765) (lf 3178765))) (node (node (lf 12684845197) (lf 981871587702292510) (lf 12684845197) (lf 12684845197)) (node (lf 12819325103) (lf 981896877006602316) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 5682272792713718054926) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 1153043563148984382) (lf 3260741) (lf 3260741))) (node (node (lf 2886000675) (lf 139646433083436) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 1144034160576233562) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 7305658333195195957270) (lf 7584211023) (lf 7584211023)) (lf 3539313))) (node (node (node (lf 565253) (lf 102263641997370) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169870) (lf 1144009971320356910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110882003) (lf 140752723378208) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675347516) (lf 999913477223727136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1140973581) (lf 8412499010814847860766) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 981886979388588090) (lf 1515577) (lf 1515577)) (node (lf 52232641437727) (lf 140752723673156) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326231) (lf 1153049059767681072) (lf 3326231) (lf 3326231))) (node (node (lf 52231030448159) (lf 1134993975838441502) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228259873) (lf 1035945568885194830) (lf 4228259873) (lf 4228259873)) (node (lf 128108541542600) (lf 936836692953006094) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490127) (lf 122059750096988) (lf 3490127) (lf 3490127))) (node (node (lf 10846892702916925472774) (lf 125352379449388) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698520779) (lf 138546787582064) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792527921200) (lf 1153043560464629782) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3375485))) (node (node (node (lf 335897) (lf 119855827861582) (lf 335897) (lf 335897)) (node (lf 62125695688749) (lf 1026932871938015284) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 1022425978204897318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457101795695841518534718) (lf 1153024869706203172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3422740499) (lf 7527109338470707314718) (lf 3422740499) (lf 3422740499)) (node (lf 105016045559979) (lf 981886980865081402) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520355475544) (lf 124809468690524) (lf 193520355475544) (lf 193520355475544)) (node (lf 3375405) (lf 140751448506424) (lf 3375405) (lf 3375405))) (node (node (lf 122606352326811) (lf 112155286732844) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 138546787516494) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 1153024868229808142) (lf 1958125) (lf 1958125)) (lf 3318163)) (node (node (lf 7046766631) (lf 981880382318608430) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323589) (lf 1022435872064864268) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 1153024869035114522) (lf 2023651) (lf 2023651)) (lf 86864371630087))) (node (node (node (lf 2885902347) (lf 1144034161180262490) (lf 2885902347) (lf 2885902347)) (node (lf 3557187603) (lf 117655261069364) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 140752723509296) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 8191183127821809025072) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 9298077834343338311710) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 1135009369001230394) (lf 8389107765) (lf 8389107765)) (node (lf 134705812644005) (lf 7231862344203410636812) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359035) (lf 1153040264479834172) (lf 3359035) (lf 3359035))) (node (node (lf 7010483411371519295630) (lf 102262634922028) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 1135024762163953750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 1153043559927758862) (lf 7584194661) (lf 7584194661)) (lf 3506535)) (node (node (lf 15637881001) (lf 7896125293534955274286) (lf 15637881001) (lf 15637881001)) (node (lf 14027423888) (lf 114358739558414) (lf 14027423888) (lf 14027423888)) (node (lf 2072821) (lf 7231916398394055458848) (lf 2072821) (lf 2072821)) (lf 1134993975837704199)))) (node (node (node (node (lf 286739) (lf 1135002771930857477) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 981880384332185646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 2007257) (lf 1022408385615937568) (lf 2007257) (lf 2007257)) (node (lf 13872496542763149099064) (lf 936853186835628064) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 43433863667727) (lf 981871586225520670) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819259559) (lf 138546787582004) (lf 12819259559) (lf 12819259559)) (node (lf 8523604055) (lf 1022439173821022268) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 999913478297468976) (lf 3293453) (lf 3293453))) (node (node (lf 1548429) (lf 8486529181489698734110) (lf 1548429) (lf 1548429)) (node (lf 140200551866543) (lf 1026932872743518284) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 936831195394785294) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211591) (lf 1153043563551637572) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 117655261069356) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 9298194966416557129828) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 936849887629606934) (lf 7449927727) (lf 7449927727)) (lf 3473779))) (node (node (node (lf 319495) (lf 1135009369739460666) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 102259816349748) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224719037) (lf 999887084515459104) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3288473613) (lf 9371729702649489375262) (lf 3288473613) (lf 3288473613)) (node (lf 8120639513) (lf 102262635085882) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 1044959921408114758) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277083) (lf 8560136028093227171896) (lf 3277083) (lf 3277083))) (node (node (lf 34636696870927) (lf 837765192095219756) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825606689) (lf 1144031961552699470) (lf 3825606689) (lf 3825606689)) (node (lf 128108541313192) (lf 8560009904213916385294) (lf 128108541313192) (lf 128108541313192)) (node (lf 3473751) (lf 140752388227166) (lf 3473751) (lf 3473751))) (node (node (lf 10847144907794593103878) (lf 126451891093548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981896882577490058) (lf 1022395190134030348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958515) (lf 7010483408616565243930) (lf 958515) (lf 958515)) (lf 3473789))) (node (node (node (lf 1187975) (lf 9060679758) (lf 1187975) (lf 1187975)) (node (lf 7583703081) (lf 1135019264605519924) (lf 7583703081) (lf 7583703081)) (node (lf 8120901657) (lf 1044959919260631078) (lf 8120901657) (lf 8120901657)) (node (lf 141304358887615) (lf 1153043561404153892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256777027746147745798) (lf 8412553054010376405022) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029082) (lf 8486529196882861523002) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 140752387334238) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 1153043562746331192) (lf 3359023) (lf 3359023))) (node (node (lf 105014166282383) (lf 125351036878892) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940561512599404548) (lf 8412697199984778100822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941675) (lf 1153025967741452302) (lf 1941675) (lf 1941675)) (lf 3473761)) (node (node (lf 3825606697) (lf 1135002771930906670) (lf 3825606697) (lf 3825606697)) (node (lf 936861435992506508) (lf 1022399588314824718) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 1153025968546758682) (lf 1859795) (lf 1859795)) (lf 86864908500999))) (node (node (node (lf 13624254603) (lf 126452897808486) (lf 13624254603) (lf 13624254603)) (node (lf 1466531) (lf 1035947767908483124) (lf 1466531) (lf 1466531)) (node (lf 1126021967331868874) (lf 124808529903672) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293443) (lf 936852088397725744) (lf 3293443) (lf 3293443))) (node (node (lf 12550660251) (lf 1035914782559551518) (lf 12550660251) (lf 12550660251)) (node (lf 16912982202) (lf 1035940071326990412) (lf 16912982202) (lf 16912982202)) (node (lf 9003074083391570215076) (lf 7231916387398939181068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 1153049060572987452) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627843072142) (lf 963882476215304236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035937878814244998) (lf 1026940569324912730) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501029) (lf 7010456384819777716246) (lf 8389501029) (lf 8389501029)) (lf 3359083)) (node (node (lf 3154468899) (lf 9298077843139431333934) (lf 3154468899) (lf 3154468899)) (node (lf 6107619411) (lf 1044959917650018318) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 8191147090228696973344) (lf 8121147495) (lf 8121147495)) (lf 3490021381)))) (node (node (node (node (lf 1335431) (lf 117656804573236) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1026916380605972526) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1022420480244023328) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 8560145022098342395936) (lf 1007675) (lf 1007675))) (node (node (lf 96216999387275) (lf 86869472018462) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577454231) (lf 7896125300132025040954) (lf 16577454231) (lf 16577454231)) (node (lf 8523603999) (lf 114361960783934) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 8191327243009885143088) (lf 3244303) (lf 3244303))) (node (node (lf 18144022454287) (lf 9371972897029367824414) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325151) (lf 1035940072535146572) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 5903651735997144842254) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375437) (lf 140751448621126) (lf 3375437) (lf 3375437))) (node (node (lf 55528894341157) (lf 1026940568519524396) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1144039658134306916) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 1153025968278323222) (lf 17114718439) (lf 17114718439)) (lf 3408249))) (node (node (node (lf 1368199) (lf 981896878013235276) (lf 1368199) (lf 1368199)) (node (lf 7010555477762724118670) (lf 1035930175722176564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 1022425978070679588) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 6789194542823244169252) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11879456911) (lf 963857187447668766) (lf 11879456911) (lf 11879456911)) (node (lf 34638710399003) (lf 8412679170193105797178) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610177982622) (lf 15235416156) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227941) (lf 855785090444673080) (lf 3227941) (lf 3227941))) (node (node (lf 52228882882575) (lf 981880382318559276) (lf 52228882882575) (lf 52228882882575)) (node (lf 1441184869865881632) (lf 1144034160575987790) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 892971) (lf 936839991487938574) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 1153049062452035672) (lf 3342681) (lf 3342681))) (node (node (lf 127005338427555) (lf 138546787516460) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458688525) (lf 1022407284762116108) (lf 51132458688525) (lf 51132458688525)) (node (lf 811091) (lf 8191075029336124031002) (lf 811091) (lf 811091)) (lf 3383707))) (node (node (node (lf 1646737) (lf 1035945571099918422) (lf 1646737) (lf 1646737)) (node (lf 11879694504) (lf 125351037091892) (lf 11879694504) (lf 11879694504)) (node (lf 1794139) (lf 1022420481317765168) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 8560118003799113007142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117658348609670) (lf 9297996769550045495326) (lf 117658348609670) (lf 117658348609670)) (node (lf 1548349) (lf 9371972912422530613306) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 5903597691702104670220) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 936856487249608764) (lf 3522863) (lf 3522863))) (node (node (lf 122606218076311) (lf 139646432870444) (lf 122606218076311) (lf 122606218076311)) (node (lf 15369543875) (lf 8486529212276024311894) (lf 15369543875) (lf 15369543875)) (node (lf 1958059) (lf 1153030365788028942) (lf 1958059) (lf 1958059)) (lf 3391845)) (node (node (lf 11879653543) (lf 8043618181331607306286) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 1022408384407977998) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 936838893184253984) (lf 2007157) (lf 2007157)) (lf 86870478929950))) (node (node (node (lf 11476885643) (lf 138547525812336) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 1144034160575987764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956382669815962) (lf 1044959920468590648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 936853187909369904) (lf 3547567) (lf 3547567))) (node (node (lf 14698373275) (lf 1144001175227056158) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 1144026463994495052) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 936852085981806604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 114361960726590) (lf 3408193) (lf 3408193))) (node (node (lf 2214846481) (lf 112157702848556) (lf 2214846481) (lf 2214846481)) (node (lf 1646665) (lf 1035947768579670106) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 6493974572352735019030) (lf 8389500973) (lf 8389500973)) (lf 3506539)) (node (node (lf 11745452195) (lf 1035923578652573742) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 1022418280549646358) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 7305739403486046912544) (lf 7986798679) (lf 7986798679)) (lf 119852807585797)))) (node (node (node (node (lf 1597603) (lf 981886982408585274) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 1035923579860729902) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 124808529707040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 936857584882204704) (lf 2056379) (lf 2056379))) (node (node (lf 783705509597364358) (lf 6862972508620426952734) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1107989974287270038) (lf 918836586618650682) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364451407) (lf 1022435875822960708) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 1044931877553274928) (lf 3211543) (lf 3211543))) (node (node (lf 34636831121431) (lf 9371981904228622581790) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228358193) (lf 1144026463994773580) (lf 4228358193) (lf 4228358193)) (node (lf 108807456308923179341512744) (lf 8191048001141289992206) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 118761215197272) (lf 3359055) (lf 3359055))) (node (node (lf 125355601207458) (lf 1135026961187029036) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302214723) (lf 1135033558256975974) (lf 5302214723) (lf 5302214723)) (node (lf 1657386792662171752) (lf 999913476552638486) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506553))) (node (node (node (lf 598021) (lf 112159246712908) (lf 598021) (lf 598021)) (node (lf 8781505959783715618958) (lf 1144016568389681204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191327264458147414166) (lf 1022439172210409508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544902529118) (lf 936849888569131044) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879587985) (lf 86868935213086) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 9298122885732774887482) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376104025) (lf 17181573219) (lf 6376104025) (lf 6376104025)) (node (lf 3227943) (lf 972891881070067768) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614550798350) (lf 95665565057068) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13624713411) (lf 126451891093582) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 8191147080333092323342) (lf 811083) (lf 811083)) (lf 3473755)) (node (node (lf 1384489) (lf 1144052852273938476) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153092) (lf 1022421578413490188) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2023669) (lf 7231916395095520575514) (lf 2023669) (lf 2023669)) (lf 3506559))) (node (node (node (lf 1006739467) (lf 1035947770123173978) (lf 1006739467) (lf 1006739467)) (node (lf 11879645328) (lf 138546787237940) (lf 11879645328) (lf 11879645328)) (node (lf 104576584825608357357961290) (lf 1022435874480783408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249059068) (lf 140751448358950) (lf 17249059068) (lf 17249059068))) (node (node (lf 3825475609) (lf 8043699237328807100446) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 9371981919621785370682) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731139018789) (lf 6493974566855176880140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 114361826508860) (lf 3424565) (lf 3424565))) (node (node (lf 105014031999119) (lf 981886979388424236) (lf 105014031999119) (lf 105014031999119)) (node (lf 47834057990211) (lf 1035945569556414550) (lf 47834057990211) (lf 47834057990211)) (node (lf 2056363) (lf 140751448162318) (lf 2056363) (lf 2056363)) (lf 3359079)) (node (node (lf 12416524453) (lf 837765196256067630) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 1022420479036063758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566565) (lf 8560036935707285307424) (lf 8389566565) (lf 8389566565)) (lf 1035914784774340638))) (node (node (node (lf 9887652990688889487364) (lf 139647037456504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819308723) (lf 1135032458745249844) (lf 12819308723) (lf 12819308723)) (node (lf 8389369933) (lf 1022424880169648188) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 8560145030894435418160) (lf 3227913) (lf 3227913))) (node (node (lf 10805797005) (lf 963857189729648670) (lf 10805797005) (lf 10805797005)) (node (lf 34638576082975) (lf 963882478497087564) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394310) (lf 1044949472155336716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 972881979291402302) (lf 3547567) (lf 3547567))) (node (node (lf 10805829777) (lf 119852807864364) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 119854821408858) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 720658409925640214) (lf 16980484301) (lf 16980484301)) (lf 3441009)) (node (node (lf 12550758539) (lf 1144009971320078382) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 1022425977131155478) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 8191183119025716002848) (lf 16577781975) (lf 16577781975)) (lf 125353386082348))))) (node (node (node (node (node (lf 155659) (lf 95666571952174) (lf 155659) (lf 155659)) (node (lf 33538393350157) (lf 9298122879135705120814) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728709) (lf 1022424877887946778) (lf 1728709) (lf 1728709)) (node (lf 13872496543863466164280) (lf 846764697050382368) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13758505101) (lf 918821190502809630) (lf 13758505101) (lf 13758505101)) (node (lf 16577454265) (lf 8053981236) (lf 16577454265) (lf 16577454265)) (node (lf 8523604059) (lf 103360737542204) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 1153030368069730352) (lf 3195149) (lf 3195149))) (node (node (lf 1319053) (lf 981871588239163422) (lf 1319053) (lf 1319053)) (node (lf 12819325087) (lf 9298140910026889052236) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243941) (lf 5903633721598635327502) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293509) (lf 114362363379780) (lf 3293509) (lf 3293509))) (node (node (lf 11208532131) (lf 981902372551442476) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 9372081016405773746266) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 936845489583030294) (lf 7584210991) (lf 7584210991)) (lf 3359091))) (node (node (node (lf 1105927) (lf 102263642062906) (lf 1105927) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 1135002771931463726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 140754333990944) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675216444) (lf 1044949473497514016) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214731791) (lf 783713204097630238) (lf 2214731791) (lf 2214731791)) (node (lf 3825639449) (lf 1026922976333381690) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 124808530018374) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 936852088934596664) (lf 3162395) (lf 3162395))) (node (node (lf 17044242358287) (lf 1144001175227400222) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094107697) (lf 117655261069390) (lf 4094107697) (lf 4094107697)) (node (lf 128108541542568) (lf 7969714093854136991758) (lf 128108541542568) (lf 128108541542568)) (node (lf 3539279) (lf 127557308317788) (lf 3539279) (lf 3539279))) (node (node (lf 88859811084653856798556166) (lf 1135032458745249836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 139646433427568) (lf 13758980235) (lf 13758980235)) (node (lf 974965) (lf 1153049058022850582) (lf 974965) (lf 974965)) (lf 3391869))) (node (node (node (lf 598041) (lf 125353386082382) (lf 598041) (lf 598041)) (node (lf 3288719401) (lf 1035940071326974004) (lf 3288719401) (lf 3288719401)) (node (lf 1777753) (lf 124808529756198) (lf 1777753) (lf 1777753)) (node (lf 141304358953183) (lf 936853187104063524) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1237015) (lf 837756397344473118) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 981886981401952314) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585318752055656480) (lf 127558583386204) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3391789) (lf 8560262128882793775160) (lf 3391789) (lf 3391789))) (node (node (lf 88521357582479) (lf 5234917420) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953832472922519257092) (lf 139646433361998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941731) (lf 936853185627668494) (lf 1941731) (lf 1941731)) (lf 3375457)) (node (node (lf 3288670245) (lf 1026916379263402030) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 124803965747212) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 936853186432974874) (lf 2023635) (lf 2023635)) (lf 86870478651422))) (node (node (node (lf 9597722763) (lf 1035953267681312868) (lf 9597722763) (lf 9597722763)) (node (lf 3959840803) (lf 117655797940276) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066955) (lf 140754334122032) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 8560118009296671146032) (lf 3195139) (lf 3195139))) (node (node (lf 10404224882845061103626) (lf 963857187447881758) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8389107757) (lf 1144016568390189114) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041039229124) (lf 936838891842076684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 999902477678247996) (lf 3391803) (lf 3391803))) (node (node (lf 8191075032088930599054) (lf 1135009369000722476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023060679) (lf 1144031961552912470) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 1153049057485979662) (lf 8389533805) (lf 8389533805)) (lf 3178857)) (node (node (lf 1400875) (lf 8043699246124900122670) (lf 1400875) (lf 1400875)) (node (lf 14027391120) (lf 124808529559566) (lf 14027391120) (lf 14027391120)) (node (lf 2007269) (lf 936845490254118944) (lf 2007269) (lf 2007269)) (lf 1134993976576671774)))) (node (node (node (node (lf 548883) (lf 102263641554996) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 9298140893534214635566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 2007237) (lf 1022413883174158368) (lf 2007237) (lf 2007237)) (node (lf 1024123) (lf 7969849211738563002400) (lf 1024123) (lf 1024123))) (node (node (lf 81604190059559036492267526) (lf 1026907583170314270) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819259543) (lf 139646433427508) (lf 12819259543) (lf 12819259543)) (node (lf 6376054815) (lf 1044938474623098940) (lf 6376054815) (lf 6376054815)) (node (lf 3326221) (lf 1044949474571255856) (lf 3326221) (lf 3326221))) (node (node (lf 103364831690892) (lf 1026907583976079390) (lf 103364831690892) (lf 103364831690892)) (node (lf 140200551866527) (lf 1026932873280389196) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243881) (lf 675618015605342222) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260743) (lf 114362497597510) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 117655797940268) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 9371981942711529554020) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1153024868766679062) (lf 8523735119) (lf 8523735119)) (lf 3506547))) (node (node (node (lf 581639) (lf 1144016568994218042) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 963872580610506804) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 846766896543399972) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653501) (lf 140748226527264) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3288604689) (lf 837756396002246686) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289616048152) (lf 1135009369000886330) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612319) (lf 140752723689542) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408159) (lf 1153024871048380472) (lf 3408159) (lf 3408159))) (node (node (lf 52228882915343) (lf 918829986595848236) (lf 52228882915343) (lf 52228882915343)) (node (lf 1441185969646010416) (lf 1026940568519524430) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108407095464) (lf 1153009475066789902) (lf 128108407095464) (lf 128108407095464)) (node (lf 3490135) (lf 140753059315816) (lf 3490135) (lf 3490135))) (node (node (lf 11745435815) (lf 1135033558256893996) (lf 11745435815) (lf 11745435815)) (node (lf 1679437) (lf 1022399588180606988) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 936836693758312474) (lf 974947) (lf 974947)) (lf 3506557))) (node (node (node (lf 1384583) (lf 138547525812302) (lf 1384583) (lf 1384583)) (node (lf 7583703057) (lf 1144026463994478644) (lf 7583703057) (lf 7583703057)) (node (lf 12691900403601495359512) (lf 828759095103651888) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358756543) (lf 6789194543922755797030) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10256777031044749778950) (lf 8486340030305348829214) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9224227824150619963546) (lf 1026922977138868282) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 140752723886174) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 936853188714676284) (lf 3408175) (lf 3408175))) (node (node (lf 122606352326799) (lf 7516618796) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940561512800755716) (lf 981902374027870294) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958115) (lf 936856484162600974) (lf 1958115) (lf 1958115)) (lf 3490145)) (node (node (lf 7046832169) (lf 7527109347266800336942) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 1022401787338113038) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 999913476821073946) (lf 1859763) (lf 1859763)) (lf 86870478716958))) (node (node (node (lf 10403045515) (lf 126452897874022) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 119854284357684) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868826) (lf 972878681226281016) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326211) (lf 846773493143404592) (lf 3326211) (lf 3326211))) (node (node (lf 14698143899) (lf 86868935426078) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 112157702864972) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 936845488911941644) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 936856487383826494) (lf 3522875) (lf 3522875))) (node (node (lf 8191210140077751713934) (lf 981896874993221676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 1026940569861783642) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 936833394954944534) (lf 7315693645) (lf 7315693645)) (lf 3391851)) (node (node (lf 3959808043) (lf 9371864819434403758126) (lf 3959808043) (lf 3959808043)) (node (lf 5839151171) (lf 140752723230734) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 8560081971703559094304) (lf 8121147479) (lf 8121147479)) (lf 102258474057733)))) (node (node (node (node (lf 1597575) (lf 9060679732) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 9298185929530488422446) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775720983) (lf 1022421579755667488) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072827) (lf 1153025968949411872) (lf 2072827) (lf 2072827))) (node (node (lf 96217938911371) (lf 1134993975837818910) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577257623) (lf 8043699252721969889338) (lf 16577257623) (lf 16577257623)) (node (lf 52232909938767) (lf 1022435875420307518) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 8560262124484747264048) (lf 3260687) (lf 3260687))) (node (node (lf 34636831121435) (lf 1035914783230836766) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551768223) (lf 9371981929517390020684) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738633) (lf 7010456380421731205134) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391821) (lf 8560262136579375169606) (lf 3391821) (lf 3391821))) (node (node (lf 88255274378863047984037892) (lf 1035947767908483116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1135032458745413732) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 936856484699471894) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 1630343) (lf 1026932874287022156) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 102262098051124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 124808529739812) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606910140) (lf 8560081973902582349860) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14026940559) (lf 981871586225586206) (lf 14026940559) (lf 14026940559)) (node (lf 34638576050203) (lf 8486466146488078221370) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530088606) (lf 122059750137950) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326245) (lf 8560145035292481929272) (lf 3326245) (lf 3326245))) (node (node (lf 52231030431767) (lf 1026916379263352876) (lf 52231030431767) (lf 52231030431767)) (node (lf 1597507) (lf 125352379449422) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1153012773601722382) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 1044957166320730204) (lf 3359067) (lf 3359067))) (node (node (lf 15503515811) (lf 139646433361964) (lf 15503515811) (lf 15503515811)) (node (lf 59929625468997) (lf 1022408384273760268) (lf 59929625468997) (lf 59929625468997)) (node (lf 811059) (lf 8560009910810986151962) (lf 811059) (lf 811059)) (lf 3408255))) (node (node (node (lf 1646761) (lf 117656804786262) (lf 1646761) (lf 1646761)) (node (lf 97318457376912) (lf 126450682937396) (lf 97318457376912) (lf 97318457376912)) (node (lf 52233044189211) (lf 1022424879364341808) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099197104318) (lf 1153024869840420902) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2214797335) (lf 9371783745845017919518) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 1035930176393625658) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 6493893502061884063756) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 1153029269363392572) (lf 3309873) (lf 3309873))) (node (node (lf 105014032031887) (lf 918836583665713196) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369609413) (lf 1026938370301657174) (lf 15369609413) (lf 15369609413)) (node (lf 1859787) (lf 114358739501070) (lf 1859787) (lf 1859787)) (lf 3424613)) (node (node (lf 12416524455) (lf 8412553062806469427246) (lf 12416524455) (lf 12416524455)) (node (lf 12322920488879339946054) (lf 1022413881966198798) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389599349) (lf 738678305993293856) (lf 8389599349) (lf 8389599349)) (lf 963857190736281630))) (node (node (node (lf 13624369291) (lf 139647037456496) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136882) (lf 1035953265466703924) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869901) (lf 140754334187576) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 7969849220534656024624) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 8043744273325080887326) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 8043744298613848326220) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 1153024868095590412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440961) (lf 999913479236993086) (lf 3440961) (lf 3440961))) (node (node (lf 270367) (lf 112158239719468) (lf 270367) (lf 270367)) (node (lf 4899528773) (lf 1035947769116541018) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 6789122477532624715798) (lf 7315497005) (lf 7315497005)) (lf 3285391)) (node (node (lf 12550791339) (lf 95665028448302) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 846759199962005526) (lf 1761491) (lf 1761491)) (node (lf 17114783975) (lf 936849888300695584) (lf 17114783975) (lf 17114783975)) (lf 119852807585799)))) (node (node (node (node (lf 106663500660870) (lf 1026922978682372154) (lf 106663500660870) (lf 106663500660870)) (node (lf 34637770743823) (lf 9298194936729743179822) (lf 34637770743823) (lf 34637770743823)) (node (lf 103367511432038939215151126) (lf 1022435873407041568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8560181050895361425440) (lf 2072701) (lf 2072701))) (node (node (lf 783713206245908614) (lf 7527055295275178770462) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107986675349635222) (lf 9298077849736501100602) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909873183) (lf 124807723843652) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227927) (lf 140749300269104) (lf 3227927) (lf 3227927))) (node (node (lf 52229017165847) (lf 86869472575518) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228358177) (lf 1144026463994839116) (lf 4228358177) (lf 4228358177)) (node (lf 108807751456828358694338600) (lf 1153006176531857422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 999917878491463768) (lf 3408207) (lf 3408207))) (node (node (lf 15302172834) (lf 1144034160575987756) (lf 15302172834) (lf 15302172834)) (node (lf 6107553867) (lf 1144040757645934694) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 140751448227862) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539321))) (node (node (node (lf 204817) (lf 1135019265344110668) (lf 204817) (lf 204817)) (node (lf 8781505959233624260750) (lf 112155421147188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 1044959919126413348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902529086) (lf 828752497564123172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027071633) (lf 86869472083998) (lf 14027071633) (lf 14027071633)) (node (lf 94905178115550791936065562) (lf 9371909862027747311674) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376103969) (lf 17181728976) (lf 6376103969) (lf 6376103969)) (node (lf 3260711) (lf 114361558073400) (lf 3260711) (lf 3260711))) (node (node (lf 88521357615255) (lf 1135002771930857516) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624729795) (lf 1135033558256894030) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 1153018271159943182) (lf 811051) (lf 811051)) (lf 3490139)) (node (node (lf 2751782949) (lf 837765192095268910) (lf 2751782949) (lf 2751782949)) (node (lf 12249124504285601153036) (lf 1022424876948422668) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007267) (lf 936845489851465754) (lf 2007267) (lf 2007267)) (lf 3539327))) (node (node (node (lf 1812045835) (lf 119855828041818) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 139646433083444) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 124806381666352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249059068) (lf 936849889374437424) (lf 17249059068) (lf 17249059068))) (node (node (lf 5972959257) (lf 8412634118803669221406) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 102262635364410) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 936836692818788364) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 999913479102775356) (lf 3473717) (lf 3473717))) (node (node (lf 122606218043535) (lf 1026922976333217836) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687948871) (lf 1035945570093285462) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 1153040261392826382) (lf 1663147) (lf 1663147)) (lf 3408231)) (node (node (lf 15637749925) (lf 9297996778346138517550) (lf 15637749925) (lf 15637749925)) (node (lf 14027423944) (lf 1022421578547707918) (lf 14027423944) (lf 14027423944)) (node (lf 8389566517) (lf 6789194540624220913696) (lf 8389566517) (lf 8389566517)) (lf 86870479208478))) (node (node (node (lf 9887797105876965343236) (lf 1144052852877934716) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416606375) (lf 1144039658134208564) (lf 12416606375) (lf 12416606375)) (node (lf 1567320846287716428) (lf 891816086956720188) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3260681) (lf 1153025970023153712) (lf 3260681) (lf 3260681))) (node (node (lf 12684894363) (lf 9298122870339612098590) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705583) (lf 9298122895628379537484) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 140751448145932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 1153040264614051902) (lf 3178821) (lf 3178821))) (node (node (lf 10805821584) (lf 125351037091884) (lf 10805821584) (lf 10805821584)) (node (lf 7047028805) (lf 1135026961187209306) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 8191075027137100775446) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 26941055131661) (lf 8043744282121173909550) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1022435872735952918) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 8560118000500578123808) (lf 2023655) (lf 2023655)) (lf 9060614188))))))
set_option maxRecDepth 524288 in
private def p28782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fa27bc4cf09ed40d612485a0a00f401c819c4a914b540c67f58628a05f0ea41d58817003d40b61868652a0570c4c329502989ae136c0dd50279ece18f2812c6770eda150a39fc6730e7d3ffe30e8ffea04715cc23d9021893a184480f86230f4a19dc39b87b31f3d407e24e839f0b1e18442d385ab0c7a0f9422e501d8f521ce280dc3ab20330ea400f5017874e0e8c00f43e587ca1ce280ac24b0b3d404e13582d2a023136426d801ea01715f42bd8a8d201629ea807c3fd095a11d27fdc6110c7a190c2f882f91ff62a0a806c5f3094618f238cc7810e31402e2ee8624a0131e9c3d4877aa00f0c1c45f50059ea61de2801c3f70881400617386249ffb0e6c3088ffc9fff0bac31c4ffd8f6e19c439c87b30cee1e9423d86230b5611727fdc1b913953fe62c18ff78c2218fa7fac24b0b413fce2bd85609fe309ac30e830703ee3f227f7c4d50bc615e42744fed8c02034c14e4feb9f8a1eca7f4c2e712a11b562e884448ceb19d436a4fe78f321d827f2c1ef04453f8e0f4824504453d967b285429fc30d7c27b4fdf81ca36d27eec7810ee53f6e18382ca9fb314d42a085a1042e0f627ebc54107b13f561fe8601095a034c2224fd381ee0b4a7e8ca8f0c7b184431e4fcf8bca18c27e6c45d077e1cdc3da87149f9709ac7e447678e161d9a7e4c0ed05a53f1e39b8fc58f6a1e92368c7810da119fe3bb867e9f870cec1b64fc183a6061c0ce4fbf87fa11ba7dec60101a93cf62ff8f3c884b109421585d29f773eec6ef81d11bdd3eee0e681cf1bfd3ede01b8fb69f6b3ed47134fb99c3a0ddc70c4fb7867e0daa7dac37f1c313ece01a81d700b13ec623585609f5f0e141f34fad806e0e2402c4fab89ae18642fb85d28d671e8c359470b8f421c2a7d4c6e70f521aba7d3c60f0dca1bb433b86730f4a1cfc22f84610b5614cc315413d85fa023409e4fa58c2e15e42f186329f470e4c02c471b8e36150c33987749f0b0ff430d847507520db27b9c7b50dc90f9633887b687bf0f7c02a83e49ebf174423a4f3f9e7e11d27a3c4cd0bc215c47c24f4581a610fa668c6170c712e264d58cd1173a2e2433b8747173e3dcc48b8f451e8e3d7c5ba80ef0c2e3e8c2568b5d098a11245cd44e789aa139a7afcf5f13553e6e16682cf0b86153431c4f5f973e33445ce8f47090e3d7c7cd86611dd13e6e1718a809f3318042e94f5f8c220b541758ad7150207ac17a826105721b9c37686710ce61edc39f86410c8616c47cd4f4799a22e7430b8b890cee1e4c7b98917173e18447af8b75090e11dc589857d0bca18e416a82eb15ae2a040f582f504c20ae437386710f6e3d1a7afc6170c2203bc7d18f990f6e19c43738f430c2e152c2a985e50c720b541758ad7150207ac7af8f7c9f470fe42374fa187f23db630d83a508e533465cf8611171219dc3d28f9115012e265cf87370f662e247a28b9f1ee6245c5ce8fa10c222cec2c786430c7a0bbc2d88fa30cbe0bd417c8cd115ae286c1358f6c9f47038c0778b7508f2117a7d0c4811f322dd423c8b3b1f3f18442c7839f0c7a16c422e4f99890218442568b5d167617cc7d04f4589222cea5c4c6e5173e18445c482d505d62b5c54081eb05ea3df25c4cb9f0c2e1ecc3b68f73122e3e645ba80ef171218e42e08f45090211ba5c4cf9f162615dc30b86110a9615342bc8f4917122b5c2668b3b03d6163c1cc85429e8b18445cd85eb1e893e862c7863c9f3f185c2be83a50c7217042394f998c2e2e7c7cc8b131f3b15f47a74f9b8a7211727ccc4870f661cdc3088477073611742d88f459e8a18f27b9cf7317351bee33a86fa9f2f3d4c3a34f958c5214d415c4f9389aa0d5c2764f918bbe15d417486249f1f18747c6c26b05953e2e3088f8a9f0318447c086770f4a3dd437386710f6e3e2e32086430b4e14c43124f75857616b47ba4f898f6e3e0e3d486e69f03184437287b3057616cc3204f7d84c20ae27b9cf73173a185c5cf8f7d15ae3e047c182ef0606286c13581f705953e0e7c18a809f0f13347c2c19509c53e0e5cf84950bd6184432087b30cee1bcc0bb82a906620b8c4d54f819ee60bac5ce4f7d973e17ac24a8611060219043d986770de63df416a8a811eff05dc15483309efb2e7c24a85eb0c220c0432087b70ce21b9c7be8f7f01c60af40f589aa9eff3dcc5ce8f7f0cc237127bfc61701ca2dd42f286390a963d0a7bec2d715013dee30b8f798bca198431a4f73973e17ac24a86110bae3dcc23c847d16ea2c4c30d83a507f211cc07180f515ae0c0432087b30f6e19dc33887a50dce3dd417089aa9eef111c0b884ca9eeb0af429a86249ee72e7c2f584950c223dcc3d286770f660bec3204f738bae2e7c30886230aea26aa7b8c38f0a593dbe30887370e7219dc33887a50f6e188c298863c9edb07dc1694f6b8c2e17942be86610c613da613582d09ecf150c3db8f658f521dba7b1c5d70ae618927b0c47908c13d7e177861715020bd45cf8f3b09622d745cd8f5d889217bc7adc5db055218227acc61301ca0af27abc2430b220be4197863f1eab1bcc7a9c7b50f653d462ba82e70c513d3e2f286389e9b1cdc33b874709913d2e07a8f4988e617441684f478c863d162c78b3a9e870fe42394f4188e63cfe200801e9e7b135c2cb81b90a053cee2fd86588a4f122c1cc835f07ad149629280570a4d) (ReplayFast.packedGroup 6 0x18a43d287a70f6a1ea439b874908ba13241f68a67096241227a1c7370f6a3fa23b7c67714e2184c23d8a8f058a096430e82eb0ede15f4525839b08ee416c32782cf01c603b42309057117d1dbe175847b151e0b1430e905b0c9e192c2b085cf059519de33b8a8d058a205c3b7846b05d641f23b7c6770ede2a3238ec7a90e9119de30e907f206a40bc2a58677207a3d0a33bc47b151e0b142b185450c1e12bc45f8259150e19dc525857b14f6177431186718f4e19c43a490548cef11ec54782c50956299c52d84af117e09641cc90830cee1c741eb852706b62a0c2fb9080a107183c7f4c7a51fd1420627e85050b3a1de433b871d07b2023479e89caa06b11ec54782c50956299c52d861d102e135c26c85cf15060dcc1af8caf0c9e0b4c81e8caaa05f41fc23d8a8f058a12ac5338a5b095e22fc12c861d102e414c4e5808d205e15842ca8a871506159c1af83db0e3a19dc3bc9034a05f183c1628a5b04b2205c1cb902f08d60e9483e8a4b05aa15cc314904107b1414e30e830d0b32414a83fca5b0b0a2a1a829c56108d60eac1d4905305a541063d28fe18f6a1c72725c4cf1fc111ee52d858f08f61ce433887b71c953e362f885890c793d860dc82369e9702d404d447b8c223d2c16a8f611f1a410453882591ed211742d5847b151a189c3d286770f663e7c52d505384de007a820c47b151a184430e90311c961ecc33b87a5210140e62ab85cd08e540c62c78a5a9f1b3e34538847b151a18741fc902f08e540061af84f29f1b11ec23c8a8c9e973d2c7b0c0e308f62a34308825901ea29c47b08f69873e296a23dc2eb08f6272c0fb861d1f1a11ec8294f4b88f6272c0fb861d060a0b3a3b7c2eb0c3a3d2a3a7c1e1056111ee30882590b220be4843847b05aa164430886c70ede1e9c1758a8d12a207a42ba82432062083c312807b0b5217742a18a7b072e0ed4525900b06ae0f4223dcf6920721644308861d08f62a343a786710ede42123a7c2f90b22184412c907e88f711ec7b480e305f2164412c86110e9e190a23dc2f90b22184412c90410ac6420c546847b149615ec4a88a7b0bba190c3d986770f4a4002841d04105f21644308825921061dbc843c67120ff1edc32150418c3a41047a78a8ca08340f47b4c61d20822a347a7861d0a9a3da2820d08720fe4102845c2e72113090c1995087a0fe29c48438a8d12a215d48108a5aa10f096417c85910c22190c3db86710ede41fc538861d210b3d3c841c5630afa15e4525895114f60e6c0f484cd0a854206314857314960e947a1507f902e41f630e8f4105a23d24137901aa0f718ec7bcc2eb0c3a3de27cec2eb0c3a3e72353c7a10d4d19fe33f804a9e8318742af81fb03fa3d02725c6111c9541e60ef852ca0ef1dbc3d4871e8dc71d14371507587da107a839c5fb0ca141c630e830d0cad41be33b86c4a0db1724165506b8b0618f2834c7730a85419e1fc846ca0cb17e432850638c1e17cc32050198c3a1744137901908e9418630e846f0ba20b4a82fc6710f4d3fb61358feca0bb19dc3d28624a06315d417390311c9541660fb8560a0a3405c2b0504b86ae0f2a821c0ed1fa53fee30e81f7061a166416585c90cb13e6e37983329ebf1ed439b4e4b84b23fec12c86430c7a0bbc17d85f3117e3d7c53346398c22190a162d0430c3a0bac1628a7101ea11bc23885c10a9618e2162d04305d6412c12c861320a2292c1cd905b1c960b1423080e31f350b1682582c520b222fa82dc2eb0c3a3b9e2f286349c974144525839b0c26410c175904b058a22fc12c861d20b2118407185e50c723b9c2a6857905a22544137819f1c96080c74d8661061a095282cc25920af1cdc33b874720ab05dc2645053860a272a828c61d20860bac7ce504f8b1e190a825d0430c3a0bac82580f514e211dc7ce8a4aa097410c30e904b05a2170c2e8863908de15f4538904d88ee292a825c54d1e9d3e6e30e8f9aa0871874546904b207a410a825c66304b23ce2824c177117d411e307857505ce090c3148333208b1e9c3d486f4a08711e4817847114e1410623c8a70a07702346a5474f8c1e1ecc3db86770ce21e9439c903a8ce719cc3a7503d88f240e281dc46108be14cc2d58622a05f11e423e8a71074a292a162c2c5202703b47ffc3070c3a404a7edc61d04d63f6a162c0ed058a3f4e30e826b060e0b32162cfd3058a2a3c0fb89cb0a9a096417c8f050cba18b47ff4fd38aaa18741878f3a9f9715d4818863c9f930fec00f449b8c3a0c3c32c4259893607f40fd855f0902187440b825914e203d479f425984b2121c5474f5f84d6401a12cc49b0aaa187418484811e75095612c805304a9126e30e8fcb151e4104533849b207629c4817826f14b6129445f830f1fa5126e7af904114ce3f2c54784810c3a40f4538849b117e0c3c32c85c91f9140f6240861d20863d7c7e58a8f090218742e3903c9ebf41045338fcb151e120430e855314b6125c2528a71117e03dc1878f5f05a54106240861d207629c41fe90410aa6410e07a8474a0833f2c54785f90902187481e503ba07622fc81fc49f14b540f618486589fd33fa4314503b84d63f2c547861d061e3f22803c60101a60a8a7e5d0070c3a09ac1698fcb117e128481cc0f514e13f2e30e90071f95110e3bc85a0887b110c2e3843ca06f3fac30885f10b12)) (q (ReplayFast.packedGroup 6 0x3d82372d06f0dc9426e2ee856d0c4b183c312503785f640da84cc6df0d971e043654fc59eaa0cc2313c60f0c4d3df60f78f7c9ec318947e28f608e471e043915097893218f282ed05d0dc940de30790370c4942561308274a12709d43acc7590f021b7a848c7570f321b22847c6d10dd51b363da86cca11b06546184c4d837e3132613c04b184e020a842cf730de51d863b087990e4141ce3c087588cfb1e4433e804a845708ac0dd47318e621a6e3d0869a8f131ea43c485baa04311e4810506d8832210a82dc21b0832202263bc04b00fa309e343867a966b31dc633832d184d2cb62418485090e2cb2591cb2316a6122c59a4b23891a1244591503185ea40c2824c033006a0a8a819c5e10f171e643c585ba8db71ea436d46918f421a42818c2f114511a1e3d18686a05b058414f5027817a0162805c0bf00b13f4634387a30d391ad63c886b49f9f02dc02c4f4f9eaa0cba7a1c1eb05c20af2786c6171e9d1b9e15e86e708c939361fe834106d51dce1a0833b08211cde05f817e8e5709bc80b46ef8c32166481646e78dde1bf43a043b18c3217dc2ca865286cf186c7e742c58c2e3f3a12cc25906ce28e4162905b15190b161d88a7108f22a1c395895105aa0ec4538861306ce28e423d8a8f058a09642b186290f4a1ed439b86e7117e092c0bb8e9f1c5e1db605e817e8e570d9c51c847b151e09642a685490a8a0c24392d06d0ca519de3cc872a87630d9c51c854d0ced0d9e1d88a8d0afa292c7a1836714e2152c2a487250902419a392c3b1151a2a1c2bc8a7b14b616142b184cd12a207ac30a85430eda1ed43bc859d0a0e2a0c28287730f021eec2a385450e4a0d6c27e85e90bee3f421b3ca5b1c9a299c1b3848107622a342be8a4b073625440f5857914f6133454386150ac6151c2a285850e4a150c1ad876d0f6a1de42ce85050a0e2a0c2fe84fc9c9b0ec4546857d14960e6c4a881eb0af229ec2668a870c2a158c8058a8f1c9a296c2c290269c9b0d9c24083b1151a15f4525839b12a207ac2bc8a7b099a2a1c30a85630a8e15142828507150617dc27e835b14b61c962c2854320ee0f5a38ac7510e490d9e1d88a8d0afa292c1cd895103d615e453d84cd150e185412c85630a92151438a850715060d9c533900b151e17dc328436787622a34543857914f61c542838a830a0a15f412c85490a8e151483285fd151e13fc27e8fc106d20d9c52d8359093a3c3426e8e4c8e2b0ec4546857d14960e6c4a881eb0af229ec2668a870c2a09642b185490a8a1c545339065151e160c813c5430eda1ed43bc859c8e2b0ec4546857d14960e6c4a881eb0af229ec2668a870c2a158c8058715151d402e2c184990be6409a7eec0c100b13da637e86ee87630ec44a847b3872210f23b1c7810ec51c5612c85490a8a41ca1d8c3b10f6a1e9417086150ac64124805847d149519c62a18fdd0dd50ec60f582e10c2a1b3437287b3076229c438a8a8f0ce222fc18082b90b6640cc32046718d9a0ec45388715151e1ecc7b484ad206219c45334f69876229c4077854b0a92423238ac715210a22fa38ac1eb04b215242a285fb0ca60bbc18989cb14b6190e2c9808d048608921d8c6e503d60b8412c85490a8a190c45f8f5907620bbc54785fb0ca5190e39b86150c862a3c84086e78962299c52d8479073e40f2321c1eb0c2a40c43b685630c86292c2bd8a7b099a3da42a14643a046296a12cc259150d0ec61808f5884b3096454786430762121c538464384b22a3c2c1847b1472184437382f50c851b9e12c8a8f08f628e430885630f661ed43d286e7149615f4805895105c22a32373c7bb0f021dcc12c8a8f0b060ec4538847b147218442b1839b1ffa2a342bc8a7b12a213340f5854287630964547847b1472158c1d886e70af215f43178a7b150e292c4a884cd0b0607ac84787b50e2a1de45258a8714b60e641df85a1040e0f7c76e508f8c221db42a18f438732296a373ca8d12a20964547847b14720ec482487a50f6a152c2a482e103d60fe47a186e714ce3d8418088bf095a11b27b0c7b30dca18fe308863f0b660ae27a1c25920622a3a373c7a50f6a1ecc12c8a8f0ce311ec51c86110be60bd431f43b187f22a1c2a4854b08e6038c236848104b22a3c23d8a390c22158c2c1865b0af215f453d8a4b12a213340f580ef117e0c0432187b30f761edc3da87810f521d4c3bc87730dce16842a182bd05820ec410185ad09c509662a5854904b228e47a18a710ce22a342be862f12a20b641fc846d0c9e12bc1ef88bf05e63b3a338c259147218542b1854d0a8a423c3278a5b0ce211f4525857b12a229ec54382e10b0a402c3d687810efe16842ce8241048a141c4e58f61150519c67a18a71211e120412c8a39210a22fc3389048a11f3d0c538854b0a92419a846c3f908e9421e7b987a4a10b12bc84050838b3e090411b50818a92151418a8f3aa0ff15242a28f3aa09318542b1862905c2254281ec3ed0906117281ac61501ca12242304f439e86198c12c8a390afa18bc543895105b2092c76e8e6f205f03041f48fe980ae09727a1c47908ee2a342be8a4a8edf0bcc7ac42598a9a152c3b78677151a29c423c854d0cee29c452d839f0a961dbc546860f058a193c12c85631fd23d0c2304fe98a9615343b78a8d0c1e19dc53882590ac6152407182cf05aa) (ReplayFast.packedGroup 6 0x15042304f858b263e128a0c1fd059d44fe28284fea27b02342c98224a27702342c9909ea273175c8625137873e02342c983d8a26b3e9c15d51338a0a13a2392c5450a9a1c92898c5bd0b86194c897c555059544b62cc81f70e4944ae02a817ea25315042324f199b46106478c435186a210423cec6730f39449e25482fb209d44962e9825f0575448e07a907ca24303d47b6511f85b207ac15e511d8eae1ba288dc0ff19a144661c68452a22f0aa413b51158ada1774311407180e20282889c3a520cd19462fb85950ca144462ba82e70c493dbe7b7845d0a6614e43118feb0c79443e17d8640a21b14141ad84fca217111c302510987f21042883cfeb0c4944160c58198a1bb0cec1b54fcda1ba3f34881c39508a5440623e90c520a7414c3d750ff88fa3ca287ed087057543ee2ca85f7070e0e5427e50f98b2a17dc28184fd03b214ba87bc34521eb0fdc208409583f2025411d50f38dfa0d3a878d01d08b943be1a386f1009543b63d186050e531ca43c945bb8e7e16ea86bc57921ad02660378098a1d7417c3ca50e983ca14a2873c5d90a12181a3b2c7570e751d7e1cf83ed0ebe1d9480e87150e5e11941ee81270845439620e86770e75438e0fb82caa1c301bc0504fcd8af63f3286fc701068d43761fc83570821033606690db8d3619ba86cc5e709cd435e2f184e6a09715ec82550d580de3d2a869c06f013543462a58630a19f0e9423650cd8af20b12865c47707361dfa864c59920c9431e23b902aa18b11f4861c5730c453f662bd8fd8a18315f416250bf9f8e189a85ec0b7013d42ee391873ca173045426446378afa18da834c42908a5414e33984c4a07b15f4318502b87361172813cd2f023a344a800c177098d3ff60ed81a09fc70e7c22e4fd98bce3f361ab84e69f97112430242c183de0b027cfc1e30a593e5605a809e9f0b07a43ba4f7d86760dba613c021184d3dd60fb90528dcf18543734f578b263f627a8c6131f993d263078fca9e87183c7ca4f3f8c363cfa3dac60f1ee91ea63088f568f4717d480047258c321c923d0c5671ff91e6601b8f848f2f18747a44791893a3e7a293c58b0a4d1e3e30c902a8f1b18547be422b806a08aa3c3c1e1204d1e0630a8f428eff184c81e47778c1e3d423aec5871fc51d5605c825c857b185415e44df899a137a279c4cf09e5065e0118196869b00941a64349804a0d221a3c025068d0d2e012834a81030084040407d804201f203fc02100fd020e0108082819b00ac06640cb8056032a068c02b01a1033e01580ce819300ac064408f8052023a049c029012502460148090834f00b40d341a9805a06a20d2c02d034906b601681ac869f00941a741ab805a06aa1b1c02f06c50d96017836486c300bc1b046418c22190227ac4cf09e91b1e3d486c68e2f1ea438b47518f521d52341c7b50d051ca63da875c8e1f1ed4394466b8eee19aa382c7770e091afe3bb86be8d171ddc34546978eee1a5a381c7770e1d19a63c886688dfb1e4438146bd8f221af234fc7910d3d1b8637e86e08e5f1d4439746b18ea21ac23bac78120d11dae3c0877e8eaf1e643cb46dd8f321b72384c7990ead1bc637887088ed31bc43b547358de21cd2389c6f10e251d163a287688daf1d1436b46c18e8a1b02333c7a30ccd1c063d187008d531e8c35446658f42199235cc7a10d7116ee3c785ba8ee31e342dd46838f0e16ea2a1c7750a851a063b8854280971a0c025467b8d02012a33cc67b009519be33c804a802319bc008466b8cd60042336c66d002119a633480108ccf199c00850b789420c0407282bb0b72184415e85410b6614ec32287398f6e1ea439c8464a09f184482742b98c2a0ae2160c61505810aee30a82ba857f185415f46238c1e188a315c60f0c5518a630786289ec7183c7b146458c221912230c61308c11196309846488bb184c22e445f8c26117a231c61308c5138626684e089c7133427150ad806e42b2855c0312155417626c905c9e9700c47a54e4d806e3932838c59920e1419630c90649f7b00cc7de4ee78c2e3b9a7e1c0371f8540362c7900ca01f186c8074fbf8c363efa0ddc03503750dbe01b836e86e700dc1b9436d806e0db21b5c03706d50dc601b83708cab186432a46538c32194a32bc6190cad194630c86508cb3186432c4f3b8c323cea238c61b08e111be30d846e85a7187416944758c3611d2236c61b08d911ce30d8472a0cf186c83346358c2e18d21a1c4d906850276018809c814300c4050450389ae140a06ac03301a9027e018809e813300c404c409b8062026a274c4d509d113ae26a84ea8a03135c28044ff89ae13fa27ec4d709f90b2e30e82ca859b187416642cf8c3a0b3a168c61d05a13e463078f9089db135427646378c2e18da319c6170c6518c630b8630a143183c85050398c3640e2814c035205141de83b854299d3081c1018ce88ccb199400850b580e61582859d0b30492092c49f50b39446090c4da434186de13641a085d287ff0ffc00f50b18ab2155c03c9010a05b40b414d50af9c123abc1968e72a15b0cfc1b650ab80e6026a854c1f7060a08ea853c031006a08e2852c571032a0832851c26b060e401a850c6130c222e1a84fc39907b14276766832d1c6139666a6821b1cb141be2488487166541761c3838d06851e9e307905c8e3b1c743d34f618c1e))) (q (q (ReplayFast.packedGroup 6 0x46561f69194a467177c2ee89c6859709bc0fd82caa46313b40ef84e6a3cb17648f2416f806600c40b7522f81ee406407b8f3f05a540662e890189e7f157c0fd81fd1e7d48b61f68464a4570c2479d522983ca0ac28eed1dd0f25489e0ee81a0a44b119439f87bd2019488e883863ca4430fb49104f6f88f23dba008c6f100211e8e26787a288d317442348f4105a5488623c8fc78c463f1c7f1521f8bde11e4224862321d6181290ec5fb22a542e61cf85850ace11e431187ad0f4a1ebc3918f5f0ce60f6485c8460a43712ac32c52199bce38341908df6a1db1614267850b21d9485e3d6876b0b39406623a83ab2031425e2f99096a42b144430252139fd6413a8a9c61d22a548463dc87570c093e4e2f38f92a3cf15c4154819523cd483e2838581202948368f18604a417181439484f2a413122480052079fee14ec15c52058c0e480e3ab877ca403092c1065095855242528ffc5fd09f940562b590148ee31dd43b851fda2fe3fda8fdc58305ea46828fcc7bb0e460f5a8fbc4791fc647d639f87af0c5147ce842832ea3e307ac15c51ef8a0a09042cf51ed8a0a3f628efd1df0f7547ae07184811f011d463a8877aa30b46143dc51e98a22479e27091e30c0d479628884dea3c71d443ca51e19ea63fda3d0c583090e1e8431e51df8ed6167a8eecf530c79476e2ef82df0c49476607b8fa0a00b401431e51d781ea3e828eac3fd1ed9471e18a80d49a0308840d24ce38b2e08da1e9c42f01a90f361e9854b0799228e13781fb05a1000e001807e8e271c4c36146d7872a14b233dc7130d49195e2ca865884a319ec36b82508127195c0498e3102ee228c751824904960c94782878f19c5228e451805700aa1e3c12d48a381263cb404988a31d4624c606083e69147195c0498e3102f605dc124824b1a011a3e1a386f10d1d024e04991c704921e3c2fd8655062a24c424988a29a030f9c68083de914724c424588a2a3a717ec18a8654a3a303041f451cd81760f9a8e3d1cd238d0036064800d034947363c78254a38f195c8dbcdf1097e3a7a498c9f1091e22823d9c4852355195e4988657236e471a32bd1c71262024c229805500ae05fc32b825b1d2209243d991cb87f203bc23751c792623cb232bc599062e195a8dbcf23097a3ca2719c5450aa60f3a498c93113e717ec32a4931862a1cda3d9c7b30906122c4f947b393fe12144f840938bf2195404989310e6e02fc0a483e7070a1eca498c0932396092c12490650aa617e432a90c91e5a05c449891c7090a220449a8143201d38ae7b98d038de60cc2049c0932396092c12485f90caa4324714817719c70c544404093a396092c12782490bf2195486483df075e340c7188e2b07ce02dc05d8d2f19c6017404086850d22023c24980929c5738c41c98385072238cc21d8e2b087a0ff41428e010c06283424289f8a13b015c8db4d03a3960cb40bb83df0496093c12485f90caa34041f38385072210f4142909d09823b22680c0bb239a340c02e8d00a39b02dc6b284bf1ac5340e05d83af011e1a4c34380831a03340c25f8d00a39717e432a90c9082647441ef91cb075e3a8c8e68e9907220f9c05180bf016e02ec6f88d3f19e205dc0bc805d00fe1a24342869f0d2202441ea8e87085e033c6c551d1a192095474851cf86f619f28e6c447098237c439b80bf02920f9c1c2843ca39703041f391c980ae096a8e3c111092638c439b8f2ca38b159c2ef82e50c491b5630080d30daa401a8e1c5ff0b2e06e427f51c1866a167c8dfc76b0df10a8601a81af00b10a6615085c9053146f60f283950a5d46ee20184090ba5465e0589196a37302ec1e383e0a36f014c1f351b580a614a28d9c28b0502174a8d8c2910ba50f8e05b83e2a35b01748d651af8d0e1a4a049c05d012546b604891a90d2546ae06180e901961a7c35551a98d0e01fa8d3c0670162026a31fcf531ee618fa8d2c6f50de63e0c7a9863ea347173c2e2829ea34318548cf87750dd61eec31f519f8b5e16dc8cecff723373e2415c518b8236035c8c580c30d2a1a7c065519994760b644a9496785c60b5c4b3519780ce02228c2c7570c0d460e8c19184a32b17bc22484830839464e173895aa3231a0c3c9518f8b660ae28c6c0c30191462e0318090a313060c0d45187995231242788cc2a30b0b6c4b2518385ce0b64572518183de08927bec3831ef945fe3ab87b8a2fb08bc05a8252a2f70b9c16d82e512853ea617e81ef027a3ea415e51799f2e13228bbc35b084545d630e826b1f31459e1359166a2e7049c69151718dba09da8b7c1cb0cfd45b618681f70dde1724169515584d60c248aa9156a2d70b3416785c90aaa194a8b4c26105ae0aea8b3c30503ee0b4a399c67f0e6545962f58640a25b0c3489647338e66113a8b1c1b9054544d60729134a2c315cc314515f8b6214e422e504785ee411a8aec2f703d244f28adc0e505e61ed28acc1ef0edd44d616d82f32269455e2fd83090ca545562aa82d28f6b0b6c3da515384d6174a392c1950bc21382181c3030e4944c616f878c8e4b164431c4633a2621c94319478f8bf616643c7515184da06ea8a1d143057d453e0ca827492eb15cc4ba514d8ada15d44d1514b9c2e0b1c6dc5149873640d2897c6550cae172489751458bbe15d48a251478aea188a4bac57512e94516174862aa287) (ReplayFast.packedGroup 6 0x13b49188198a0c70bec2539062a64f07dc18582d2a1e3425c1f6849921e21eda992d0250ef14c8e0f283890a5d47be2cb823723de13fa7dbd1c31e7a0e247268fb708e54c861d5801ea63f10041d4846ca63b461440552598c2a496298dc1e50a5d477e2c18565101614448ef524f85ae06548f8924f21294c5e16b8565262e1b948f8531985c6090c0f490a4a2af455c2aa930aa62f06540f59200a107165c8e181b90a0a420a982c7a50a764c12373c4a101ca18e4320853b0a7216c437353159e7a470c984c38906d54816902859ea20f441c7fb5131a3b6421c89851f184c20b748f8528986ee4a228fbc48523ed43b62fa90eca3cf17848f3475f893e1d7a1a0c03706813d461cd8f50a5cf0b5c98452d587024b9a8d6c0a523594b0e2b392d4a4eb0b6493a52af838a4aba942c5eb2585467e031928489f7121c27d46d783ca1b5a85cc493217114de29b919ea307187c8c14fcd8bce3f3297ec5f925f9402e019900a8427036c10950e78bda439a89dc49322754bfe2fb92fea5d30e2497451e58aca47923d1c58b0f454c4e0ed819a92eb159c4ba514d8ace4532115c1d5045510d601484348caf17dc32b53118afa3c32987c38521593f0e1c18fc2a61b0b5c1249308a6170c247c750958bb64252984c2f123e649e289bc49f226d4c1e0be8058a60b3dcc15c5303874a11c2980c5310a6a467297fc4b10cad4bf62ca8657086e140a97dc1e100b14be60ed8198a5ef078c29752f58bce13aa96fc2d725bd0dc61c28370a5e7101c20785d2a5e3054c86945018bfa1402977c15f21794bb601580db0cf94bae0e284dd0306065a119c1f9046642d2974c4f906d91cc605b803d82b2434a000c001007600f4227873101954b9e0e880e10cf9001601286fd0cfa00141a351ad877246b2972d0f90a494b8e08a8c6a9f47078c7d152e180ee01d42b052df84c249e49278276a5bb166418b8652a5b70b94154909b21d6439a96cc0f120214b5e1cc83bca5ab092c88892d3a0121682968c38506d908f602a8452846b08f42aa8234844b161c11252cf8b3216544fa52cd899e16048124bef8af22fba965c7bf0c714b26238847307fa12ea963c26b21c54b161fe84ab08d94b0e2eb9222a583151432c52bf895e195295ec43701a94aee34392aca573014c0bf52b78d2a31aa95ac05d25693e4e2bd8f92a55f088495752b5814a01fa959c1830349462e19c8377068d1ece03180a701ae044c3d9918aa5630e1c02c52af89e206aa956c05f00fd4aae0f28058a5530fe423952a7816605fa952c39107cd4a8e09f80d4a54302cc0a090d2812301740528090a53f04440bf529d87224a6e05b83e6a5330a3c14a85d2a52f0e1c1b5529582ba0352143c28704fa174a7d6c1df1f594a4e1fc846ea39f101420691b28d1f00bc8e7415582aa49ca007c00f000e0ee4347807ea5230ee403f528f87224a3605f83e0a5170e44214836aa51300bc19c90ee80db01ac0368560a50f088404741d383a6061a942c1270436023a04cc15701314a0e1fb8444a503030412e527f87220fa293ed1ab01d200fc356868b00fd49ee1bb833906c20d1c380870ca4f30b5c178878ca4ef175c312527585ea07ac31f4229845208c42b042138832032a105c20b0a6a084a272c4e51f8149ce21680d4a4e31b040d4526f8046036c015838122dd10ce21980d4a4db44ac229526b83ca077427450dd870643727d1c0c11f4549a6012837d0cfd31ae031808e98a3314462a832d18d53146194832b18a1499e0379010a4cb029c8c5526382ee22ba930c0a717cd497e7a98640989b17142e7814d028e0a8a58ac507162930a66148c4d187d497602f807c9853072c0e28c28a4b702ac5e15243870e490a92cc7750dd60afa92bc0530561495602b82b0a4a729e42848a80a4a3029433f4d6789aa136c6b3524f9ee61b62926c4dd1831492e06b80ca8e0b1c143504bfd805e00ac5fe4c739822130c63952498b8a173426b84d906da1102923c64f0cc132ce65a84c31965491624183ed08bd490e26b84d908520dba920c4b1247f0e44229434f80961bc41a7523d81c63e0c8b451b9871646e291dc7b71f060aea294c4d509ae01440278528a473051c14e5237984231cc1968c5ea36302ec1f046b98d7219ba6b3c1dd03392fc60af823e80d301a48084bef8bc6334243dc0f3003d21a684283329017160c2f58ff689f712345594435805610d468944398a8a153411d443597de2fc40168d37005e355421a84fb10d213e440584391abe0a440d891bb030e13aa21cc02d1a6e0a246a18435052635341d88438901700b469b82891a862fbc5f8802f1aaa10d427d886909f23f0443d8d5f1016101c8d8487b805a34dc5f78bf1005e355421a84fb10d20a4420285d290d300bc6aa802d1a6e10d427c8d670bce0a247e08d43247234c221ac02d1a6e00bc6aa803317e22fbc14b82910512350c91b842f086a357c2f38fc110f634c44348d66a46f350c0168d37005e355491b85e71f8234c443d8d67247321a42068d5e90f7076443d5237805e35547be8d43005a34dc5f8834100ae0e1c1c48d5f030e202e6b38d511a6213ac405487b871214aa434c5e71016103c6a8480b8c0613744344439805a34dc0178d5509f206e46b3860310f60be44054435886a10e42e952359f7a46c20c3c1870331)) (q (ReplayFast.packedGroup 6 0x3fbc0e984fea1d743ac84d46e786021b9a9f2c57127c94fde26a93f6a76f184c9db434986fe0d229b1c57b26c5467e054919ea80717cca0153b18bf24ec2392c5710e491e5e17580f505a2170ca1c8796a88b014c2975443873611dc1df50938ae21c940ca9092a3c715c4284872523c6439aa20c2d5262141962a2906489fb17dc27e453f8e761d043c58f690a7e0afaa1fc50b0a1229e2a1ed01d0efd1086017802b084140ee249903aa8771b9415c471b8aee0e6438d54398a963342a1bc76b26c150d62b294338a2248549019360a86316042ce5077873241daa17c59509fe13f40d1835b044e0f6c369c7150da55076031941ca85b0d1428290d6a8571984866542983de0ae2a13c56926a94d7e2c2935ea1fb0b6c87e8626a84b419ca11c54b1e19508616b8274a83f0cec1ac541d824e46aaa0dc5b5218d50662d590c6a82f15a42d054158ad225e2a09c47908fa25ba885c5e71fb20d5c282910b0821504630a81eb0ad61dd28f2d1e5242a503e1a28447082148562ec9214a81b1d5c9dc540ba03a1182a04c44909891b9e85b8f890dcd501e24390c6a80b124426250d18b1e127432245c188de11c42e090d0a807163c2518644a803160c2c788eea7ff0d6c1eb435387fe405c1a9801ea7af4f5c9d65107a602441a8ffc59723fd4d7615c90870c551556288935c89374d0c28142cf859e155424d4e338a8a38ca9fec5670c4538ce71983d107160f9a9fdd1710f554fce284857127e544361cc859d221a0f5a0dac1f503694836288920d23c918ce17586328e530bac39453f981de4f2284bc5eb20d50f961f29096a7ef135c2928cd2a123424485253f584c209e29f9c1950e4a4fc63ac8278a7df15f4668519d85fe16440f7919ca7db022c11f47539ee61d4a9f5c1f9047d4fa62c9839920494dfe1cf937ea7cf06cc14d4353a6860d4c1a15321a63e4c8423652079ea63dcc9035365899e4d929f2c5090e494f8e1d292c4a7c317ec32a44e983324ccc27453df8c020ff406984ad087d4f762558d7ca7b709b400f53cf81de4f3a7c0c2f51f014f66962855327594f5e2a993c8a7ab03dc9e753d38bf2174a9e8d2750d894f3e2568fbe8f530aa42f587a8a34315dc8d053cd9bf23aca9e5cf830d1a3d9232ac6630ca94f261fe84ab08e946862c7839923414f1e1369328a78b12bc6be53c38b32486a9e0cf7323e1486e2fc921aa77f0be49dd515d84864572898c57322614ef617590429feb15ac7fa525fa4be1e4a9ddc5911fed100681c840108e51ea617187a8a7731ba43dc92068a6f14fc29b416d82da05a4037809c84a7075412953b7899e0e7c9b253b58c32166482c53b3895e4e9a8e4c05523914afe2fd8315257d4ec62588654a75f03b425a4f4181ea3d029d6c4ab20c94eae18a85fb0ca54d36257830f01ee4d329d4c2f30571126e2fc84b109354db625780ef26051006200936d0ac14e9e18a8f3aa74b0c542588f3aa74705943278166a68b4d1419a53a1934614244d5539f84864b9a3aec32f0eba1be29cac2eb258d4b5e1549394a1c70c3487144fd8b2a13f238dc71b25ad4e7617882d7055238ac93c538f8bf216649c7539b8ed61d32997c5810a1617b499753998af213b29cbc249272d4c36154930ca71f12c49c753978b0e16829cac2e323d14e4e2fc843aa72316649c7c3170cb14e3617982f111594e2e1d283cea713133c2c5839f0ee94e1e7b9868d8a7e16dc15c42af855e1a3403f53858cca1a128f7c0c703460a8a0dac1b523dd3ffe9b48e62869313741a446e381ee3ffa346c6e30d194e0e18582cea7031af40d4537f8b261dd29bec18f04194dee28291c28d7f00d401b8502834b069435f86a0a6a316049a853798d52039a9bbc8930486229a9bac9c90486253a9b9c9990486282a89ec2f722794da69b48e78a6e30c841968e10a6df142c2f68606a6b7133c9ad466d8d8219b29b6c1f903ea007a9b5c31122c54da61918deaa6cf0bc40f782bca6cb162c8125363803a0d4c994509583d60b5c106909921294cbe9979014a6c316142ce5323a3864c8c79e51e98ad6065428891e909c216cc849535f8aca14442ce535da3ca1d463a8859ca3e70b648f991f0a27f075c11a475d8b0e1b443b5875d227e40529adc5f50f1544fe0d1913e84471bac7b986d10de6088c19781a3054a0a6a9acc5950bee13fa9abc24b066546a632b85249afb16641898f3a875b46a433c40b98172022219ec33d075934a66948d7d026a38b29aac5850b414d4e3bd839f1ec94d46285859ea69f0c340fb82ce974314445d0534d85a615542af86590b8e11d29a5c76b0b4147a62b291e8a693159428891e50ea2167a9a3c5450aa60f2a9a2c6fb0f3d4b1e18292c6a67f249c15488c2a66f4cfc99b89b6a68700dc1b4801ea683154c23a520f8aca141c90787510e49338e0dc8ce2a67f092c1218a24a2c717fc8b14df99bf20c841918de8a67b142c5c7533b80aa3fa26fcce61064a37e299cc033006205b2830d0610abe11c299bc24912814cd611b8f4b047d13a629684e8a663074c99844e7a46214b42735333a652015c1c7819909d11ca607682ce89eb17b42c0850b09ea1ca4303420f8ad6083a3afd017079d13de2c5835f0ebe13da998c4e91ee213b2997d2030c094cb691585552025406679f901905a54cae0c784eaa653) (ReplayFast.packedGroup 6 0x159c31254678e7e1ef43a08f6923dd0cfe28184ff067e4c223adc5790cc509be2f384d50bf618642a681f91f92174c3ad932883f709bc0fd82d2a3c31534786508b8b22422c82286f30b4e4782725c58b1c9544ce31791330b3d519616c82b8a8c71d841ee54618b7216c42d582db260b0bd49809107260a1892440c24b110146fe8df8332a86b12c43318650a68317b4a1a445f81ca117a905d3410cb11e061708781210e426a83bc2fd092605dc09e46af899a15bc83b909e858316e4232413d81ca0e7c09e86af203a3e0c23285b9058144462f7835f0b16482a822d111208a422aa2fce111c5e193c716545d8f4a426a7e5c5ef1f95516e16a92c6a8b3157c1e54253816a08b4129543185b60af27eac50506b613f23ccd3df1faa0e1c3cc520b8a12482a552c4911549508e2c185eb0f5a1eac3d2876b0eae3d4c2cf86070642202a566c76b1599503e2f5909722fe4852887c5eb221d47be17a9184a3d3164417c863886071254181518f9fd618e28c2c6390c8214ec8c74423a3de108a89ac4af272141d60f7937e88bf117c2dc9134a08f1eec18142af815605e4157500f893a413a7c3c50712313dde2c186389c0f4de48614da58a0e50c256bcad70cb12e5e0bb904695b74ecc257934095af03bc9a04acd864e167a561c495120521a688f82d9048621a2554c5eb230a425a54cc5850b0e27f251ac50b0a0e2e5a4b0c1211ac5233e0bb849309910fae1f588cf1f0e2b6a467c3eb201e2b0c1fc88cf08e628d408185e117de2b32467d00f1586152c1d289611e191d6e1aa93da87d70fac46781771b4a2a643ad85e70bca2b3456d856f08fa2aa424991e88eb7369454c83eb119e05dc3ad8adb0ae611f48628ad701f6040c7bb8e0695af403ca078ac28eb736943ad8acd17de258616a896115320fac4678177201e2b0c1fc8103021211cc1d58aa915ae0f7c1258f491b5e379c3c28f4b0df6349409683328eb728d46d28a9912c20fac4678177201e2b0c1fc875b0822111c56c84811552132c3a6876b20e92b6694990670206508a3adcda512c20b8c0ca8a990aee0d14271875b0dc209ec1548ad8a3cb05dc2654da5a3ca0d5c566900f15863e8451a810326222b6c2b682e521361eb48398da4a3cb403c561911309020e941f588cf02ee0fe44b0945715b60b9c88887ab0f5e1b7433991e50bce2b3451a8ad9032a0aa413d51e5a3ca1042a2bc57d262204341e8540f8f5e19cc3d6871907f24a4c2398481072e1314a0783bca6fb0d14208500f95ae403c54c896108ee0fac467848902ee092c264874d0ed6509c55451e98bba515431151c1a5c203e2807d00f08f22b6c51a896115b24c4416a8ad70ad647027e2c2fb1f8a45928e0c5db05520fac46781770496515c8f4833523822b3437c853b1f261b2c9be500f87d6233c0bb900f26220b5451a896115ae2b64125856b28ae0aa48e085851551403e1f588cf02ee122456d900f28ab1ebc33984c89b4b36944b05451817a097288ac06f01f1403e8078f878bae2b626d2c34506ae3e1c5664add87264aaa55bcd6502363692410c2a90bb6181a1f5caa910420fac55b848b15ba2b0c86584771ebe1d1ca2884c495bb20841f58ab7239612bc56e900d0f761dac4b090759e922b5a811c4491eb53d261259426904712342f9906a90433d2454c90c115ae445456c86611552161481183eb156e122c2f784490e1e3f847af81111046208430983ed232a0e7c83a835d08ca0f640618063289a28d426982630bb61a0a88ac3eb156e4454a28c44915b144563c983eb156e2b642f78f5b14693d2656d9451222a2b741f58ab70be6123456b89610b060b9c7a4545188fa11e454c8ac327f303bc7d0511595b644549f0c31527c1445656c85d707d62adc2f78449222a12042578aa91586512c39d873f1ebe1d5c3d787470c12189c19484c6a6f31eb49b6c76b272d445623e84791532408e9b68ac29eef25841748a348c7b17ac31e43eb87d62b7456c8f7715b62aa4a288413022212442f5863d0f721b743ab93cf15860fdc8118a9926220b544b08a350bb60aa48858acd032a09ea811c4910bd618f43db901d073e1ef433987bb0e4611dc84f9407280a11841eb83f307ea112c031836526f21c327bbcf7715b1403e311856715ad3dde1f58add28a22aa424885eb0c7a1edc82f87b90eae175c7bb8a9907ee403c2568ac308f24454a2d500f8bae51542b6945a9eef3ddc1f58adc9eef2aa481193cf15852766124833287d70c545548ad707d62a641ef8569073212c42fc8aa90cb2154c9c789d928a24e5c3bc8f7727f22b0a7bbcfe10c26121477b8cb707b2087c81243eb87d615ac4b043eb896217e455486590aa64e3c4ec945107d6403c561839f090a4e5c3bc87831fc219cc1ec83d701160d6c1fb816b1eee4e4a8f2c44709950fae9c789d915522b6407183eb28b22b6a1f5d3e315860e7c24293970efa1dec3848757203a11941f585ab0b6217948f2945ba2162b32a2cc4b115b251442eb94550f5a1dac2ce94578a0a14447ec8acca8ab188c23c91131585514e2d58622a8a32b5c2c1858715ba4e3c4ec400d8d3e1af4006544f80ba023a7a0c3251d7116ee30990cb07da16ea3cbcf410f2d513633586ad01cd4e0e0fb80ed2705512e1f684971fc551260c785051fdd511e1cd8774a873)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc2f3917496c70e447e74b438aea49da58cc4911f192b7e1248e7e860f0fdc2f2917483fb428c1838fed03ae1804135904901a603b492a9257264e0b4c98381fd013a059256bd3fb0c552b3616d8628950f4f6c7cc4a218ae6175c2859217218526ce6ae83d51e29247e7888e5b09e214b4795487380a2114c393803700660fdc3008444905b122c1af8f10904b17e41fe86ae901f17e41fb86ae8e4f206c41387270bb6203a393c05108a6209c3938481088e2094416910110323f642828873105e17ac908863c90e7141441386bf095612c41f5881d0fa217b423c86050f3a4822412c05108a6209c026804f10e620bc35f84b107d614b441283e70fa205fc28581771c4d21ce39388270902005402784470bd618f43dc87570c0a14140cc8fee8c7b163c31e481f8ada3e3428394370f751c9e40f84470e4e20bc35f83eb104a4d04413480b80a2114a393c81f104e1204223940f10491afe2ca85f70d7d1b4608d8e228d63175c2b385830bd61ac4368831b063a4812368c6b10bae159c2c185eb10164c7456687ba8d63159c2eb942324ed190e12491bf272d16362468487169d0f6e1ed858d0c851abe0198037088919d6425801e8c8719d4321849111dd19d624a86439246124c5a3458d8b1a03dc240864302de48ba321c3070b1b0f6c5718491155511c6300826d0ba50f6e1ed83150b1a0c241edc4710c8619d407a83da8ceb19d4249848b11f519d6477848f164d190e238858d91a2124c555447189020fe456b8481077617e455c848b15550eee07b934d0b92174490543b587760ed43ba422786560c947694223806e4ac209dc22316fa04ec56f822723ae2c62113c13b15be088c5be88730f2e0ebc5d286630b1904ee113813b174e088c5be93cf123e1254180847128ed163658c83df21fd089e113847182762e9c54389b2844f04ec5d38b63201a2d0a09dc471044e198c09d80e304462df4439858d095e0fe42f2946e8b1b04ec071822325262df2238c13b01c6088c5be84ab1f7d0f6e9e48553243504ee09d8a2104462df41ed8481095e247c2388b4287b7088c5be83db0276089c2c6864d01de2d0c510891f21c20bf481d458d84462df45a1813b14424ecc48f849308e305dc8a28fa887b70f6c2c6822316fa11c41ef458d84462df46e78b430926122c48f8b6307fa2b6a238c3a508e10f6e09d8a21044e088c5be84af0c9e247c5a182fd011a345c85e8dc68277089c1118b7d02760f6c257864f123e16347d083de8b1b0bcc6e343db84462df45a183db08e20e942c64471844611c45be458d87be373a1edc48b09262d8c9c7891e8277088c5be858d09562d8c113864f16860f6c48f849313660bcc0bb911f05b21bac3768f730ec61ac4379813b0662031c1528299034606e47258b9a8b1b2d0c1ed891f0926089c1118b7d22260f7c331817720ce1794712854b22350f6e11180ef16f9089ea4182270dd61b445cb891f05fa07bc5a186431365089e5cb891f05fa07bc10a861504462df41ed8b9b0bee165432893ad09022d0c2c9808d257e2c641ef83990d5e427ca178b910e3e1c9c2908675044e068c281836b003602845f28f650aee26ca1edcf67172e247c1118b7d168607bc046858d099e18545b1835f07b61c7c95f8b1907323d942b1857306ce2e9295fcb97123e0bf40f7822316fa3e8486080e328622e921edc49307b53d9e11193d916f92e5e11192bf16f9117e0d193ec844726cc22f8adf04462e9c2438b9705ea51da5cbc45f15be088c5d38a87950e1edc7c184e785ea47c222fc223174e117ca3c82eb17de2e442b884e7144216440f485e508be2fbc5c884cd04462e9c243861327de2c641cd8f6728ed139e9ca845e8447117c1118adf04f30bac786854d2615088e22f85e5136607ac16c8279144209541788243150e49e4372939f1ee62e4415286f30af20ccc2fd817102ee247c18a8fff168611dc2c98b1904460d5c9e3427988be09e45c8857917de13542cc85e505662e5c30b84550626139c48f91c101ca05dc17981091b59139e6be85fb0962521423b8b1926c63e4c1ab931503a64ca4273826d24aa40b2a42cd7d168612c45b194850e7a3d7c39187630e8e521c58c93631fb24c5428287a31735521e5a18b630a4e13145cd844728f73cf4340c773262909e64d98a870ae2133416c81eb0c2609842f082790ede47c448f8d7d09622d8c5a183ed073e51ec3648681214a162c1908b9b26f6424aa3dc5e10e124d6c392937b173509e60ca85e104c20b6437486dd04f11b9693c86e52631451616b8a8688bf117c5cbc4851685117e4d98a87174a11e417491450f4a3d7c331947b08be521c48f8b972905521ea42830f13e5117e5d2866308f22b7c176845f1dd6521448f547b974e51eca3c82f515bd51ee5d394771fd651eaa42c4b116c6512c5a154838f1e2882a40c2e103d60bfc2c88f60a8ff16d47f1547ba8f618a2a3ecd7f0c9e360a6a5c1151a9551ee2ba89b2a8f351e417c8a20a8f30bec7f8891ea8ef413c5a154758922125447854738dba4ee2a38c5ad0c49392e2fa8e4aa8df40e430d846f08e60ea41d584bb27b617ec2e95403a3e23e24a01546d810a0f429c3c6150c4a1eb43d2938720e91e9e3d382bea337135c26a852a9ec33d84a3685ad233551b67fb85a71ec151ae1d881baa8d3) (ReplayFast.packedGroup 6 0x6f4614837900b20a4c060809497eb2a1426a84db181a067c0ce84d705a20e2c9248f7d17fe2fec5fe83c7178e0b441e38871033a029c26a84d907160d641d7854f09b6017495a86890d0a19f434881bd18520de401a8215003e016404780c1012a046c615828317e930366068a8497e74fec5f94c0d833a0b441e3838b09ae49247be8bff178e2fcc0ce80ab0042135c168838b24923df45fe84d509b20d641d783c709b600c405b801f00b2016c0de8c0c982f02bc0558bb8981b2fec33c868700fe2f1e5e284c3178d2ffe6618ca9070232b25fdc0df01ae2ffa5f9cbe909862faa5f0c02f005a31125c9cbe119552a16659819c94fb037c06e8c7090e3008c0108bb486f306f48148c28833b0b445f98bfb033a21c401881090b8a173c6b38a8506f229f402b93ed22fa4df41514a8581660e2c7d98c4d02fd29f68df8a7d22f6320a53ec5470b7e334426a84d719762e4c5448a850a0e29f25c9cb93181a26d457082d72119303626b850707d630344d74b9389aa2b4c4d38b93181b0b7462a487181663efa0cecbfb17e606742a385bf021203ec81c810719a2446c60b887097f72fcc5fd852922352fee1688bf317f60e3c1bc4bfb97e602cc168838f07cd2fce168819d17a230745dfc38b25352e967e1844486f3155c26a854709b20de41ac487189ae00c401a8be317da2fac5ea84f110e10de608383ce833b0b441bc819c8aab15942aa437985a2022c5df82d1071602fc1f3419d89ae3f0c60d8c1d09aa13641c58359075e0f1c5d992b50d120f1c5d980a500420e2c26a84db0816307c1bc8ba517e64bb40de819d1816466c0e58c22974b1af45d980a50042022c26a84db033e2fec6058c23257e2e946078c0d038e086c9594c17806e42c25dfc107177d1a663608698982305443b64c0788ae106c8d54bfb86f61af401492d51822359c60581cb25da2fcc1428289182e4abc6064be199821064600462b85c218aa5dfc55709aa151c26c83cf06b2014488d4ba78c9e12e21e3c4d509b20e2c1e34b9985fe2e623e0c03300d101f68d7807c8e4f0e1c5d342d185a2324a1f1c5c50b9a00cc01b844085a30b442098c3309ae490c2168c9917fa2fec1f18031006a2f846218bbf1832035ca1180a718fa328c1bd84f1038a1f043ee866f0e4e1a6c6038c9b8186032a63ec52907c52efe1f180351886013c0288c33193e490c64c85570b9a151c26b85bf01f604242398cd110e213c48cd8ca287c70b44228901121462efc60c911b07c6326a62bd41312f12efe808805b05a230cc2168bfb1f9e327c20980d72846315c60380c32356032c34e868718fa2efc055847700fd31f61689011214611448d88c9a98af327c2a385bf020604040758c7d19a22efc62b889708f22232168cc330b8a173c16880d5193a0a8c8d18fcf194a12da8d1cc331926490c64c8c9d18860b4406a91a309ae1b5c65184f117f600c402687dd17c2046c0bf8c1890e3217423c8870993b0b4461980351f9e12d2649c5cd0b7e1042168c72705a2301a393cc330b8a173c075815b20924042168cc330b9a15642e785bf01c632740838109029e054463e82d119260ad420887272161327660c8c9f0986326c91f8c9ca847044c08d8c0727f62f82650c5c50b9a12e4259815f088130ce6508c9f0a8e16fc6198cd10212508a619c5570a8e50c41e88bbf1942327ca178c0708ae173423684d509b6067c61984bf1832042463e820928262672a18cca1193e041ca11542f993e328407d9423897e30629fdc03124cd315e104820718ad4fb60ea822d20514f2610293c780be02b403e468f839e1a3a04cc22f01312e460f28b90994b193c6524c57986630b462b537d8066446c0a3876ca6bb155c2a383cb232d3fb60759010974b153c2ac8ba51fd92f5e05380af17ad4d3628485070275207e248881e8b3f167c8049468a68307ac9ae4c558496315299ed33d1835330e1bd837919854cf660684f11845309e1dc8c26a64f078494051bf8ab2173c8df52db829a05fa3a9c7250ea647c296cc395257f078c8cd52b185524b9a926c4d509ae07941c7852aa47317b496d522f83b206ea90dc3952335485e11c8318a423317c61d8205178d30ae0e481cd1855482e5e88bd906522f721e3c3c706b12e9e26b84d9085e0dba05ec0bd174d48262b9847d0c5146fe96c82d0a36b17142e784d709b60a7411591a2a28b4934605511b820e03ec85850c388ee2e1a85ec47908fa2c22851c5570a8e51b27e7c4db09b23f3a833c15f24e540ee2618c5e9fdb07648144b9b89aa135c02a91b489bf4df426f4b99973619849fb84d717313f3e43d90389f7f17142e7817f029a48e25d1c103021a42c25cccb990a22141c5d14b9989aa135c99e8b989f3317142e7822f045a0a6a618cc51182a30441938c0e985b135426d9312974b0a4c11d4b9b95162e945718b9b0cbe13545ca84db136e067c171819505d630c25cdcb9717352e9e0a4817e974b2a2c5d38ba509aa2e5426d89b7033e06546168c311ece04246054f6783d609841968323287642925cdc4d5172a135c5cd8b9e9cb709842f081eb032a429484c827499a730ec26e8c9e974f13545ca84d7173e149409d850909aa2e546b38a8b187e06544db4ba585b226da5cdc13b0a12334a5cbc4d509ae14925bec4d516f92e461c9919a96fb)) (q (ReplayFast.packedGroup 6 0x19cc2488037196700cc8f2844710c932a61d2904a994b037c06e860899470ff401b8033221216f422048658c0211023e8c4191e3d0d2625c834910c914de026817e86930d24026853702fe3c9471287d1194300c40198d59023636723e8c7d908f21f9a29bc349009a05fc29b8c9f0fb114de1a48013006200cc29b87d502ee34ac7168bad08ee36d44188f9d01f119c61758f0c8a6f00c40198f2508ee38946ac8d9d02361f4c2be839f0b1e184400a804f1e1a0b5417581991f26327c3e787c70fa21f6c17a84e703d614dc2b88670993f05dc71248658972013400987e910ca21442428f2508ee11e4420887f26220bac0bf80f9105e05dc7ef452b871e0d5c2954c9da19642ec2934c99851e174a64bd25702fd10ce21991b2992735f42fd815f054531f61e88bbf079d31d62c78491073e0f5a639c207278d31c6248848512150a8601082a098bb044c0654c55838e08649594c4d86720ddc1a5443b8c0210ec22080d3097131261af9194988b0154029852c8ec317bc2c2835f0a1613ce279876107ad310e14c9151053930fe24a817722f23dda61cc39123a130ce05592ac985b15942f78449286530ae2f78449242930a62c2876b0e4644323a9c3990b0a0f5a395d0cb09063d7c3a394088d63178416e81eb0d62424c19087528b97172c3959058983f07ac16c93a898370b648f882a91c55306660c8e170642380260cc32d1e81305e1be8346981f008c8b74c0d81b6032a5ffc109020605925fdc5852585087e2b4821d043e509c9f4877897eb39cc67882091c712fce13582a297db194c2a2863097d317848a745bb8bde16ea35bc5710d6d2f9e93c936d0dd52f8e130919c97c3111c7ad4bdf8be612349114bd985c23d825ebd06b17ab3fac9fe4bd39ee63d4c24a830123092f462c19014979f177486240cd805603325e6cbbd1fd644e25e3d4051f2e18f25e2c5b120d52f062439096977b124431e4bb98922163c9114bb7877233f25dac4cd20652ec67a690ca975f159c3144bad825e049c6bf4b999a5604ac6834b91896a35f2542cdad22e635e253ecdd51c4e137470c48f98bae487a438c57526811f0602e80a500fa513a35bc4cd204a1b1485246b18e4a0b7484845cd8602098416f910686930d2425084a910890d263ea849d0fb10206056820525d61adc35a86f10d120d2400580808b8b0e0ca0f4559804200a492842d385f60bcc4f042d1880a10342e9422b8a221ac20aec15d0086041c60e822b264e46d2115c15d0086041c60780a905a22f420aec0c1068a17342df8411045605740568c5b014a2f9c9f68043183a028c2e285cf25b60a8a115c0a3254905d60608345192505765e18043176603041a285570b9a151c2df83d1251e1042021c0430146030405580a710e208ac92d8bad14fa4fb45e58bb7150a2f0419c84f102ba2ebc9fd8bb10186044c0ba83650cf6492a0baca85178210649528bc482bb02ac11580a7175a00c4933819d045602ac43880a7175a4fb45db925b14fa2f2c5428bc109e2030426a84d7185a2ed426e82d302ba05d448642d3976217142a785590b9e135426b8bbd05a6045c1f5890d02be025c32c8b99142108ae115926101820d149ae422b89b621c426a9313014e030426b8a7d05a22fb45e984dd150a2f8c5c88be9178e00d41158bdf11f21f041448bcf17b22ee408b8603166e24441af80d316b123e65ef8be917c605c42e285cd09aa2f342208419023a23e40348164978f029c1688b91150a2f8c060887114fa2fb426d84d526262f4c26e8bd509e24c9c5dccbe917da135426b8bd90c062e2a5c8c0a705a22a145f180c110e229f45f684db09aa4c4c5e984dd0146135c1c88bc717722f54278886717212f1e1c880c1014e0b445428be3067221c453e8bed09b613549898bd309ba010c051803300b207545ea84f1178e1c1c1a54bc7830601049384bb9806a2e4697d91b4950b135c26c92d094fb0e4c95f436186720d820d2c1a5019121c660b8bd705a300c4033901081830b4420580c0878f0dec33f4379837a135426d819b1851026605a809885434aec33c41e1839e071c0e68c3f1ace31d20cec033202103060ce82d101820f1c65940c181820b441c7819d257e078481d8c5c83c3067406082d1071e151c26a84d906b2155c1e7924d03c205c41968c7283c32e441968c708183067416885c50b9a173c26b8a8507160f1c5fa803301820a8405180af015601645d68bb91f864fb40f0829b1f324a54977843a85430b4454283c707162fd426c84db0066007c02d84d506b20ebc0ce84d70542011406f8a7d178a359c1448fc300fe30e462491870d12060c9c042a1950a2fd406080331f9e06741bc8bf309b2136c1688033003e016c26a838b06b20ebc2e683c7033a17142a785590b9e135c85880b71f8601645ff81bd10e2035421d92ef05420a6c0f0823690e313540af8be11f8221c45e3802f1952130c6554be18b8a173c14d8d6710e22f845e3c6790d0e01fc5e284c117910de601982d1078e06740b885c50b9a135c142837921623f0c94a843b25de0c4c6504379a7f6040c90540c185a22a141c584d909b62fd4019801f00b613541ac83af078e067426b819f01820de47e18bfe86f321c40538029178e4ad434486850cfa1a4406f8a7d050a0a2464b8c4902424a1a060c0330a9e) (ReplayFast.packedGroup 6 0x2f561be834a96bf2f544114b4780be039a5a0c0a524b923b609687c0876b0b7c1da41a58186049c074408f8496090c4f4400d8bd617cc2f888ec8013121c3de86410c721cfc8af40078382003434a808f000e00240d24b3da5f644fa59dc14b01a92c963de871506be31d23dec4870f7a45947bb813a956328dc4b18725159d297e2dc82ba93fb07ac2c1824b27a2083a476c91903fa2d7a3c6c2f10f19207e2d694688f1b0b6c9c342258902122424282250f1a16549d3922b118e35f445088ef11e24c34459478d890208942428489090635f459289f511da07f41f58b3b167a4c3452b435385b633ea112c225090e12145a0422593fa121c2428481165a122447a8225168e092410a881f03fa2ac417880d310a217fc52f878d0d9e1bd43bd8fe506660cbc0d18171054a059c2d0829f01d615942b4826d16720d4c57a4a5f83fa2ac416c8984844b022c2438485165a122447a81fd15620bc40f78b47049208943678f8324f2297a3c6cf8305e21214243878d14bd01f6048805d00f933f619990850f1927f62428487168212142448487165a23d442889fd0622034c79e81b90b2e458c1b493db012e4faa336c02d0cda209a43cc5e1032a21e442087e7064a4f0436c4cfb8ace4de43144ce78c26511a3f7c5df0fdd315616d82f51fee1edc7c1905f0c4e1fee2d68f428fdf008c16f93f489c7008c3f687fb0fde178413093f1004600942f084e28d73008c01686b918a9330e17282db145532ce061812901cd32a66778e8b07723a02651c9e5048625b2650ccf7040a3912649c61927a50b3e076830f059d2f9611e927e979f463ca344bc78f1e51aa5dbc3911fb92d0e81381330242360a54cc0d9019121fe241922090fb15cc703487985b23d9a09ec2fd027921ae2ec911090d30bc443448478c2641d2395c4770e55210616e8e5a8c5715d4315483180662e8a19fc553067d11c626d84708f3312b43cc43038b320c0a1b0c37706c120be1738b42904f06fc9594825814e4b8a1ddc30f0775207e2c18a9890330294a27481389562092408c5db27e51fa62a98e328fcf0984a1047e18bb248323edc61326fd1f4e2ed92d68f9f15ac90047c7a6e24da23a1c5eb26391c7e1c983e68e27009494446d1890e3dba1a0c4e509f20d022e6c5cd1c2e38c409c8d2e8b9b173478281211ac9173609281231a9911fe70483231d5d0ed682f8f8304c2476c29a82b8869317cc982430384da0c540fa81b3192608fa180c0f508d24062100c177183506161758bee820b06143f48349020a21fc7a08841074a0804825886a840306143f4810510fe3d044208185020a21fc3f48349074a4b2440180e301ea20bc1798780820b061443e88510fd20134009804f00a221dc2c28ca1020a2104044942b10d614bc2888bb70aa906162e68349002e01441808491030a0c0c1ac8201076a3c9425d8ca3088e2f1c3f043b58fb61f4c0268013002a013c1dc819b01121f1c67381950f9d08060c285cd0fb60c0c3e98051002e0d6418084cd0922163c308804d002600540278f070fc2066c04487c70c7a392467d8201076a1eea181c5cd030a1f6c1808349020a1f9c3ef881f0fba0c0c25d9112860700dc01a804f00a214bc280418580a2173400b86d106b232840c2834900660c0c23f8d96860701442e680170da20d641818185060212441a48037023604cc82787bd0ce6132c2238ca3097633f4419447f88aa00dc0198d9f1b320ce41bb865d068e187c37e874308fd1b461818349074a4b2408280330cb6367c08d80fb1c510c0e01883010922356425d8349224e1ef4339803707fa32ca0c2c3010922163c2e68611006e00d400b803100a20ebc1cc835919421b4484f8d591aa634d45f28d4f0e3e1c8c25d83b706720ddc7b287bb082606141818f8d06ca1c4c0d646d180661b4429b81771af51b4665083af009a046c40386d1077205fc70c4807809a004c04446d1809a05fc66f43018b9a0d2402680130faa211c24a86d10f761ef483986730602213c08288310112211c00a804f100e066c3f98813032a3d1c1dc8ce6900f1f5401880331b36355c08d84c8820b0d241d2857d25924e2c082931086031b443db905f179e20c41fc8fa101c6448440d87f306021e022e6c8270b9a1f5440986d10f6e417c7c887f28da3125401b83031f1a212479e88068b9b21e4248804d1986209c1a486d11022177c43c858f195220f42f585cd16fa2062408cca9102121e6368887906911b464138031006611f46cd8d570da21f3c2ef90c50f4a3d4c5de87e08da301343684f4188fa328602680310066366c6ab86d182fe1b4243ccca90fa521960268ca0904f21943f08865104e2fbc43c4cfd88323c42413c86519fa21e416a834905d6209c40b8491009a013c1808261209e1edc7c1878d23e20aec15c80e303ce4b242a987eb04ba429a67ec7d5109e12545f782d510960bec0bb8f770f7e1bec1998cc184961fca432c349006e00cc66087d5109e204c5f782d51e8233f42248865108533f62f58cfd092a004c00a80171ea6425c33a4f4180a2111c22985eb16fa206c5e98cfd8f263d6a660c5eb177a1ee43ab8cc10f9e2f842488349006e00cc67e8f1f10ca12ea67ec037006611243eb886587fa2192660c491069201346608cc389763286650817f1c4933061fe8bbd0f7a))) (q (q (ReplayFast.packedGroup 6 0x45c0948d069a172a1408a81131a15001e10d80069933109c64c4b2397322c8c08981191a212e667858b2317313c2e68a8d69026a36d2674cf0b19fe0ee47944ca18392073471c4bf597ea33a46504f598962474a7a6c485098a1d2c3a48757203a50643044f4188ee4522783c50509f93bbe195832d1d4d396e30a81ef0b0e4c949cb4e478aea07a4307839f0b26391c3ba873d0f5a3f8c2d591469c8f16d42d48fc69c2b16141cf847907ae41049fe4e118efa4d82705c3ed21ca512a703c2e103d615d4a3882b89b3703947af8f7322523d626cbc5690ed61c641de942d0b39172e2e785ca97b307ac5ec4cfd88ee4ad2672c575290131f6309839b0b421dec80e941b1ec92d8e0188b6298ab35f43304c3f871647420c4c18903312eb62e185d108212b7605b803115b92d4e8b3826b03ee0c4c2fd8599054608dc11f80b525e10d2613082d70bbe0d22596c2f105ae33f2592d4051f2e2ef2591c11517592b2e4e284af113527d62a3863093533be472384dd1ddd0d9e1b3854b2551269e55f84831595269605a8058934700cc01a829883b300d40ec8058932b062c0cf497f8b0e16142c089f48eb32fa43ac8f4692e3082426e808492bf257c24a848f09122d4a4afc95f1216120c480495f891a121c47b494d804a008c0108ce4911f1254248848d11cd1ff65968b228ff7385426e8e0a8eff1244243849511d11b466b8811b1a39188629985ab0c421172042c94d0da2269c4478995010a257c3fd82ef0efe26a43fe80f523ae4a4c83e897109020b542b9897f242618a24a6c6d1134e021461f895e8da3223c3688994911f02144af877f111e3de44d3488f929a02144af8e110ff60bbc3bf89a900121edc2ef82e51b351b467b380859346223c3bf89a9010a269c4d1888f0efe26a462a9461132a26942f585d70da1268e3bf89a902ee1fec17789a3126e1efc37d894d05ae365a49bc4951eed1fee4c489a70efe26a449b895f0ff60b6c17a847d08f225c44ca911323d63e8249bc989134e30fc3bf89a9164a0bec17c888f1fe224da61fc47d1e8211e44b8912113292c964c4877f0cba3c0a3fdc77f13520b6c17a8b250f6e3e0c82f87fb1b352c963bf89a918fa12444bf49a1876a1eda4c4cc3f05d6257c3bf89a905aa26244ca86e7134126263bf89a9187e0bac4af82f5129a2c944c482d5279e223c0bb8bd30de6365e19882a9134930fe72d877f13523c342a5854d1f1e268c4af808505ea223c61f849508ee3ddc4ca87b7255248f44a64adf81c6502a4d0c085111d1dfe56f895f1e9a24dc6cb877f134609544d282491ede2654703888f061e3c1c32b89a10a4a142c74e4f6f8efe2b7c7b3c95f0ffa1e5a6cbcadf12be38444ca8f67134e11f46cb4f6795be257c3fe8e110f2e26527a6cadf12be4e543bfc6630efd384623c8477134e3e744b84d998b3248aa56fcadf134a35f449b89a3261a253256fc9a51b323c1c44781770efe193c44782f315be384464b8eb49e0f120425884af131226544bf8449289639267af8747098936664d28d99111e12c42578989132a17bc23c8477134e25c498882d5129a09842ed82a920461b6e3ca86db04ed36664d28d99134e3c1c72489949e0f0bcc0bb847701ca25c498882d5129a0aa4715ce2b22d139260bb8481095626242f7844909961d2c3ab8f069b330bcc0bb89a50bae0b6c6cd86f506622b7e154894c959b5154566477f8f1e24dc4d28adf12be0c241d889a304aa14943bf89a095bf39244d3878f126e0bc456f8315111e26946cc8e07132a12ac4c48f4d1f0649e44a64f4d8bde1e547834e498f1e24dc1788adf062a223c4d282db0bae05dc6cd86f51c913d0623c83f91329366e7c1905f1e9a189a6ccc9a50ca226846be89371346149412a877f8a160924752408598aa26540428c550efe2652042c2f50bca185c4c483f70c02034c238848718fa021416b894c98fb3ddc4d1408587ee0bd42f286170ffa1edc7c1808501c63fb489240858f6e3e0c3dc875705ea1ff40428447134a17ac7ad894c810b0fdc2f286170822366c220825f1f8617149a19017057215f404281e718fa01e262acc551e824f3c4c44c559e8626a44d387fd1ec225fc1d2858f12e211f462a895f01ee4f5483e898905aa366262acc550bd626927a0cf410a963d8607792a89e833d044d48f43895e472a7a0cf0d05d6257c17a8f429b333d044478d990f6e417c31485f30a6214cc2b98c5521e225c44af91d913293d3623e847912e226547d091d701c61ed44af4f43964a25327a0c5f3091a0bec32087b90eae2694783d0231299396e9888970964b17cc24686410f721d5c81189a48eff0bd42f9848d0c821edc7c1901d219625c43bf8479134e4c4416a894d216e49e4130888f126e4c0415c81e70a76268c2f9848d0c821eec3b5831121062684592897e8eff1dfc2a0894d1c67098416b82b88e3b132438e862895bf08544d1825515bd381e2448e331cb625c41cd847720ae40d44af82eb1c0d38ce71989711cb74c44175894d13464c344af4e4993b2268a719c48908ee415c8634e078ffa46fc1f683071311366e2e98411068a03026ccd00d12fd365e8eb89709acb3d6c88e91688d6309843584d538ad216926a7c583049634d693a844299f7165c0fb83050372459c99a806f047d31d62b991f52195) (ReplayFast.packedGroup 6 0x342c793436d84aa166432c85f9059308f47f48452844b34f403586190c92198c16484dd072a14bc292805303c613bc881841307ce0894081836d1dde4162112d2931afa0c5404f822520b20cb43d942259bce40ec1128e24859317941758f0d021e151c20282c90ba5137633185e50c9234f40358619088e10142058d871a0e040c9888f0d0a8e174c6188c3924fe028c05b831501c60bbc6be828d1c9e32e469284dd1a163a8265cc2ef1a4a3372618c649080a198c2f28d0701c6361c20582ef1a7a111c618939104aa32e46929058997309546c44c318c32192420286630bca341c0818d8715b2102c69e80f900de35f412a8c3119723592683c40b1a7a01ac6838d8127464a746c28d899bce29f47cb4d818c92198c2f284050816361c6c0923f25064c3ca2b83de9b0f4d641468faa9b0301ac20583cd1a7a341c6c28ce199c2342c6d78e25025635ea670cfb51bde386c6708d811f3a19f26c2d059065a44726b2cd0b1c4d337666e8dde9a8341fc2764d3d8bce102c3adc75b09d934b681d8249049624bc499872b127934961258249125624e449e892d0bda3592685cd0b1222142c48647fb870e41a2336cdb71bba34b43fd8dd91b02386c70f80c300c608840c18023067219b2688c4d50bce4bd421291028a331b5c88184290a05143628985190a1a2e2a542cd111509342e2888f86997342346924c4388ee11f44844c27996a12fc65c49a98a9a516218ec0d701ba36320eac5fb188501ae08081d50cc6193c205806b0e9e48a415890d703ba4274086831d184e3e5c19289a8984f39b418f8e74863b381418e8de680d7198c6138d0b03aa198c20593a3021a4c4472a86631e1a152c20284730c9e4c440358bef0bca191c30c84b508a210a49728c309a17198c6858c27984e465a685c1d50cc604349888e550cc6193c988806b06d907560ea92551a16198a058c5fb0161342e2fd86190bca114c1fb810d1e1a39442a382869a134c443314d079afa09520eac1d50cc6309e2f2810d27dd07568cb81d4816302c40338f7d234d1d566838113023236720eac1d500ae0e443aa8d09021a309a682c1231a09309e6138ea70656397a440c2491101075608091b103aa114c6858413021a309c3d9cec11a82370c3d98d8c9a4314b429281df273130c66138ebb1862397a685c1d523623426086836d9bce3dbc6fb41d586da01aa05cd111053101ae3aa8255017207542cc806b047d341e6e7811f1add33ce0158d8486db19243aa80b903c6075400d935906da4a0c2294a85950a342c68a81331ad133b6089811d023e372a5d2c5f90cae2e92675c32d064a3ac226ecd091a7a048c6c44083864235e2002c37f09ba43cc0414003800a000c0054187839e071c0e681871c8119f67dd867d01b20f7c6fb467d8056002c1ef8e228017009433e868907724a4400590ee99bb33746f28d751bde37ac6838d21004203641bf8dd2995332a46f380dd21ca361c676810319e6009400290ef0d12002c03f8cea9b0f00ac6c34ced81ba32a46768025000a43bc344800b00fe33ba676cced054236f2001c68900050b0e16182ec9c77061c71b4c319862092c19585d3010a3ab44ca84dd1c7538f64ca819f09b6174a0c3c1bd030e393a71bc1c903a238da679c3291cd5080e1018084984f0ca41968e6c841336347538ec31d7638f46798ebf0056035c104837f039602ac613511d9b1a3b0c75d8e3d19e63afc6e1802b01ae0dfc0e580ab07720a8288ac31305310d3e01184dd06fe0d3a6e9c67d00ba1a249484d85805e00b46c24d078056341a3fdc7fb1ba5444601a81d500b1443612a875505da16640ea81f7061a08fa879d0f30d1134266848d3d023a193c69c4b439686353470b811b1b29341e0148d06a21308843e04ceb865233aa28dce5f1cda0c6c73a450f8a3614542878b8a934b00c44d25107806a0162872ce8f06fe3a02688cd0b1a22048408e8d04a17737c473983291cd1301e0958c06a16f02fc95250b5824e361a857cde7015633ba66bccd71a42029466e4cd999b2337c0528d2499b302ac0538cd8a14f397c1918e749b7336e469781271b05424e74f9091897e3a8a846cd7b026a389269ec11b023e34f2750ce9d097e3a8273ece67064639f283acd5d0236367a82cce8b097e3a32744ce8909863a2a82bc4c31d3d335e05580a719ad169674f84c31d31168e2d285310b45167e2b385d70b3d41067348df1064639fa81dc24b049224d281ac4b5012540ce23c871c879f15242ad83ce888b052422250298496092449e408f811e0924497501984824062813cdd11c52044c6cf5019a15e0cac1938e00a02b3b141968e289fcb2fbc331423983f242d411c4fdf8a5a1afc02c4f279e4e12fc795431d863a38327eece291e46130c7944f219e4e130c7904fbf82b244527cec0af1c4d3e6628885071359020e10280829f2f092c0424cd5815202b466a4f7da72202723f5c24b04921faa1e3c02f078d3dbe1938e049cab0e448d84e518cc619849608f0c8c3b0e1c21784528abb009487745518c9e197205ec14905260a3c7de8107017a00cc0bf80fb016642c4168861d0aa2157430c92169c9f394472781cf03823952727ce511c9e07147334e51838607440e68e509ecf450400f4f0b9e7a4c5486e801d265134466b68dad0236345a685cd0b025a)) (q (ReplayFast.packedGroup 6 0x33fc6748c328fd300143f48367096a1fa42068005135218c20eac78f03a91fa600287e8938f0c541d849a98a8a4eaa4d2c08f1d2126566dc89951a3e046c6b94995822a044c68948e59886239423c88dc811f40ec23b808e91bf405474848318252351a3f4d15505d91b5e23c8c748d5f38346bd81291b5d001e06c80068cfb03d49d74475a15611d2324c1d3067d18762a38557079518362a3855707a1182e1658f668b9f0a4411f4519a34e2a120b6c5990c9a05b2287d31f0f650e367ff87c7064a3ad21a1c05708a50b260f189a48413238c28888de816302c428741918a22142c58540bd8c16169c306408183d64962008c4cd099e2e3a002c011000a495464b84530bf60c54258838c800b1fa42fc845107ee173c16480810022103420581910c9e0824357817f0cc602cc5f7911b060e05fc029852f016602fc3b6810701f6102c206861d0626146400286490dae02f20c8c5cf06863f940c846499d1e19f468543438022020416485cf0fd20d0c0bf876d0cc6014c0598648832306448d44343868613f23f4c011059249b23adca4d08f2290a33ecdbf216a34ea336c24b049224aa1a1c4290cad0b2600883430962440c16490fb0d7e4d640d89306859300441a184b10c9e053c040866308a60b2402b81090c933c3421c81d48c3b10146c343438cc60d0c2e7c1090021153e05e8ee08a33041c00280bd05ae0b8c1f5850b12c902f676183271d1d001667a8ee11c863b5476e8e6d015a0012040c011017a10b4040926c881350fc2888a76817b0044040817f047a10c405e838d821239421b6c24916590d0e8408f0c810300440a5814906da04fc949861d028e05f408885fb1afa3cec0698e5108a648fc085838d0fd234b47408e8b1d0a34ec746834319dd00460088081081210b426ed25508a5102604080110c320a042fd82851e76153c168434387aa46b210bd25501a6114a0c6c01f1f920d0a0c3d39b0b4102c60c38eb1063e3a9a040c081002210b406a84af0c8e193c833864b223200cc30c8453047a198c91f805704ba02c414882d10a8e20c478640b1a05a173c13680b1135215f482840b1846a486469690a6810302040088619016210240c681d326b210342028217238d06361ca81df0a5e179c8e383f7031902c604080110c32195c20684050816085c05880d4842f10c433185191c7902c604086570cda102c0e985fb210202c20ffd21919d6429a058d0d9132a0a6a040c011081602c40408395081a471c217875b25c90206058801108161924040866281d707fc10b87c08103471c2068619052635f464c82550a8e155c0608f0d28ae04341ef8bc3188e32d462d8c3719760ee404040b18816195c05885250bce3502058c40b002202c422884310cb215142a9867d0cb216641ef92f51ca204341b684dd20b2271c79340b180221874202840d081600cc30c845301aa48fc2fd8d7d1e7642042a9854f07960d0c23685d327b603ac0b580b1239232e426e49c79f2e092c1248511127926262b3856b28291d5651a8ba117191b5e36b8245010a14444a846d7938e14444e54409868a030420486190c9232648e3467d87a20f2c04383e68a1b177ca34402f805e00b40148d328023004428681dd05611436008850d03a60a62336c39520f1146686b83951a4114362058011081a1014104c6490c3238f40c6c6490c3213542e9818b0cc601ae2bc9328802300440358391013f495c1f3406b80d6004404f864b0c8e186420582090ff646f427e874f0c9e495422984b11a0e05dc685406b802201ac205818c84134bd4688827f0a3106361e6874f2452137201ecc310ea90046008803d1a120f7a01ec011013e01ac205803d031a064410444ed8a1a3c4c1bb8f088413193c104818786460ca4767403d80d6027c2058011021e00f43fd8fb9030d06360088fe4830f38647118cdf1bee35ec6708df70392375201ec0a3007a3362008c09f0c8e193c03586190cc61794317840b09da00440c8818707220f9c91f84050206013405b84b1085242c454283df09fa174c68583d1202e06343368e7d064a0cb475b466d950a342c6f7866d1f2d06461ca87fb25c9061e0358011013e198c317840b079a19f461885e509da040c3fd84fd030e44741968ca88023027c331862f0bca01ac327840b09da040c164845108064bdc0c8801088074274940419189da44743fd84fd0c9e0a6412993a3150a342c1918ef88023102c3fd85e509da040c1e6894d1c46337c6ea8d7b1c3229f46d78e1d077200ac4c4805f01860ce46268a4503220042112c4b1095603e204fc22508062e9432b86d725ea027c66e4d079df20c9474744dd87be1d546f38e231c4e337c6ea8e19000b0ee4002409f8cae1b5c035840324ae35f479d85450aa605b404f83d124fe040c54284dd1ac92e96112861924ae495433184530bca0fdc14392a5184e3072201c619068a100c1c6840901820a1c5d28452830f14940c3450f9c1a37dc18d8e04830f061c2878e67030e38ea670c0d900070ee40014c31815e42ba3aacc31215d089669e82250eaa040c66ec5fb1ca132e61e68d2d20b119f67da8de71c32337c6bd80ad0cf930c60568cde8f67006c07c47558cae01ac2058755072248fc2fc92830cb242b41ef854507a11d56035840b02d2195c29283cd06da33843aa852509bb) (ReplayFast.packedGroup 6 0xe6c878858317e7163c5554b2396463b725f2c2f511a12e868c8902297330ca418f925f0c11196632c8ee8966b3e0c82f8e0694fb388c79284c11e3928d653e8a34964738142618eda956f0fe425d846e946b28d47124a7d897a12fc7104a3589863c7a39cc39f0e7243423e3c4b31e71196677284c31c11111625884450cb10d3e060834f0e2630d21c6c7c7071a37ea4fac57b2651237e06083b91785080617982008eff17ac17a8261281a3d6a3aad1f11f12459214ec26b053a495c92a8fb317e51d4665c8ba08da303041bf8377195918c60d782988c4f3da4965462182ee38b22adc2fb02ee2f4c7cd4439887212242498b308873241424288ee88570c3c9d8431d89260c2e2b9847d0e390b1e17a82f911390b0e31486210c4d08c623c823084a70bc4a144231a03e189c3d28f5f1ea61e42117c7b7001102e68328630807b42ac1144019807a09543a8801904a608bc3a78439017210b414c40b982122cd200cc0190ea200f4866845125ee095421c8109020602e4216842923fe08c44ca8a34846300f412a831117fd02e608181090ea20b0c3aa40198cc600f4368842b01720b1c0188a7d1e96435411886530032337c25c42c7807a10e436880b90eda10ac216866307ee104c185825505da0b1c07a86ef1686156a185c76d0e9e198c4ca830b1c5235746e88d9f063a018c8d5845518850c2e7b684b9221a316a05cc42d007a1d3c228830b016a058c05c430b9a1a10b4084803d061605923aac03d0eda10e459a46d188720424368430b86160952368c663166908c61188f948ab712e43bf8f2c887300f41c88930842f34a410b8da30236358210ed0530c5104be0978d228433396410c821d1a6d06c60d88298886302dc93f442586720ddc1b243cf8e160d92104cb2317321b4408f8d048397072c0e88e4f1f8238d20eac687186505ce0618c5c807b1d440ea8cbf03aa03041a28751007a0e440b9810b0c1a4a320b9c4250182135426b8c65199230949fb81cf0086342c3aa84bf02e611f46678713085232ba09ac13517ca2ada0eac209085a156c3a88f291e5a075407f89f483ab1d442ad8209085a3cb479483cf084e00f42378dd113ea4a9c21881d511c910c6104842d0ab600f43a88f291e5a109c23789f5254e10c430b85e505d6326421c8e90879f08242ad8751079e042c216875116690f3e8608431079a0f3c8dd826b05d9156e10487510ab6109c2068c70841304240868d111a0e08243a88d9f007a104c67f81031862115471480d71ba2409c02f91aa8413341c6888751041248a446f42098ea200f408690cd0206409c2058ce904123cba688c3df1a0f10341fb8d0718e345d4176477f98e21dfc47a4bcf8b062f3a137c1f504dd2c8e0718b229a1f184c9c44cf38ad2353a62ec0d718b92b5e2b3936089ef17d427b41bf837e462224fc2f9211504f624f813c9443073471b43bb895e0eea48fc4ef123d26a64d19050929b178c89944f38b1613ca150c0ab054114062ef8ad689db160451044018c36100224dc5fd09350b4e73f8dc102623a8a10bc11f0246343a0b5d1091cfd05a617b82d2807b05ac086810902060ac410b922924ae06f40ee81d703fa0fdc3a8840b081a253497a92a5007a38a465f8dd1079a26a43438d11050e05a4214850119e613b467486790322035c6d34d118c2e0bb2686c0ed05d9156e86083de82d705ac085855b02d611448e64b359e523cb44fac4bf1c5105ae084816b0ab71d4446f44258b7e27d20b5c16b07bd0b0e069816682d74a7406981031a0e1034205860d0cc604240b58b3502ce0b0c21245498a92156c1e84d078ea24302185c30b05d905ae0b2842d02d530660ad8b15983241023a8c0050cc1069603181a488730bb416290c10872023a270c75109c106460c88b1499eb15142a6823699df074c882829a99d70924125893299c30ba416e8a9e99bf406c9544cdda00a168266bc5650ad6021258acb15161d095e12b8f0e988723947944be58246047c68949b393663cb209acd831c6204d469749a59f32021243dcb3f073e2de2275c56725a651a20abc15721c111ae6218cd684af0f546ab41d59aba04bc796418ba11e46020aac155000a024a0aac1d5020231d40ea8cdd17ca07540aa800504ae12bc229910321f603ec0c584d519bd062e0ea8257095e03ec22990fb220610342058be502aa00140c584eb19bd062e12b8453080a0754235905d101618642fd8405081a174c0c5887a84af17ec5f28005047a0d0c25a92dd04ae269266fcf2f1952342a66ec159047a434a66cc1d31f25335605380ab19b532e623e8477141d32a683a8e28934b26947944c37874a12d2585cb0b1d4907560ea8fa1186e12d263ad23f18b7102c1e64c43815e335261bc1d524820014205934727552c2e72984f11d0d20c608683cc8fd33a4472e8ec51b3e3574003c0a9000d04ce3f48d6f1a3204cc6e347e98fd220c468647e9825a049c6c841d58fd2075458580d508a643ec881840b17ca00147738c372552152c86c9027146930de0028c319e52409c4724b0b8fd207542298be5000a30c418b91c9161530c626e80b083ab114c87d8343047a001426e817f029605440ea483f907e11dc4314ba588ee26725d0c9ed08f2279a585ce291dc60cac7484a7d845e3e5253bd019217528d66858f2e9353))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f20cec2db1f01066e16b877e83230b644fe417588ee3d320b6c56918f9020ea3e808282bb013c59e40c187120d0203fc64b02d901a62f1806a8087125c70540278aea2f62005c5bf0a8e155c06083450016010c013810901f6041c668903907a220d2021c00b0a8e16fc034804302123342034c00b216e05d2021cfcf004e002c06083450c3a042408391bf11be315c3ad8ce11905009e0ba800b01820d142ab8547020e0f449478cb4801703041a284d509ae136c005804f006a00dc2948027267a308c433819b2289009e0058529006e00d4013804f09b601a402183af06f206641a740438086002c034804d00a220dc03f83e711bd01fe403800a8087002c1f180430826202a034c00b0a5200dc019815d009a00d402880c1180632b458680d707c20ebc1bc8712808714a401b86d10066057401a8027018200946008c4b1956331c06b81c5067213c41e7866e801703041a2800b21464042005c4d509b6002c282819100d2010c0cf8bb2808705d4605804280d3010c7e78069001605d42a385bf033a01fc66884311745067603484bf0322010c0058fcf0a0a05d426a854709b616fc6058cd1237e043c5d2875b1fda4fec0cf897119c249cc4728bdd02362fe20c8c1751caa010a03fc4d509ae11f423b8b8310722de2021c0690016010c46f8190808704348df85bf0a8e334461d400b80d205d406084db09b206741c8923f172e308c021801f00b646c45e583b900fe1a2437e8203097e332c61c9243085a31843688bfd03c2002a101c0c1008e035c1a38c0306721c9c656419d82ea01a460e8cbb0086030426a84d725b22e6c1ca921b03b243a40de8203184e311c6368bc3248600b406e819c84070434628419d982a002a034c175018200941a28c21008620f4663837f04060ebc30e860d072248fc05d80690826016460481bd033a300401580d721b605ca0cec413018210b4393819d198a32ac033927b07aa2faa101c175107a135426d8cb518722c4c086819f04052c4e0ba883d198e2c4c6b39236962703041a28cd318bd20f626a84d725b20e548749236907314245b843e387c614a401b80350066135c6638c4b19562e4c6c0483789aa135c41e88390a1220da586c5291975064626b84d503222c349a68b12907f315412a4835907e11e423e88349793013402883e690e30b844384971991a030426a8ccb179225c461e4c5f89aa48440424c3b92ce320a101c0c1068a13546448c5f198e30ec6698202982b03041bb8ca6869f010c0bc834e981710c41f48ba29767030426a8bb292cf45ec4b391989767302c60a8bb312e2308a1f4c051009a0fa26c0c4f110a935fe1c092ec9aef058406a4d6b89863af26a0c88126ed186e2eb8d408253186c7d84117822e04a408e8daa822f35dc08b8d6a9af7243c44991e3122d35e67808efd0c063ad20d0c01902a906260c48ff3034135d61fb9283044610fa6b9c5eb23fa18226b8d26b09d10f1e0e283c69adf058458a4847908e1baa066c0d90199086610c8e7f1ca6088469f4411888217142084d6989f248ba6b2d029027535866f486031bdd353e2428e149423142c2888a108cdb19b49ba46e3a4a604ea35cc1c10d7103de07b86e2842306542b88210839712cc0e54d038bd60aa413082f5240e340a6a5c04f0562268a5d8c4831761061e125856b030d348e17c8d231eaa4eea0c3c187099135267f385331c21351e0f5861526c9350628593fd20122b5a47ccfcb11f21e54299943c9a7b3f547e54d3b8a0a0d6c27e83ea9a670bfc31394289a5b141456b4d298bd6175c5eb40f781ee3cfa270c56509c10f961f683e49a4f49547d94d25848626323b1c9351416271450687d31411117e6758a0487bb162c1af87230ec60f7422f8e4a87f70d7c3d683fb0f55348e17c90889443435c56a453f8af2178c78542c1893a0e7c16044638b52118a063cf3d018e458a160d46705822882231c5b50b5e16dc29f84629a433cf41f54d1d8bd64eea68dc6eb04a50fee3b1867707f5108e2bd8d1a87f7108c72543ef89a20fbc3c5435187f60d4268dc3571a35031e06391769a37179c9944c298ad230a2279c35f09e514fe30a853e9a331dcc1b54cc9a13618942ba80848b3f142c2cf4c99895e4a4a510c2f5247618e20e5c7fd1dd5071e51081cb1c82071c73349a7934e33247094137863e36b409b8d68810735dc0418d7498e331c425e8c989a23070c0e68e5299ab33540528d2e8397073c0e5446988d211ca686c9650892256a667ce791da20c9c75a46af999e1aba65fccbf1c1e32fc6d8812d1a4d341e02f806319b50486090812d1b65269e66489a69933326474d4d05a79a37e4707832d1ced337e66f81171a95337e6e581211a3933266648ced1ae204946b6431f825604c46bc4227844e39cc18f8e7e999f333c08b81131b21333e6e3811d1add332608b81131b2532fe65f8dc9022a352265fc1170242346a65ccfc906a2007a4d3cdb5025235fa27dc4fb134d32be1f6839f2449326674a84c31bd931c674d8e93098237aa5d2d413174a315a2e3c5c7082131967658f370c063cc262ece891bcd316e1d283de80ab0154a2242e992c60ba451b4c438a160faa61ac1b9053130c67798ef50986383253ecf211c4d11962f591dd0c0d0f962c183e508c928d651a8a7c984b03dc83e4bff88ee) (ReplayFast.packedGroup 6 0x49bc35080cf231a105c6e081591d45182e06b8cf101560794752805300ae3ecc72981dd037a38e4011802d08163a0c1bf867f0cf21a84359918d25d637040818bf482d733c402f80ab25223a7a02ec0ab1ca6017494386950d7a340207ec05300ae3ecc72981dd0222182c0a080fd028603fc69f8cf117ea05aa305c1091ce6370454a81dd1c72008c02980571f66394c0c1802d009e04440838cf117ea017c773896705662d1ca2686ad066e1a2c3058b41029a34fa575cc071d452a563b88d8b01862912169cdc11d460b4c22b80e88ee31dc40a488ed8e6e3a423b8ce7f0ee239a4084831b1ce51dc664b81471a7e0a1473f80fb1b820a247298221020e04246788e731fa623b43b88bf4950f08847298289162915761c981d886d7015c0de836b066e1572085c10b1ce5297e07e8cf0948b03ec6e0442798ce037c06e80d71d3239a46c580d505160a04206842703c1276652289d90f6e3e0c52584e712ed29162488af093b30bd48278af092e70bdc4ec46538b32194a237ce4d08dd25ae20d84151b4124be15a8cb2900f092c4d247f18a16141c568478d994a0ab41984771a44e2fbc4b3456187ee17942b0418b85e2062c1294633861e18ca315c2e3263242645f445a987b21c8c823459f9ee603941798a5f1b3513de16d81ef0f1a16a42d687db1a3511a61ab90f488b30b5c30a81eb04961ada1ffc6cb0ed6201a040c58b099e0e7c30a857503d602046a387710f4a116431541b397de02120d1c5810b3d01be1258249125e29144bd806f271e01cc18b85990fe209046be93b3090225ac4b7839f12ee30b43b0808512e609bc671406f8496221c124892f148a25ec2cc8241150e255c8548b5322ce33ec03781a312e606cc03983ff01ea25ba1ffc4f712d506ce5a981b303ee4c2c189878f0bf61fc49e183ff12de25ac23485d50c5a42e44bc4a878496221c4a282f3049629144bd8249125e35f424083130b32090416b8a8722d238cc07281e70a7615044b78ce3047608dc9e189730116068c039896b06be518c7254a8784963dcc3798f7f12ed29161258a9512ae2514522888702ee0f8c4bb4a4584962a544ab82f5150e0924497831112d60f7c2488a451ded2a561258249125e4e545438073049609244978979131225142ef82e503fa33ec443903712e52a1e209824b10461edc82f889f12f247144a24a45849625ac124892f00e64e3c4bd84910b0a12b44b7839f07ee19844bb8bbd0f761c8c1eb835b08762ef43dd876b26be02142238019164a3e9462b49fd85d619847d2489fa0f627f45228073113e29242f98ff90f761dac4a285831fe9291644f80730be629044bb940315e1290613082d727721b742ed911693fb227c03985f3091a19043dd876b1536160c7fa8956913f01cc17c82fb113e0bd454d82f512ae208c2c189e58ad6092c9a587ba92e31414285812c913f0bac8219395113d25b616c897080e729040398aff0bbe25b45758bfb15f520ce17b904480e72904419807316022bec4b6824b05c6236c54a82eb0f2e4ef49ca895f92be12dc12a8e7091b7160c2d7c24b0ad634d2039c9fd13ca16640398a9512da098416b85af11b605dc1798c1f1ee61bcc52245af95fa16bc9d5407385d64e0c186807311b529169ab8afa943b24dc7aa897093fb2bf44fe8a45150e28742d788db061201ca543ca4513fa198c8ab4a4593fa2bf457d858704920b541758aff0bae13aa4fec21513f92876175915694230c2470b49fd93ca2a5457e8ca32562290240fcf8320be207c12945af8cc62bec4d48a950b5e27949868a4093530c3c394c72905d647822d7c5990cc62bec9d98aeb15ee16141cf85af0bb629022d7c615148225b40f5824b0ad616843bc82a9135216bc81249a992da092c3e9856b15f24814a24909480e7290403989a9022205dc70187371d9d26a617982f7152a4b1c4f2407385c625b2038c07100e602824d3d1590dd61c8c89b497182ee4d5a08cc3f703c1006e00d84db06d6046421b8a84929b11e416d90bf08b923962b3887e91bf1a6440c483d9f7e043a41cc5750c4920de1778f8e906b1614812480b917a493c44948078f9e063c4a6477f8efe4d3450d851114391dfe50a8a111425173e1f285ce878b0f141e08430824b27bc5278b11263225ea091c9a702460492393c24b03d6168c106850526550ba616d82e88da340ec9b9407380e610c2337c5690aee26da30ecb45049227ea306c3f7272504a62fa84f28017002c09441898016062211cc00b047110ce00584328ba7002c4d445bf801646ca2b0c00b19250b4600582d08aaf002c8e7454780162a1a183c00b060d14a600591c089b7002c97044d980164ed2119c00b0465135e00592f280db002c0364229801608a2143c00b050d1356005923488d3002c8a9444580163dd2218c00b0ac1078600585d2827315d42b9897a826f0ce41b2413180164872097c5a727f902d62ef85dd148900f600580b5007904b68e183ea824b269c0f0813719da35b2091c125026d046608c81230262049409c8d148247046466f8db5025a34aa08cc431023204bc6d641198232048c68b443199be384a1f2c00b25310f8e16b8d02879f11dc5d8437989320f921a7c5911a650d062238c70863f11a483042038bf211120aec05702b9078608c831e80f701ec66a407d814a)) (q (ReplayFast.packedGroup 6 0x4f648b88bd112620444874117822e0bcc1548a36803717942fc8bed0c2e352c2b083f708e2192c31782d504be0c1c09190f50212053409e801b086e135497e8159188a3dc438f81e303fd056609d815905e60fac51b8177055237d46ed84f11bfd056609d85e511a2245c45e889305e22044453890f04de13a47f781db046d006e87a83f708820a643b98fc3070606e49ed80710036054e45382f111a10536219827f2452110427f8fc2827b04ec0a68c3107be42741c58cb906ae0f1449881f90a5e35e41548d0514de28dc52c88bd1392130c09e414d9d6a3acc2618df2826f0fdc208412387ee11cc1d48617075617947d092930956151c1f4810482170a0421f40fd84fa0a0409140e78bd62902067c601210606e42cb81b503f2126a065c5bd0b8d0246859800e80f701ec6a1804f056101ee0658091006a00cc69b81c31a26036415280371aaa01340278815053218041fb84411aea102c6a88d6306ee033c66d8003015a01ec608800e819f041c08680cf1a5d032e00a804f0196066469840d1864e003a067c3291a89032e04880331a2603641388d45021204340818d2f19b6347c4ca8d631a0e05cc8d5869d08ee0752048c0331a2600dc6aa84191abe104c91f8d5c8117054429b405d84b6003e02e8df1001e23b202ec0291b82415c74c817118ce040c1138a77081a1014143402d851e0b42014d0571d323a4491f8e9f097e3a8c82b8e9908163a0c0148d3f00c6003c2138177082610b42148d8b1d0e030c06591ab06720ddc34e847721bd00a67489057253a3a62007c00f1d3200b482b8df0801f3a440148d3f001e2d8a014c02d1be200a46e0805d02b6424a02ec0291b8200b46f88103044d00a60168df1019e01746c580e30116059c0148111062a0344020402981c6022c016805d02ce12c46c580c300c604446f8841302e61a7435480e7019e024406b941d095a003c1588e69065239a430081ef1b16104c0b99265073e164c350848101ae0bbc0538c6307ee00a412f828d0572344437587230fb603f420584291d063a1c74f83b70e2503f69ff843a805339a46c580d7014e00a4633829f09ae07840e98e83081a32849348e9880bb0174067c09101c6022c0168e7f150e0592048c02d1be2209408886950d3e01046c5809105de2c540168df118ce155c2d24091822200b46f888250d2a1a7c0208d8b1cfe01760b08ea3005a46da020c0d7231900b63b88d8b005a3a8c0a2814f02a2370469f8e7f00c6010434986a9125e0424739404182221dc46c5802d1d46053c0a28dc102a239fc02e80911ca6010474c8d3f044231ac05192a51d21010669f82210826036c20c918d1d0e1a8c35086c10d2e31ac02081ab1d2213bc1b84091819e3a6401a800f01224c1a067c05d08261dc46c584191d0e036c0168ea3028a37040a78d3f001e033c1c28e90819f030c0a88111019e2f1c06480d18d3a1aa425984550349033e00e81b706dd017674881110ee2362c0168ea3028a370406180cf1d32303435087030d2e053c69f80630056003c02e837507260e2c1c28e831d0e009419c81370cd613bc58581810376085440c80fc80bb00b475180bf02221dc46c581451b82030c0678e99181a1a741f083af00b9033e3b88d8b005a3a8c0a28dc10186054473f814f1a7e05c40078111088e024474880bf00b2441c72982350442202406884cb1346401c0fe86a30e960a9412f8873100a1b0436e82b5104e09ca016c00f019e3a640168d3f16c63a42016c0cf1d321dc46c5800f005a106c7438037070e4c1a016c0cf1d3200b4048c3911d2100b6007930702161dc46c58dc10186044401b8e8707aa00b435080d0805b1a5c381809106c200b4678410b9d22050c73f81411a7e033c74c84810ee2362c00780bf0722088c88380591d0e394c11a841b04421b5440440cf948a1dc46c5841701b604440838cf100be46ac22b8e9e801f003c0298faf1d21017634386a9020e33c495a8d3f029e053454a80e300ba3a7a007c00f00a6015c1f08e90801f033c3b88df1001e3a7c15284bf1ade3a8a067ce9f1d0e033c6f89091001e0a941d78d8b01b237c40858dc102a634fc0b18b1482a7362c0de80a702a605cc34e8e910d0e1c4c6198e83237233c20a9cd8b037a106474c871308163a0a085c00f054a46dc60c8ea2819f003c6c580d91d0e04440a98d3f021637040a28ea308360f5406786a10d2e024452f410b82a634fc6c58e9f075e3a1c00781110186018c0ac81511cfe2a6434e86870d524ad4497810b19e1056669f8063001e362c06c8aea82a7003c6c580d91d3e3a1c088814f029a05047518dc10836030c067869d0d52017407ec10719e101766e0805f05a5003e748800f00ae4732016ce9123723a0a007ce6901fa37c402980571f66394c01681e51d4a33c4007805d02a63a8c0ad8dc102b20e041bf837b1d323a0c743842921b905660de805300ae0a8474883af07c1054e73480fd236d01766f880d7050a362a007c0fd1be233c405581dd1c72014c02b8fb31ca6060c0f28ea5037a044473f805d1a7e05646c5815f02a63a8c6e0805f09823a6419d840b1d0605ac34286a71d3e003c169433b86fe0dec7418e87067610bc94b4159822206f402980571f6607940ee8e391ca6060c07e8df119e239fc02e8d3f01563a9406b860b1d32) (ReplayFast.packedGroup 6 0xb6c03b8a7100164f5c533848f06163e8452540c7801228e416d807714e203bc07b93f9149645843d28f531ee6031c64c8a8e818f00240638a3881ef01dc538847d0279031e09991ee80ef01dc54780091472031c45f80f714ce4e3c52d813b1396159c27b40f7801228e416d847902762ebc3d28f5f2896296a066c0091472002c9b3878f1395031e0048a3905b6039481f859f0f4a456c23c8fa680ef01dc4e5861f001228e400582db05ea1b9c45f831105da3b4a03bc009147233944a840098016096440b8009139611ec547907122da44b4377844509b203b416a82eb0bf229c45468a67186e1b5c525400980ee2a3c2c882f91ef22a3406388bf019a29c423c80090f6e417c3bb8950819b03dc3db905f019a04f69fc8a4a819b11f406641338922296a07bc8170c72120407b40cd902e458416a8c24818f2a3c0bb849f12a101de12c867100162a3403b88bf08560eec5338a7112a2120c23c8e4714b501de005817705ee2844088800b027609243b6800e8017254409d8661026603342b580c71472002c5388259102e04f42cc84d9061a438c9a78ffb072e01dc16585c30b92172c071848114960cf42308a5b26521cf42c28a7b0ed630a42ce8507150504f609980cd018e28e40058a71139607a42c38245027a22fc18780ed059e0b3453385c3090605b452d8a4b1c8e4fbc546413d939609140058a7103d2161c244816d14963424099c0c7147204561758662819b031c51c800b14e2096423c86711519031e0058a71019a41340638a8d001629c42f2931102422a3c09d81a106a225440f5856b0496045417982f1117e272c9c78a5b262a048c5414115818e2a34066800b14e24c4416a895102760454125856b03d616843bd8f830d1a184c7c18f6508b60af2091c581276e110a090c63b0cc1045e37587bb230904562c28a5a81fb121c39e87bb178a1172066c00b14e203342428a5a819b002c538861312a207ac09d856b0496296c1cf85850b421dec80e947f1ec9031e30f86628017033432e800b1496296c0668a8d08fa03f445f80c70e9a233a063c0c70016292c24080cd151a15cc23e80fd117e096440b87232276272c2228a3902ee2b32063c0cd151a002c525847d01fa22fc52d84931e4a1cdc310400ba22603345468817022a28e409d865b1f42038c07e88bf27c6299c247856704b2191c327864b14b6002c0f38fcd14f625442ee82e110721e043d387ab05fa16e412f85b30cee272c06383fb1505045689080f50602154498140fd819a197425793e0819b04ec12c8661019a292c1d28f0d02064aa2066c0cd1e8622fa066c569102e1e5c51c8259022205dc17985e519a20b544a8864326ae272c37a8f830b32096440b911f01c610049ee8d7d08ce51ba016c295005902560c28ac4811f0b547bd408382ee4e7203cd31117de0d62038c3f70bca185c2fc80b9000a43d49c9843f07ca195c7e1406d81fa37f2034c5db05c6445a02dce0d0c9e38a201ec8af11a60fac44288cd0552478a017d02f1fb9006e6b2800e8003048c25c830702460fdc2f286170bf215840008cd10c6a4c445f785450a9a2e9c00d81370866135497e802f19ea173c3b691a7107900be29283df04aa00f43bf802f0492342c17b8e74807b09541ef854e805f04ec12a83df27421dfc121851a803700045f785e50c6a10a422890f9085a048c5d3856104be0c1c1fb861708e200146a5813b0bca33442a6854b17de102c0c6802f0036234445e82d7027900be953810700f1006e28c810e800317942b085f90002193c86090cd003610b4214845121f2068486090cd0ac2097c09d82d5021204f41ef902680370a3c09b40018bca15842fc848107ee104c30b8bed0c5e192c2388d4b0036068487a8109029a00bc01e829108821dcc7e1838325d24f6c8e181b100da016c1ef83c107ce24c41ab81890146071c4408d05071a130c6ef80831b5237bc6b0800101860e04066405b8bca43d41fb84411f861d7ca1c8136807b179487a86171a9615841fb847105324bf401e805b00d213a41378053086242ac2e740698a4a342c53e405b87be0e2c1f38931012a32e201ec255110231741ef909d06ae14ac6858e9d1d2e130c6f7402f8c2e17941fb85f90ac22fb4325801b034243d40a681091a9611c43178307024601a421b84d525fa043401e802f197e01c44bf811504aa11ac4bf834505aa023c62e83df213a0f141d78cb906ae14ac88281e700b6335c0e385a10ef61b1c08b82f705e6277208bccd72692112c2268085041a083c01183ac811f40a408b83df011e04846ab4117868a045a08ac255068a04548148c3107be045e2aa83571f2d04566f18d39022a36ea038c235047e100c137852518620bcc1f587f11d860c8c713403d80e200f404d80b703fd01a61fb844105322a143b9807104664f6a00dc5e50bf22fb430b856107ee11c4325862f060e048c09d801b085a01a408b815302b21cdc953813282b32a1494e86ae82a7234448288bd0552202c75a890f08ee108c47041178276179430b9257192e0ac43a7827f24d6026c54288d11016243a034c01b085a185c2f285f917da192c3178561060e01a492b8c970e9e09fc04d8235150a054a04dc0710472026a034c109003610b422884290bca0fdc30b84710ac2097c183813b05aa102c03490f9022e))) (q (q (ReplayFast.packedGroup 6 0x9c61388aad04e23d0c4698295091609c423e857302ee460c38e42959e864f744648aa3092611f42b9817723261c72138cf4304e20a549ee8aa2852b3d0c13891390f5e19cc23e93dd119e2322138d1390f5e19cc2eb847d089209c4147c48b220109c6463848f200109be4ee827113a626fc7ae892d0f361dac13789da84fb11e416142739fd6443a138c27113be09cc4f0892d13b6092c4ee825d04aa26fc3e989d70af23c34084810302b212c4000427393a2276c4ee863b177a1eec3b5935f13ae09c4a1589de84e3276c2b389dd0bae09c44ea84790c461eb43d2876b1ea62f044f089d108f2175c6a7861b1a762b5a138c3f713ba276c2eb8271139e444c9f1848113c227442f590970f761ee43b5875726be442c4eb427193ba276c30f913908fa1eb43d284ed1ea60fac2fe89d1177a27842ca94351852124c44e426f849615ac9aa89d084bb092c0da425b85f60bd446942599cee130c73c409fa4aa027a07ec76b01f9095e204800a83e30bcc19841ed8b0a13820b6c569272e1e0c339877b203a09242c3839b02da40ac230905503da07c41f983f52899094617d8be4848b229c45e927911a108de2c68b8109062d9a11ac74f192e37a20ffc0ef0f3105962c18164832717642f582f505ae098415483e30336493c5f1920703fe037c379879303260cbc41080af0a2e0942112c0d326d5088e0bb82f306620ed437a418b873202342c981ef0c2a090c2bb915d03161b3c2db8f64842f159c10b877b272d085e16d881e841b0bcc4b6420985ca43ac7ae41ff84c20bd416b94730fcd07562468fcb22fe3e320e3c5df17bd06de5e9945c836b095400741b1831e1f3a0d5c26105ae0d3a0d2c4790bae23e20c6c249001d062686587651eb9061e06f87328027004c18f415b80262eda09ac01325550416009826e8117004c98340898026151a03dc01328dd0176009912280b3004c3cb405180264f6a027c013264101360098fa2806f004c3c3401f8026007a01ac01300b100ce2c18cdc806315946d24029800212ea00bc001096d005631d8f6a80272f240148051002a00cc0288029002a00c40098567009a013c12e8017001e092c81087f88027004c0288029002a01340278134806300a4082801380a200a400a805d006201ec0268037006a004c027825d0112003c3f5824b046a1fcc4d98cff011606243e0413584ba003c12590c1100100ce026804f04ba200c125800e802f0134027825d1982003a00ac01510ea00cc00b885f0bca40f441d84771e51005e0778366802b21dc0098015002e19d4019813510be43fc9fc883a826b08c417387fe806701340d287de8053014401481b1026a212c04981870066056a0c3c4b10fa900ce026817f0962055401b803301163654778906d1dfd04d60c3804d002600c4019811102fe212c09a8995044a056e0aa8fdc805301440d88029006e00c40c489b301163bea014c05103623bec0da8031006e26cc0458e2903560634014805d0f1e1f22014c0371e2a00c403d804d009e056c25883171ba2055412d802920b63c8a0dac3150fbd061e2fd8309030d06c61778d4a835700cc6cf41a582fe06220c6c0351cb906260188033195104169fc8104830f09ac82440518cc201443278d4a82df1de4a0b4165a4ea1de45e84051830e0144018803302ca213c0b787d50a6e08240c4881b01ea211423c8216831300cc01887d50412004c15980f91026210c2478c9e82df0594028884f030e203c421818d265a206c0c48037006611e40b780e3248a1d0439f8f5f1ed21ebc3a381a5267205c478c84c6834b0bbc3da418d890606267a1884482cb061c01b803302ca06240d2848b031a10f47a18852831b122c002818c834b061c0b28051031206940d581550342204c1678edf10c60b6c40e41ab806e3c440188d590066367421e8f1f01b61064429941d01de373a0d2cf4310bd062635f803703121f643ee8813105a1f5a0c4c49310c90596242818700a206940b28f1f000a00dc019818910ad05960288187034a00dc01880510066111c21e885b08f205920d2c0370066367420981a502aa1f4478841a5834a11e443a41a5806e00c40b241898bf24a0a0b7c31502dd061e32f8051824200dc0268033009e01440c3885110961afc7ef8849109a142c0c48005087a210c224896b1e2d062601b86bf1092013c0288035123d061e01b8035009e014433086bf030e06940c4891f10dd069635f804f00a2061c01b8035123e21b20c4c187009a013c0288fdf0d7e00dc01a891f1e56144443385790bc6005402784e8830f013402780511fbe122c2428189031a061c42c881310c1063642b881310bd061e285818683131afc42a881310b9061e01b80311e260f546ad40438892010a02ec04d009e0854124805c830703d49494173a38622ea0b5c39f0b5a16e4242894c82cf12147f1416584ae3c920b1c255266e003a0b0cd2514090566002815386823a4c74a84bf1bd105361da87951eb904f62b48be681ef161484f40cd8952163c04685a8818f330c52640778b0a061a005c00b00122a3412c82c48013002451c82db00ee29c400580c7117e05dc07b80e302662a3c0668f690f62426c53d8a5b27b2124c1858fcd149504ce24a819c81ef002451c82db00ee29c407b8a8f17a61e947d09209149503de0bb80091472) (ReplayFast.packedGroup 6 0x3ba201fc03f01a61cdc771403f80723bac95180d50222051c8e98d4508163b5c774810719ee46b41ea8ee303963b641c8846e807300e4771814b0e6d00e6704803f00723b9201fc03f192235dc769855708fd011634486fd231500fe21686588077382401cc4c31dd1007606c80351d5e077400e4037814e35148cb80a71a8a019c0578e731dc6028c64883c3079208a404e4023814a3b8c94d8d44803b39140eb8e5703ca3bb402b8037001e008c0de80fb020e371467b8bf5015a4f1c34486b525d63b5c207801d1b1e102c6bf8ee4803b324420385be800f133c266837b000e1d9c28e400789a2133c1bd83628007001c63d840b190a321c022803b177604fc00e8039000e31ec640838b00062fdc01584d309a2030c02f86670d3a3034093929b17b500ee64384c3020e304a00ec413000e31ec001801d17ed00e60038c7b00422eec0838c1308160374642401d8832437463f4007800e321426684d1003a2f52016c2130cf6056a003c01d09a213340038c8f06fe0d2a003c01d09a213341a584d3099a01241bb8c8118fe013462980071826030405f86bb1f5a1acc6178197040a0d62003c00317ee001c089811b023e30145ed87311915001e0268c53000e2f6c56e803e800f0134629839500062fdc016813503b231a40038c40805b134c26780bb177600b4620821b11be069a016c4f9188900760018bf70e0e1bfc3608691008e304c01c837500920dfc1bb8c81191e31fc0168c53007602dc05d8bdb1776046c40c821504363104974801d1ad100ee26984cf03b20d3a016c03906fe00b46474039808e304c37f869b0de200940018bf7013200e4070811c80730094378800317ee00ac01c804b037a00ec62981cd056231a201dc00317ee00ac01c86f1004a012c0de80df0076321208ec041180902660018bf7005600e4089811b023a30145ed8c790132314c057804b039a070463482831881056e20c842481c302ac0808bba81bf011c60980dd8986321a060c4cf06fe0ddc6408c8f18fe02fc2ae8fad188206fc61740478dfe00940018bf70056134c268810701f62eec602805f0186199201fc32d18d100b60268c808007000c63d803f05160a045d584d6800700fc1428c79000631040168c8509a6134426784cd06fa011c0e281c1191e314c1a587070dfe1b0438581ad04422f6c164838918fe0d9420a84131916057c06a403f805a321463484d3099e000c62081c303521b0c3b4803f191e1aec3438bab008e31ec1c78407081e0f9463c8323182603ec0838c05177603040f181df18a64f2461740c1a0163202023c4d3099e000c62081a90d761c040168c8509a213345ea4003805a32145d584d1099e13341448291052e31a426b8c7b06fa0d2c38386ff0e8a1c2c01f8c8f000613940f083f70182321c63f8365082a322c59d80458986304a001c02d190a0a2463484cd09a20a4414b8bab09ae31ec1be834b0e0e1d1401f8c8f052631e461781c900060c8c60940038072041c6438bbb0006028c2ae8c80807f133c266860303a20e0428f403b82b63202016cbab09a6134426784cd007600b46098c8705a2041c2058c41177631ec0d483b90d761c041a6403b807631a45d581c305a23102016c03b18d22eac191802d18f100ee5d5855680732eac01c8c1301be037406b8c8518d2155c5fb4039807e011426984cf0072321406d80e117ee31a407d828105120a2c6028c4103521aec3438bab020e321c5dd805f2522135c63d4039808e2fdc01f803b0072134c26880fb020e321c6028bbb0186017c33286852522102c63d4359820e2eea09fc0fb1809011e01f804509a6133c0238111027e05240a38c0518f22f6c0318359188206a434c928686b32eac168c291052e0b421a7c1a91881011e02380451756134426780d507a63ef42098c7f06ca1c44360834f18820a44168434f89a6133c0d4427384e620ba1a0c48b073e0fb44a6433d8b0616145a5433ba6f6354a097c7ad0f7604bc8354327a1ea3f0c80140eb873216142b487190e461dac3ba83bf213e03ac9aa431f8a0e13ca11fc2a702f20cc2112c4491de5025e2cb81b91e7a089411f8369012e0142180c2fb14390b6e2c0920485a7176c17a82a90e850b3e17a81eb05b24682166c08d049216149aa84930ef21b347f08fd722790b2e9aa82c38ef20af6309839f10690a5632f816284e31f4c5c040f3890e2b0a03bcd7d090201dc079938f095609c455588d1158a0e6423b88cf00022b7c3a440f380ee2ae414a8749203a432c079429580ee04ec2248481098a11dc079c0f3158901de0798295158e259423b80771576432c39e876b1e922ab203bc481271e234c03b8aac852b03cc14a878f0cc60ebc51884770e5628bc9c7800124c60f7c15ac0fb1c450a5615a878f0c8e120414a8d0d12b617bc395827f12ba44d444242958f1e191c2408599271e12ac442895912ba0a5423b874d20a90ad615485db049625c46a9877d0dba1d5c30385b300d10a861f585090a162b3a147c5d708920a3a14fc3b107d501de0bb80768013177c2eb8008852b15a43b58c2918864d82138c6630f1d03ce1d78f4304e235f424084ab01e623545728abd0bde112451d827f82ee3d6c3ce84ca81e717941ef84ab07f23d0c2cc86190f1e191c32781e100f603cc07d81031e1a153499a827f0161)) (q (ReplayFast.packedGroup 6 0x335c12592030b4105c6042899b02e2267c3fb87f50326144416941718566266498681710ec622349c78987185a25f20e7c06f001d073617a82f904dd0586481816114d507260e48ac683972e14138899e839328c45608ac50fa625720e2c2550da2003a0c6c2550319070e5c78a1900822d6a0e0c50b05b506fe7a493cb0ef506f6183896283770bd40dd41738a0a142c0b941bb85f622ba0d6c0411e1506a62b582d507fd069e7d0818b82064c420b8c16113360aa416b82f3022205dc04183e3066224d44cf86f70eae439c4cb8169817e35f20b0c08515820bcc8f88f730de608345b6415f9e9e1902067c13f124a057c493800928ea057c493813f124a05842b386230f4a3d4c3d6876b16be23f42c18f8d23d23ddc48c88a905de033a0b0c47908fa241c47191131f42475c24080e3033a234a0afc13f124a002c8e287ad0ed6198c2b3939702bd04fe0b088e3001604fc0c588d3027a22a43c78161027e22541258171034205a41ef8197821231720b4c1710c5e18b409f81a100160584471818b11a604f4454902f0e9e1db451a8647248e05a405792f926663fbc7cf8f3d257a30d20b8c00b02c2238c0c588d3027a22a409f889505c6092c0b88e6d0e9e1db418980b082e3225400582e30316234c12581610e6e05c443c8bef1221062e09f889500160b8c125816111c60bac02c890708ee39bc12a902f0e9e0c343b680b0827f225400582e302c2238c493866119e604fc00e41719c0a40bc6f04161912a43043308161107e092c00593110342054c0b882eb11a60db46be88a882c317940c5800b112a092c86092470cc2191c325857d0c2e4fbc0d082eb11a6065c454805102c1065e1788259165901469b180b703020144219926b22c64cc4151418b84aa430492386610c8e192c2be86170e9e05a42f18187a6c6060605785d303f2007a0b4c895001609540b0c911241e02fc48c415f8f1e22a20aec9dd08b228520adc4af01de170209fc2eb11a5013e2e8826d009d02ce05992a108e904ae022800e824f163c160411f8b0a3fd208ec07704dd046e07188bd25260394537411390722662087ca5d169227ec9868aae8217161c2c289c281c34d54347936081bf1b2c83984cd03d60b747a38725214a08442cd83b32821037628287f10259036668787bb1f19035e507848513f503565648485155d030e17d89368183198c1d840bf9e7a06e499192bd222902ee15493451eb901060208f3d03ea07e49a140a98ace0e7c2c2848515ae4d54a2583d907ae131426481cf01520dec0c3402980524a4a05bc1f9047208cc11d40af84da4f9a055c169271a235a053c5d10215029612b86e2814742f48618b20813b02745988483164d02762458485169d02664a28a491dce0bac515825d0f1e293c0b285050a16470c523409780e6129c24c88dc81233f641ab857b20960f441c991cc80cf074c025405f8bae069443f85051fb2453202bc2550121014e1768967003901367c8888c8097140c98484fe80930b5c111404785b2062a022cceb02c100b6187802c80830c4404b403f85f60b1a01dc53d08c500e6029815c806f044c020402da25e05148b5402b917a23444498841121d009624888c68047121c552401d806e012c01b8ee3017e4a7c01c8d8f01860094011801d1dad008e01d80391b1e102c772821321ba3b6200ec037004a00e46c780c31dc602fc0118ee50722007406440239dc600dc0838cf71dd20ee405f803b0072363c01580db04260df476c8385006a008c1b540259dc600dc34e8687004a3b941c8840b1dae3ba40838cf700be015a012c69d0072363c06d803f1a8a011476b837d0d4a1cd438080c31dc600941c983851dda3b6420c802d189a142422740258072363c06d803f1a8a011476b837d004a1a8401b8ee3017e00ac01a8047037a19fa023c0370046011a022cbbf1dc500fe01b803f014a011a01fc0630072363c06d86a10d2e1a7406180371dc602fc0158c6b042a00fc739804d1dda49bc72281db006a0e2c1c28ed71db2009419c802d078e199c2778e57030206ea01fc0391b1e036c34b80371dc602fc8cf8e570aba3bb41c081cf0ab2011a01dc03701f600e46c78dc50186011401d8ed7082600dc0248ed9020e33dc02f8067022200fa033cee91dca00e46c78c0d0d3a3b8c343838500af008c94840499b8a00e4022803b1dae0ce46c780c31dca104c01b81071dd233dc02483b9181a1c1460b404580763b5c01b84511dd2015c2148ed901f6041c6e28cf700be0ee401180452521015e01b804b1dd63ba401d8ed7082600dc01c8d8f020e33dc1dc805f018604ac22b927c8077102c01d8cf71dca104c01b80571dc6012c1c580391b1e036c0618c0d0d3a1a1c94d8ee91a8a33f4a0e4057806e0124025c0fb1b89012608880370072363c01fc127254e351201dc107006f012401d8ee508163b5c77180bb006e0dfc38f8eec806f00ec77280491c123b8c05d8391006a06f42058ed7004a00fc01b80391b1e035c015804b0de2015c1d7918b068e3b6419b928a80af00ec7728ee3072246c4024ce091dd201242618ee4809300fc2058ed71dd23b8c67b83b9021e1cc46a292b50d121bf48c587fb1db100fe0248e08806f02ac01b8cf6807300fc704803900933bac25f8ee8808f041c67b403f807e3b9401c8eeb097a) (ReplayFast.packedGroup 6 0x449de87a904de008c17185eb0a0a470c1f58f8d0f721d5c7ad84471eba17940358095156501ae00b93bd002217ac8e183eb00f6008c7c687b90eae3d747ad84470f6e407436e8017277a0aa400885db0bca01ac55a80958c020252035c5e50c2e3fbc7ec818f04ea16e412f9407008601aa057c0d300820c9a053c5050a1204b2008d42b0021025606983268087180408c4011855201ec30b81610bca3de47b580110b72097c13080b703c22a841fb84fb157e431c22480a70e75004600884cd1ed63de403d81610552005c2ed8043154225a42dd862b23c602ba021c011099a3dac03d8161002e176c021809512f615bc2dd8993008225044c2884724f102560218011099a3dec16a8f6b00f605841548017017621e435881950ae22fa43ac809503d6141436f86cb042202fc0398041024902fe67383b90afe13fc0e98dd71c7e05f469340439ef60b54008804313621f4c5c440438552176c36d90e680233dec16a8f6b1ef2179403d81610552005c2ed808515aa2c4405f939f08ee010c0088b8f0b7617b45ad80d3026e2ce42238174808728642778f3d03860d6c59c85ef008502fe03d8161017617fc3008011012a2d6a05dc5e905522fa43ac86e1068a1e7c5f080ca816f09842ff896915aa478c1f540af84de0fac0208abe812b184c2ed80838bde0fb45d0407b802e01b6077866106cd01ae44f8aa080574c541f540298316000200bc2a9002e00a42fc802b0c2e01ac2f28071000203ec0818bef262204dc1ef8433017d01ae0158017000b06840028ee680732eb42b04029805200e4224848f012901a616b81f0807301a402c802902ee0aa401580170bb600e44ad826105ae0bcc041833112661be437b86f50ed61d5c7c1936f0572262c0f385350a760c4c841403980d200a401582010fa62ad42f1803917dd01a60148177055200ac00b85db00d601b4100824b0ad601a404d85f707d501b64c380e712b501a60bb85db0402092c2b587d300d2026c55a86f907d61dac2ca94390a0a168a035c279002d01a6171824b066900f62ca943880730fe4081807a805700a4035802b0072122400b803d0ac205dc15480af00d200040368c9702123aaa057c2e3037901a62f28017007a185c014806b0056158412f83f702ee04c44b180f900d20bdc137859900ee136c2be8a9a80d30aa419886f70dba01a2035c03d002e013e2b084ab009d00f601481770552179403583f9015e0b5c01e80e300f502be1ed80591572112404ac5ef04fd01ae00b8279005200ac0bb801712c62ae417180bb04862e441374039812a0582015c177055208040738998805300e400b82a90bca00a412082550eda02dc2fd878f06264e540a980af005601ac2118c3f017d02de01480170eda00e415480b717de068420180bf9bee35ac75f40b7802e00a412a82410552176c66b809b016e1f4c0b4890c816f335c04d81691121026e2f681c08053005c012801700720aa42ed85fb005235f41898599015e026c0a980b7017e064c6bd40b78bca185c2bc806b06aa02dc00f4193849e092c2fd8313015e35f405f8525033e201c4488ec71d6e390427a844d08961ae20a9c5fb062602bc6be85e50552001493988930c6230d448b91e302a6243a04dc5fb062602bc9ca8d7d0bca026c0029273005618c461a81538af213a204dc1531cc500a66a08e630136399401481539cc2397c39b84c31bbd00a632792730051026e25f8ddf0e6e397a01cc0170552325c3a78025007235f46a0815902a6229c26e92e7060e234201cc0170e9e009492b92550552193c0c980391f6633d201cc74f004a192c32792570c2e0ac40d7809b0071064e3a780250c9e185c2f28433192e495c92a8d410052057e1f38c5c805317ec002829d114e23449cf8892804b1e3c6a0800e802f3de401280291132235c00b939d115a057c99f92290562470c0ee891d1fde478c48a415f804a00a400b8f7b02124cfc3308e00814f25a417182a90dba1d5c0538f5b017a0d142d9850517d22882073c2d701ca00f2014c017055200947bd82d50052039c100803d01ca267a073c025285625a456a87d315c5029e4b487091e8e50ac56a403d85e638aa012c2a9011e009424a80171f8900967bc8017004a0f8c3d485eb04de50ac466803d26f6479a012c01707c6029a00bc177002e0094053cf7911090096073802505ea066c260815e802f039c2f5802502ee0aa430b81930bca3dec17580291196121c0e48f5d1eb620844648447098614141fb860103c2040c00b80a718c907263c98f5317822342014cf7b020600a20c9c2f523e505c602c826e81cf05dca1580e6804b05dc01288990496248a073c899122a21e47bc88d6804b0c940bb82a90bb6039c24384c1033635cc2c1817102c20164012417193fa2342073c5eb06560c9415485db22ca1ee436e8757104214140738fef031e09ea073c5eb064a45943dc87571eb6111c7ae87bb20e605dc2f28f7b01ce0bac4668885119243dc7a3415f855217ac047815e82c305840e4907b04f2072c5b9416182e2058437286b10326283428291c3269a2dda0c9c17102c21ac428286e50fa614243b191c316e905860b882b316de0584154939f1412064c8f88c1b0dd21d5c7ae8b4d271e2dcc0cd84c10ea9064e154939f14120bd45b9938f165e2d345b685851eba)))) (q (q (q (ReplayFast.packedGroup 6 0x3742fd857d0bc601449b1874f030104b62cc80770c2e28bc0058a37145a250c5158449185a055412581770bf61e3c2be8a33046a18b40c3411985d602ee5f7811902620bcc05d801105e6016409d80dd95a22ab44b280dd0bc206540f640bb97de00fc02c8a33017628b42558a2f025a28da098c03f17de016409280bb116622e425588b5117a04b6616800a824b0044090c13f02750466079805902320bc4457801111a504664548017113503ce17982f702e100fea1283f905de03cc08c82eb007d046679d855308d903ce6be82eb0105039e6be89c88157004409d403f807e02aa06cc661001d020e04180bb8376230c1798a3c8107004412d892705f60bcc57340618496477c2b5858303d606440b28cf3234a47ec98b80610a2a0cbc1578332801b008c31d800d042a0462006c023001a18ec46d808305ce197c00e408395a64b1c50b40238b0616bc31d8023272a198412e40238046092c2c18a3305c60c0404194168047003431d866104ba007431b939505c628aa006c5830b5e036405d80e705d60034125856b0045039e090825c81b318ec08c82ed01e60b540fb90130602244a011c0e700462ad4246803280474f3c0208ac100460fac06c8aa681e70b54125858309d603cc2eb812505f6033a092c5a70b0604b208cc65f04b903ce30f82ed01da459c331825c801b046417681e903ce03cc0069013024a2292079c11903ce404c0928912801b079c80982d5024a22e428687a522ce33ec7a980f5001a03cc835412582320bb408c81e905aa092c2c18125142e48cc27541258b060bec092812d93ca3fda092c5a70be2459c67d80f5171a2dac2508bce823302ec0f481eb049615ac2c182eb04de3fd43bc8f5301ce208c0198ab5004600649ef40e78be217cc1f58041156902ee16a82eb010a0c0446d88cc816f307c04fd0850419026e0f5824b24f2161c0d486ea81171604966816e810723343bd8779203a3d4c4118ab5279e2b0455384770f2101fe3c7825c80d7010479e91c322061a02033c06b027501162fb865102764e4412a8d6502b100e69c782551aca3a6a008c011002e26a404182a9008a004400b803912c62aac171806709624e3c9e7826f04aa2b140f482430b26184c242839f0d6e39947388acf24aa495c316862f274a034c935808b00fd019e0088017008a00e45558ab91eba1e6c3ca879320e6407438780671e862b12033d195219631241ad8a9b07d613f42ca85f70a0a140c66c8ab08073004400b82a9008a176c04d8959007202142f1809f1a1a256c8768f5d09160fac3cd85950bee30a4033895680973364025409f92b212c49c793cf04de09544ae8249090a3a3404f8e6480730044022809b12b21614154851126be30b42aa877d12b60d143ab80bd088e00e204dc011002e0aa402285db05c6092c2b587d301360fac05d80b7156a2a9c7ae920326a902de00b8011008a0aa417185db049615ac04d83eb017617dc2ca9439016e1484291808a817717dc2ca824b271e4bfc13782ef0eb902de00880450bb6092c154856b01360fac2ca85f7287214140aa80b71546112408c40b78bb6092c154856b05c616149aa92050efa16cc8b840838022005c0ad8011002e3d640088017008a0aa431985db0106256c55c825d049615ac18b809b053d020e0088017008a0aa43198f5d08921e4c38790cd02c206248ca835b01063b240aa90c11535020e92a84dd263643e41508f3480d7001405d40458022005c0738595274a005c00880e70c2a01ac0f582a9273e020c2248f43088e049405b8255140a01144ff89f10ad6313c2c2935326a9049600885f70b2a049450287d3025a2802041c5e50022039c2fb85950106495426e812d1a3243e2096d25724aa04d4a1c408381ce020c00890fb047a0d0c01a4083802e004403582a9273e098430a85db18de3d0c09682551cc21b44041845e825b005c03582dd05523aa4764862f0bca039c8e181ad00aa1c7c75e41258a7e4c8a08cc11924aa495c3a7815e823339842018ebc81cf039c154806b273e004400b82dd04c2176c08c824b0ad61f4c04d81050db63d72082c5e516aa0414501411981ce04642f685ef16b904660738011002e01ac0f5861502323d744108b5d164e14142848f43099e162c5ab8b4f21ae3f641a2807308ee1c6a08cc2a900d60b7413085db0db504162bc808e81cf0aa4035939f002e00449c793cf096202ec2238005143627dc50585ed23c605d450989e9017f02545f740bb80723f0c30640959fb20d5c622871f1061023e18a85991afa0c0c08284e924d606bc5f8863080cf3e4c9b1806680d7004400b808f0bd217b42f7806b261a02542ca89aa812b4e944c6406b80d60c5404a84b102aa24cc4c580b78bca51ea04ad3910cae24e2047c08f0552176c96f408f85ae0aa413085db011e1b6c7ad408f8552004400b85db089201ac04786e10f3e20849b785050a2202147f781d326b2262c9c78938811f0b5c03dc2a904c2176c13b406b931a4e3c49d40118bb600442f582a900d6098416b82f5240e1b6413b406b802217ac03d861700d63de44ae8487011e179404a87b90c7a256204ac2a90bb61b743ab8f5b1a1a010c12f827680d700443d485eb002e4ef4137806b014e479a035c01700f600449de80230552176c035846515522fca035c01700f6) (ReplayFast.packedGroup 6 0x9845f3893d011e1c843be83d700624d841ad8f071359023e2f0841326b64c544d6406d802204ec66b841302aa092c0368b0f166e2b442f28351073e16145f381eb02ba048c98a8b8a80db004409d824b19ae104c0aa8617099a483c036857d012a1b940f5931710820b2c17782a513f24b3c2f28351011d0256266824b19ae2ab416581e901ba2772047c5fb030101b654e8af103d60b2a034c01102760bac988897700de2c3c1ef82e3032a39b47fe8e428077012c008813b000e00540238cd707da120c8658477079e1cf47a8817902ee05ec3b5802102424e5c01d93bd023900ee66b876b272e1c8c23b839b0c260b5c03480eb0b0a00cc01d4069966e037c4c04047802204ec20985e3030a011c865839b08ee15a439e8d970e321b2c3b585870b0a0ef408e834505ae1c9c4c04047830a178c2bc8011027605548668bef00aa25dc54e80690136048402389ea80ab01545f7406992ee2a7413080b680ab0d5c7c98091012a032c324404b8016012c0038449002a120c02a90cb08ee392202aca490892005424184130e5601bc527809902aa0154177864f1d2a095481783170eda03ca02ac06f00d222c40bb80551c1e1db473b4069928a15ac39483df147e28ac08f8cb103d60b0a02ac2f305ee28ac9ca89c08097015405f90cd0cc217dc2ca85e326c6104c0254055800e005402a8a7f001629e422485ef010a15f424184130c2e092c0aa80690efa19dc3ab919506b601b405285250c0a02f479a8f331d2e1754152864b248e191c12a8351030101b627e90f926760e4c0cb931080d302141258cd726aa295202ac3af000e005402a800b0bde11246158c2d0fc21e4c387919506ee0ce403483630e1a1c048c540698bb24cbc4a340558016001c00a8a8b129e15c4209848307da133422485d90afa184c52c839f10d62a040348f85139217dc8e18f3d0372015486e8faf067e0f2a034c4490bde1cb43cd8d3d0839005600b801500ca29ac0058a6f185a294a032c01702c100f6365876b214a14eca0b40378f1e071200ac015006e00f403282610bc615e400b806913362c1409d813d016e283448381ad011d01a600b8b8480cb178c00b93ef207a2e142f1936304c215e400b8617133604ec05b809b120e283418b85990bf60c0c0d68d71030100f600580378af20b142248011002a178c2bc8017006e252c53a8a6f049617ec7ec8505007a1be43cd820d017a22dc152831506ae3e4c9188cee807b15ac3b5935514a500de00880150af2005c3308f0d05aa290c53785fb006e1414285803d14d900de00b8011129629bc0f580370eae092c2f1857908263f2c6a985ad0ef602dc7c188b704a62714023cf0b011d00de12586c90efa1f3ca248d52802b00540c28011002e28c200ac017030a2b1a003c0070c7650aa003c015091a002c2248007281e01b2003c0150016123422485f320f6019403483ed006e001c20e90c706b61cfc02387bc80d3005c53740658b5a17640428a3305ea07ac3208f8928c9001e209889f002a41ec00585f3091a510401b800702ee443c37387b9128628cc3ab8d231f96029c13740378e1e1cbc3c987bd006e3f2a003c3ed089217cc2469195083e10841ad80470c821ef43dd87b90ce61b2c3ab8fcb0c12001c265404785ea073401b81d51a4100de17a80470399001e15682ab06f618440bd8b9906460cb432087b900ca1a840648037018a1ce4003878a80cb19fc607802104161fb2019c3d907ae038495b40158be612343088017002a0acc16b826105ea045c90393b90c824c043b586f30f6e3e0c15d84e71c660214271853b00ca07cc2f08bb507de0fb41f887f70cce19a4355899901d205dc2ad8069049e093415386790a26167200ac48d002a04c41758f0d0a9a158c01983ed218e1cfc41b87bc80670bac31d8413002e00cc4cc82e3272a1b4409640338be6123400b8033272a1b42098c5f3091a005c5ff895d0aee2b141258032802b104c00a889e8233099408c412d802e3f6c963895e8233098ca26410b91fa004445a40f39862491c51a406d801a021202dca2f00222aea00bc01700b601b205dc6150b0a07ac0df408396d20044534405b9e86005a02cc66d00223592027ca5100222ca200bc1a7002d011e0538a32807f2a744ec8b1e802f020c01f8059002e0f7c33090cd1df605dc18c8e29257244aca28852f001e3cbc8e180a5100e02aa00bc3df00b2020c01f80170276004452c894f146e29240bb8047139235f49ee831300b629949368224802f0164041804f01e6005c51680bb145503ce54e8aad017715a4166811c809f020c027856b049602dc10682610df2002c3b593511fea4d542d1810b26f6295a027c3df010600fc0bb804f17de2b64084805a809f021405d800b128e30b402789488177021466b801117ce178449e80bb0a0a470c4d240bb9302021466b93610efa1c242f283f9000a137a041c03f024a016445987cd0f96220c45788bd03d60b6430a858504963fd42b5877b0f0a3e0c36393cb0df6447c15c820f07320e741d0833304d2099c9c28c3280a3231c47788db111100fe08c8083007e12ac08c845500a2048400b88bd115e22d445988830b0a0bc46168ff5159622e43be81730af2178c7858fe70f4622ea028c03f017612ac08c82ef0c2e0bcc07980770b3204b4008813b153a)) (q (ReplayFast.packedGroup 6 0x122c54e87610055050e62d83a50286033c062828f1189050e1d58215014202340968d5c804747b4011408394ea020c087c01b002d020e04182e51702267c1258b85025a068c12e8b7b03ee404c67d402d847a00b2084c01b003900b620581430212114c1a182b1020e31d40bf923f025a33a400e802d02a212cc3fe8f0506363b32016c1551e8643ec0168cc3021d054602e815e828704240bf81510286006c32693a68287005c0bf81431fa504fe09f81b4821f01e403080ab014e327403a40018002043a063c001018d035e00080d681ab000406a40c1800203020b7c001067905a6000829482cb000430e4161800240c20afc00112cd0576000887a82b700043a840a38002028a0acc0011311055e000875a82a700049f041498002195209fc001216504f6000906e826f0004850413580021f92098c0010fc504b600086628257000440641258002283a091c001143d048600089cc8237000447f41178002281a085c001155d04160008b2a8207000447940fd8002297207cc001115503ce00089b881d3000449240e780022af2070c0011055037e000882881bb000448440d980022b22069c00116a103360008b788197000454440c9800224a2062c00111a902fe000891a817b000451340bb80022cfa05cc001124102de00089fa8163000451440af80022d82056c00115d102ae0008b64814f00045a240a58002288a04fc0011695026e0008b20813300045d44095800226f2047c00115c102160008b32810700045c3407980022dfa03ac001173901c600082ec80db0004548406b80022302034c00114e5019e000895280cb0004579406180022c6a02dc00113d901660008b0680af0004526405580022a7a029c00112f1013e000893e809700044ce404780022642022c0011305010e0008896807b00044d7403b800226d201cc00116e100c60008912805f000450b402380022b4a00fc0ad18ed004e0fd801307520eac00f401b8002197a00cc47927fa1eb43b587230ace12147e38f570b6a1f6a00bc00100a500460bb8832801b0e6406640078002197c02b400584aa006a000c001001a04ec008894e8003001c00c800d002e0014008802f133625dc23b83df004601c444a800102ee0ad2017c57d000e006498890c105d600ea011c00d002e266c0038019096200e42428980800b003400380190bca001487a8947068a1614011800b06ae15540424023801a001c00c89470b0a005c4a584850bca001487a8345128a0f7c23b8f25001612c40008555020606ca003c007001a008a00cc007001a0064011c98f0022252200cc00d004600bc2438031007a002c16b86e7112a06ac49e8f7b0bca18040578019027500f630b80110bd617947bd80430c020b5412f86e7233a220c49580af0032253a018c00d1ef225940088942805f003400b899b0022252a014c24f0065008e0068955002226ea006c007001a008c0418f7b0052092c00c866101b20424860802e805302ac5454023800e008c0148031008a15f498882eb007a00ee01d8070808b0fdc2f28045060e00f400290f5021203ec5f78f0d0b8a15149c982030001011618383df007a00141258c5d146a1d3c2588001248e040c058403d8276004451b403b802e185c25880010c9614a2018c023000e00a42fc856107ee179430b8ee7218202e45f683df0962000414383e506260a340ab80ff195209543f4402984f2016a011c007004600c400b80290216027c16c81eb0ede307c1308a60806307ac0278029000a092c2b5803100aa00ec26682cb002e0194530403b94c600445ac4031805215ac027858504960b640f586150bca01cc1ef83991e9202ec3bd877905e23d949b284cd18b204140358254805304ec0088a648047008c008856104be0fdc16c81eb0566179400b8617006200ec000847101c61ecc07c8075057e1bb47b9873f0de600f4002824b005243d41ef81031cda4cec03c403d802e185c53788bd14b205dc17989a71e820cc44e48a49054a1664189857d0ba500ee0188023002201c445e811b02ee21a407340318046004400b84b1271e095402c803114de29644e4848505e20c5473d4031896217e41fb80051e89008e2b0825f0bf20fdc09d80b7000a04842588067087e4bfc0a48044801b003431d8f790cc204ec8608011013228dc1678a58801b0034011863b006204947bc88ae8063160c4f280c2801b001c9de8583002e00340118a31049600c41cd941708ee03f2018d3bd0c763dac515402380620b6417a8061004500c60f5858305b249d40b286c50a0a00c2006c58305c600ec0f5927505ea059498b86c50a0a00c4006403ba77a004431d85e51ef6198455d80192182433430080d3026d00c60d88fee802b09540954007800e0054018942b008e432c337873d0ed600ec0428b9504963fd49cb8d530b02286428291c3171d00ee0038015008e432c7af87470e7a00c423b804b0906184c266803b136e415407589848077005430990cb07da1cf4365942b05c64c6401e803b272a289201ec2e3049600f2023c007009600c40088f6b163d00ee4db8ae3172a098437281eb0d6213342f08a250a0a470c5cf85f526b61a0c36486e90db242948f8832117d100c60038015009600ec0238069002204ec66b841302aa0fb4241861300da02144bb898112ca17941a8839f0b0a) (ReplayFast.packedGroup 6 0x2642518075195e01e203ac07501ea0082068c02500eb029c01080e3015601d40688079092e0e7c916873b0eae032c06dcf5d02750346077802080eb034405280a700ea02ac05c84a50042061c25d801b1e36143c98a837281a3023c05c80a70156129401080e302ee057c7d44021825a008404c878f027d01f68b38006804302ac2f980a7094600842c7864501a2029403a807d23f1034610a863b000d008631d82f5004101f61cc839f00c23e8403c407581560d6c1af8f3d00e901560948d490f4500b606480a5011e029c03c808d00a900860849167011d007e07d801f1c2e0ca43a78eb8803f007c16a82271c2e1cdc77d401f801e046467c820701a20b541138e17005a3bfc088817d003e3c140108147028236546e6841701b631cc7e88c9a8043353403e87c107aa086477d8ef1070a3eca00fc11119f200840168eff001e05140a7814b1b9a10d46a68d071b2a1f0406d82470432007c1ba8fb282330b5411381071c2d03460688eb8805b325c096802d03fa005a056c16104de0be4056410981320be405240c7818e0b5c00c40c981ba0322075c05d003903760c3812d027d018e02e9468809b040c25d804d023624043078567111e408447b911300e60f7c23e8cb701d604ba026c10302120134031806b0bb603a2031c04d0b4e040c2ee85df00c622dc46187a11161018e2b38063201a242c48a81671fb21dec69640638ace1eec3db876b02ce2b5c8f68902809b040c0bf806311ca242c41187b720be013445b4063826e122c2c281350262032406e88230be60fb41cf87bb0f6e0de439183d907ae018c1ae806b003633343c48261023105fe0818109a2260f7c245801b1e59040e081810911de062c473817f11ea062425d8b5f222611f446c417f831623bc096817f2069062e477810900a2040c0c5818f0956444c6cc88d9114211f443e418f8206014447788f511e22df411588ea83170144012818991de042408188e908f24ff43d28f5311ea2f04478417f91e2040c02e818b11cd0426084810280a3014447a810300ba231c0bf88e711e206244508d7d096a062e4598f5d04121e54475905f1f9a3d8c46c418991ce040c45982f1029905fe463817f00a223d417888a1030f04b43c7417f80a223d446388b30206177c130818702fe23a20c3c1030956444c94988d901c611f487e417f820609842ef847910e22222084c5df1165028602e80a1045d00de02f817700be05fc01b801300ba061c0848495031201c4890830b12ed062602f817f092a061c02e803700260bec0c483310212459415487b720be01c47b191211289062602f817f05f6017437a86f320be3d4c24a8f8a830f0fe401b417f80be00dc009817700ba05fc08480f500e105fe94984bb23aa261418e897a806f017c02e8177006e11e4244817e806f017c01b805d0106061c3db905f133214344a54187818626620c2c7b10f7e3e2a01bc05f006e01740c0c48908f205dc0bfc0a10e921322054c7410f6209f202fc8950302221c054888b02fe226401b805f111105ee0bd84c8830302a4445817f113200dc02e86d6815302a48a68573110e05fc44c861907ee179c1ab847113e902a6449818102fe226401b87c50f86017423c86290f5a1eac3d287af0f621c8c3b587571ebe19cc37d8889073e12148fb858526aa02a423085ab0b624e5c127878d006506060bf8899006e0174444848508f20e7c0c08885030a47dc31485b50f4a3d7c23082b7057a224a0c2c567112506060c08b7d229906060bf8899006e11e4444848502ce1d24264817f1132222401b847900ba47dc2dc8883064614020bfc89302fe1244444417f8b06159c02e9285112900de009803682e70bc48984013802605560968016802703d41848012806f04b401b405d80ba057c17282e705aa002c4a5847902e6220c244817702fe25540aa894e82ff220c0bf892b025a44b20bfc2f728be1db464b8309199d05d623e815682e7057c16a904280bb057c16a805c82cf11e480e905f28a6059a0b8c5f5063d055624a8d28822b0ed43db82df230a421c7c540f183de0bfc2c8863e8143407482f827c81030b84040405585fa03946a690e11b9900ae562826114dd0096012878f022a4b1a012c12d0612455c8aa89f3005610ac07f80f101ea0954050813f038a009423c8e2f12c23c0a015c67d22a900160968004802b04b400a40199536015400c8aa1153a17ac2eb815500562a5a0aaca9d02e2231454993cf00e601542eb8019154217ac2c18567094605520b8c0191542015454e85eb1526175c2c185670952055666192228057121c23c8bd680332a7400c82a91455006600c8073153a112402a85ef0bae18243ca905f005505463c7826e805720bc4ab401980562a5c02a8019118a12240bb847912ae15d4173871c8057006454d802b2589006600c8f43152d050e23c83ed02ce1cec33b81a5232a312469d401980aa2a742eb8a9b152600644728072803301542eb938f003209ba015c3a50aa605440a1811d00562a4a0a8c5530056231a0a1c3a502860554549402b82a200aa0aacc5b0286042c23e81711546055478e8449155905c62a98151825a4eb20a1c3ab042a028462d802b011a124c2558d588057316c1d283ab0056039c03988c908fa01dc08e808d0142355a015c3a507520e5c0a1826f023a))) (q (q (ReplayFast.packedGroup 6 0x1749e2800b0b56177c8fb8a428017018c3d6876b0ace01bc9aa4009801a002c010802b003e002405a82fb003e017424a8bce8013002401382fb00550026004802b004f002c010c0211fe20952010c63b0036073a004c00b0042060c2408f770f6e417c004801e8043007c0138f770f6e417c010801f238a055a004c00900c5009e088800b16fa025a005c01905ea007c00c8027022a002c02b9164804f01b40398019003e121c2488495005601d45768589004e07fc4b740758032007c0208af113c634744d08a3e80db123400f8019022a17cc32080578f6e2cd44a2401f8c76001c31d801b003e00ac01fcff1002d007e31d800d003605dc17d80c30f7e1bec01f801900de01d4182801f066500fe0bb863b00ae0acc1f1803e8087017403682e3012900ee039848d09162bd200ac04300560034012812d002a042c3c7803b04dd0056002812d004a159c02e80150f621bec0bb897302a100ee16685330a6214d4124808d227a1b4c01d4001825a00943c78000800b061c002400f802e092c12e8025001e0c1413591671fe203d407f874f005601e47de829b045a12e42e64079853208b45a140318032085c4f1402b801a00c4015802500f2230c8e287ab0eae177c493812d267e4dbc48e8cfb02c501e6018805d0ace033c2f580091772040a015c02b008600c445791c50f5a1dac2b3824b26aa040a035c7c1288500ce0bc803280c30acc087404d825a01fa021c2b302a900c606480e90bd601340308079277e03e467d80bf008601ac15491e3006101e606480e90bd601ec0308ff705ea0312030c06b00c203e4064807901d10186035804300c2031467d80bf0f7641cc02680e927ca00c65be803080f7500406440798f52010a026c0dd009a0032030c7b71f0601ac06484e70055017e0fe802500c2017c0b44061804a02c402f8025000d017e012805d001a159c2c1801b04ba24ac0e3893280b702f409281170e56016a028c567090a40ca01dc49307b100d610a818c8057017c021402180ba2eba00ac05d24ed004e2449054801b003401a80150302004a00ac015004200ac016c4b102a500ae00a802103fa043a010c01308aa10e4006801308f2005401a80a91ed2008417780a112460c24189824480430034009818b0462248c2fc80a91ed222f401288d124f2229c0968652802b00540128020802b004c22a8021013a04ec01580150892004c00683ed0bae11e402e894d0a66087200ac12d0f1e0052015c013001a2ae40a18aaa8043006c0098455046e003423c87c68027004c01093cf005604b49ec402b805600b401d806115c60034028804880c300348bd82fb02ee12540c286fb06620146154813a807700348bd8a8b146e2f4c0db87a5011e01ea016c12d02760acc1ed802b001a021c03c402b801a22f402e802b124600b41598b7d07b604ec487856d28024a12016c00d11a2094408a849100a100ae00688bd095635f40129113114e23440b988e08043004c006860100ba00b4562802b00422e0418a84b1029100ae4828013005a2b14006805d14de00ac2ef803b0f4a3dcc60f8998805b00345be81fd027604b45b68a6f24722dd467d81c4804300843d28f5301e2282c0208b7516322cc2009c013169e003402e80210f561d5c016403b82260032016c0db14dd0086006909b24122db40108b0280270034016805d007623ec0098fa100e611f48b087af0ce6233c593401381c600ec47d800d01ea2ae4099801316cd00ee07783f9001a3e8456d801b07be43fc039402d805a3d0c00693f90276002401d8f5d001a2a2c5248bcd14b100b60098089005a2b8c49182f3001a017400489b700c21e947b9911f01c62ada016c00d005a23441a488bc805b003402e84a720c61edc82f909b011e00b47d0802101c60674567408f801a01747b1813a805b00341288a9b166a00b2044c0f5156d021e139802c80f729240108a7880f303d48b3816280c300343128cc9004225d201dc00d0f2a417c01d90c5163900ee3c98f530f2a417c006900d218a2bba01ac05d001900b601b800c804300847c98fd903be074c016852d0bfe0cfc048402d9f263f640ef819906ae00341ca8393079a041c080810d11460ba4591402187ee179c2bd8f931fb20d5c23481df072a00d404383d10a920e9c1d18088801b00b405c80ab011e003403c803b013200840529077014d008618980208077003403c80ab011e00b405c803b0dcd00b6010831500420c44003402181a200b409d80ab011e0184010812d01664ec404c91650f721b7403d80ca81a302ac01d808e805b02ac04780b905e604b4055800d0042034404c85f90ca600b2068c00d00f202ac04780b901ca1b9c00f8dcc80770b6401d40b38156023c01082f505e202649c780a48157009406580b301c602ac05c81770132006c17d803b05c6007407f914a8167009403e40ab83fa008203ad167027d01860068079090a029a006c00d00ea02e424980a6801b01d405c80ab0132029c00680e301960bec89387b71f0645a4059400d8042029c0558075017203448ea80610132459c00680a481a302ac04c80750172023c065817707c604ea059c0f5011d02ae053802109560ff405590cf00c102ae03a80b902ee008425583fd075e0f7c71280b31ab20234052812d219101d69e780218042038c05580a701a2) (ReplayFast.packedGroup 5 0x189c15c4005800a002c00d803e800b0024005816f000a044405880b70242017c00c812b05ae09840568011022e4f3c092900f093a049c3dd87b70f7e1c8c3b58f830df60ae429a9355047e00a2008c0192806013a005c12d138e04b4002802d1e86002401280030f1e02dc06b8117024601540b885051fb200ba002c005005a0042002c0110016002401280031e86004c004804d000a4c3403340138216039c1f580d50bea0c7c01181288017002c008c2150012001a005c31501810026008800b002600647f880088033017c1374013803600d2008c06100170094004c071025a03aa001c015000600441ef8019095e002400f805a8013000c00883df003212bc004800b090215a41788012803f000c00883df003e0064257800b0902044403b8021000615a49b08505238612bc08f804b008e327401e4021842a15a43bd8779203a1c5c7f0875301ee0d6c79e8021015e034c6a3806a8043432c29380cc803f00642578569020a042c04290cb0e7a1d041e7876b1ed24e5c05b80fd003e14ec2c08e3301760c9419d401f9fea011200cc3151e7635f432b857f003202ec7a1810b016e07bc30a85690016059404540198cae006407383eb1e86327406c40198732195c2b48019022e02bc2678e5a8033195c2458cb71dee00640918f43193a049200cc615073215a40f7821f0a861c5407b40139cb632f464a864f196d0026004811c802300b400a400b87320e6c042400981c2037c06c80d508ee05b2001c0090016026c00680250022019400984af00b2031c00c801f0482014c038815903d6000c165401f8016002404d800d004a031c1ef807100de39b2009c00b0012026c006812d01250046004800b002a026a005c01f0032004c07a91670016002452785df13de25ec00880208027002c00480a300250086013802a8027002c00480210f5e19cc5848027002600aa013c00b0012007c00c8ff102d10086005800900ba04e4314401f8016002458f801f0056293c1548048803f002c0048b1f003e0bc40108073029a293a010c00900162bd400f8021279e2c22010c00b00ba00241788b1f0bae04e49c3401f801600244f7800b00122c7c188801f00e6008458480ef25522bd401d8fb7149e0e5c2af8553162e3d741ee879a8043002c0048b1f003e01cc2eb834115e9007e0058009163e175c0208b1703fe2bd42f68b0902d602044bd400b801a0054012800b030e00c2005cf430016008403187af0ce61e947b98f5f0f561b743d6876b0e46044401280190b0a159c02e801f0fde49e413089e702b601441cf8485228605ec0194021804a00642ef801f938205d41a9400b8ace)) (q (ReplayFast.packedGroup 3 0xaa42ed8cfb0e86142c01e400380120554002863b0036001ca2d800280130004002803700ba18ec00d8002800b000400a810f00020094002805d0036000c01b4005804a006c04a80430007003c00e40018012000c00080048007000c002c01b002e00240094003800a002401280031e86002c1cb815d073e02440348039241e012a002c005001200640088001013d004600480fd072e3d8431d813d0022004c0854019800a0e5c7b08009073e007c041813d0031007e0048005072e3d841cf80690a6600942fb80d917ce049409692dc803300241cb8f6100d218ec00880d9002703b403e40118a72150413082d705ea) (ReplayFast.packedGroup 0 0x34001800902aa0004015800505f6019c09680f3027e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28782 : (runProg 6 (evenMask 217) (s28782,get4 s28782 0) p28782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h74 h78 h86 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s28782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4184 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5279,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z6218 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7443 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z251,(R Z4904 u86 86),Z251,Z251⟩,⟨(R u91 Z1370 91),(R (R Z5408 u90 90) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2401,(R Z6545 u40 40),Z2401,Z2401⟩,⟨Z3357,(R Z7661 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5028,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1569,Z5679,Z1569,Z1569⟩,⟨Z2663,(R (R Z6880 u64 64) u110 110),Z2663,Z2663⟩,⟨Z3633,(R Z7792 u110 110),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R (R Z5145 u86 86) u103 103) u124 124),Z811,Z811⟩,⟨(R u4 Z1838 4),(R Z5834 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z7200,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4401,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1146,(R (R Z5307 u120 120) u124 124),Z1146,Z1146⟩,⟨Z2213,(R Z6334 u110 110),Z2213,Z2213⟩,⟨Z3175,(R Z7474 u40 40),Z3175,Z3175⟩⟩,⟨⟨(R Z333 u103 103),(R Z4926 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u91 Z1392 91),Z5531,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2417,Z6618,Z2417,Z2417⟩,⟨Z3427,Z7685,Z3427,Z3427⟩⟩,⟨⟨Z713,(R Z5052 u120 120),Z713,Z713⟩,⟨(R u32 Z1611 32),Z5707,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2695,Z6934,Z2695,Z2695⟩,⟨Z3683,(R Z7835 u40 40),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R Z5178 u86 86),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R u53 Z1887 53),(R Z5866 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7285,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4512,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,(R Z5354 u90 90),Z1182,Z1182⟩,⟨Z2239,Z6409,Z2239,Z2239⟩,⟨(R Z3234 u64 64),Z7520,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4950 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1473,Z5560,Z1473,Z1473⟩,⟨(R u48 Z2461 48),(R Z6674 u110 110),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,(R Z7720 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z733,(R Z5072 u86 86),Z733,Z733⟩,⟨(R u65 Z1700 65),(R Z5746 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R Z6986 u40 40),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3741⟩,⟨⟨(R u4 Z976 4),(R Z5196 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨(R u121 Z2933 121),(R Z7342 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4640 u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1242 57),(R Z5382 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,Z6486,Z2319,Z2319⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7638,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4998 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,(R Z5582 u120 120),Z1509,Z1509⟩,⟨Z2582,Z6791,Z2582,Z2582⟩,⟨Z3570,(R Z7757 u40 40),Z3570,Z3570⟩⟩,⟨⟨Z750,(R Z5110 u86 86),Z750,Z750⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z7031 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3787⟩,⟨⟨(R u68 Z1013 68),Z5234,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6070,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2955 57),Z7424,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4220,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1093,Z5286,Z1093,Z1093⟩,⟨(R u106 Z2176 106),(R Z6278 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3075 u64 64),(R Z7452 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z4910 u86 86) u103 103),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u91 Z1375 91),(R (R Z5413 u90 90) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2405 48),(R Z6554 u110 110),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7673 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z5034,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u91 Z1592 91),Z5686,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2668,Z6905,Z2668,Z2668⟩,⟨Z3641,(R Z7806 u40 40),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),(R Z5159 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5853 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),Z7235,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4413,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,Z5312,Z1158,Z1158⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R Z3182 u64 64),(R (R Z7478 u40 40) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4934 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1407 32),(R Z5537 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2421,Z6634,Z2421,Z2421⟩,⟨Z3443,Z7692,Z3443,Z3443⟩⟩,⟨⟨Z717,Z5056,Z717,Z717⟩,⟨(R u32 Z1618 32),(R (R Z5722 u103 103) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2715 u120 120),(R Z6942 u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3716,(R (R (R Z7839 u40 40) u64 64) u110 110),Z3716,Z3716⟩⟩,⟨⟨(R Z941 u27 27),(R Z5182 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1914 117),(R Z5871 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2916 57),Z7295,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4536 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1191 32),(R (R Z5359 u90 90) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u48 Z2248 48),Z6430,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3244,(R Z7540 u40 40),Z3244,Z3244⟩⟩,⟨⟨(R Z514 u27 27),Z4970,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,Z5564,Z1485,Z1485⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R Z6698 u64 64) u110 110),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3530,(R Z7726 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z737,(R (R Z5079 u86 86) u90 90),Z737,Z737⟩,⟨Z1735,(R (R Z5750 u103 103) u124 124),Z1735,Z1735⟩,⟨(R u117 Z2739 117),Z7004,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3759⟩,⟨⟨(R u4 Z984 4),(R (R Z5204 u90 90) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R u121 Z2938 121),Z7365,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4683 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1254 57),(R Z5389 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,Z6493,Z2334,Z2334⟩,⟨Z3321,(R Z7642 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z621 u14 14),(R Z5004 u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1518,Z5586,Z1518,Z1518⟩,⟨Z2608,(R Z6805 u64 64),Z2608,Z2608⟩,⟨Z3593,(R (R Z7765 u64 64) u110 110),Z3593,Z3593⟩⟩,⟨⟨Z754,(R Z5114 u86 86),Z754,Z754⟩,⟨Z1805,(R Z5815 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2756 53),Z7173,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3799⟩,⟨⟨(R u53 Z1027 53),(R Z5254 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6082,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z2999,Z7429,Z2999,Z2999⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4268 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5298,Z1101,Z1101⟩,⟨(R (R u106 Z2183 106) u110 110),Z6306,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7457 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z303,(R Z4916 u86 86),Z303,Z303⟩,⟨(R u91 Z1381 91),(R Z5417 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2409 48),(R Z6568 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3382,(R (R Z7677 u40 40) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z5044 u124 124),Z705,Z705⟩,⟨(R u91 Z1596 91),Z5697,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2677,Z6914,Z2677,Z2677⟩,⟨Z3649,(R Z7820 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z869,(R Z5163 u86 86),Z869,Z869⟩,⟨(R u68 Z1862 68),(R (R Z5857 u120 120) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R Z7259 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4472 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R Z5332 u90 90),Z1165,Z1165⟩,⟨Z2225,Z6362,Z2225,Z2225⟩,⟨(R Z3205 u110 110),(R Z7487 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4940 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R Z5541 u103 103),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2446,(R Z6653 u40 40),Z2446,Z2446⟩,⟨Z3465,(R Z7699 u40 40),Z3465,Z3465⟩⟩,⟨⟨Z721,(R (R Z5062 u86 86) u103 103),Z721,Z721⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5728 u103 103) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6958 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,(R Z7843 u110 110),Z3725,Z3725⟩⟩,⟨⟨(R u91 Z952 91),(R Z5186 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1929,Z5966,Z1929,Z1929⟩,⟨(R u57 Z2921 57),Z7302,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4552 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1205,(R (R Z5364 u90 90) u103 103),Z1205,Z1205⟩,⟨(R u106 Z2270 106),Z6450,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3258,Z7576,Z3258,Z3258⟩⟩,⟨⟨(R Z519 u27 27),(R Z4975 u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1498,(R Z5574 u124 124),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6708 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3540,(R Z7737 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z741,(R (R (R Z5085 u86 86) u90 90) u124 124),Z741,Z741⟩,⟨(R u106 Z1743 106),Z5794,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2743 117),(R Z7015 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩,⟨⟨(R u4 Z990 4),(R Z5224 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1975 u110 110),Z6042,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2944 121),(R (R Z7387 u40 40) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4704,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1299,(R (R Z5394 u90 90) u124 124),Z1299,Z1299⟩,⟨(R Z2345 u110 110),Z6514,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3331,Z7649,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5009 u103 103) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1555 32),(R (R Z5660 u103 103) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2623,(R Z6828 u64 64),Z2623,Z2623⟩,⟨Z3613,(R Z7781 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z758,(R Z5132 u86 86),Z758,Z758⟩,⟨(R Z1816 u103 103),Z5826,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2760 53),Z7185,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3805⟩,⟨⟨(R u53 Z1039 53),(R Z5259 u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2099 57),(R Z6100 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3010 57),(R Z7433 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4144 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z5302,Z1134,Z1134⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7462 u40 40),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z328,(R Z4920 u86 86),Z328,Z328⟩,⟨(R u91 Z1388 91),Z5527,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2413,Z6602,Z2413,Z2413⟩,⟨Z3388,(R Z7681 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z709,(R Z5048 u124 124),Z709,Z709⟩,⟨(R Z1603 u96 96),(R (R Z5702 u120 120) u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2683,(R Z6926 u40 40),Z2683,Z2683⟩,⟨Z3675,(R Z7827 u110 110),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R (R Z5168 u86 86) u120 120),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u53 Z1874 53),(R Z5861 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),(R Z7272 u40 40),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4496,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1178,(R (R Z5337 u90 90) u124 124),Z1178,Z1178⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨(R Z3209 u110 110),(R Z7511 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4946 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1469,(R Z5555 u120 120),Z1469,Z1469⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6662 u40 40),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3498,(R Z7704 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z725,(R Z5068 u86 86),Z725,Z725⟩,⟨(R u1 Z1663 1),(R Z5742 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z6973,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,(R (R Z7850 u64 64) u110 110),Z3735,Z3735⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z5190 u86 86) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1942,Z5982,Z1942,Z1942⟩,⟨(R u57 Z2928 57),(R Z7306 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3883⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4612 u124 124),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z5369 u90 90) u103 103) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2302,(R Z6469 u40 40),Z2302,Z2302⟩,⟨Z3263,(R Z7604 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z554 4),(R Z4991 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1502 32),(R Z5578 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6725 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R Z7753 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z746,(R (R Z5104 u86 86) u103 103),Z746,Z746⟩,⟨(R Z1761 u66 66),(R Z5804 u124 124),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u117 Z2748 117),(R Z7024 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩,⟨⟨(R u68 Z1006 68),Z5230,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2001 u40 40),Z6058,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2948 57),Z7409,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4092⟩⟩,⟨⟨⟨Z225,(R Z4724 u124 124),Z225,Z225⟩,⟨(R Z1313 u10 10),(R (R Z5404 u90 90) u120 120),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u48 Z2351 48),Z6533,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7656 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R Z651 u73 73),Z5023,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u32 Z1562 32),Z5674,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,(R Z6855 u64 64),Z2649,Z2649⟩,⟨Z3617,(R Z7785 u40 40),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5136 u86 86),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1827 4),Z5830,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z7193,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3826⟩,⟨⟨(R u117 Z1065 117),(R (R Z5265 u103 103) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6194,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3037 121),Z7439,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4160 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4188 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1087,Z5280,Z1087,Z1087⟩,⟨(R u106 Z2164 106),Z6226,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3072,Z7444,Z3072,Z3072⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4905 u86 86) u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1372 91),(R (R Z5409 u90 90) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u48 Z2402 48),(R Z6546 u40 40),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,(R Z7666 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z5030,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1573,(R Z5683 u120 120),Z1573,Z1573⟩,⟨Z2665,(R Z6882 u64 64),Z2665,Z2665⟩,⟨Z3635,(R (R Z7793 u64 64) u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5146 u86 86) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z5835 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z7201 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4403,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,(R Z5308 u120 120),Z1151,Z1151⟩,⟨Z2215,Z6342,Z2215,Z2215⟩,⟨(R Z3179 u64 64),(R (R Z7475 u40 40) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z334,Z4928,Z334,Z334⟩,⟨(R u91 Z1393 91),(R Z5533 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z6622,Z2418,Z2418⟩,⟨Z3428,(R Z7686 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z714,(R Z5053 u120 120),Z714,Z714⟩,⟨(R u32 Z1612 32),(R Z5717 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2696,Z6937,Z2696,Z2696⟩,⟨Z3684,(R (R Z7836 u40 40) u64 64),Z3684,Z3684⟩⟩,⟨⟨Z917,(R (R Z5179 u86 86) u120 120),Z917,Z917⟩,⟨(R u117 Z1903 117),(R Z5867 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7287 u110 110),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4520 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1184 32),(R Z5355 u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,⟨(R Z3235 u64 64),(R Z7525 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4951 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1474,Z5561,Z1474,Z1474⟩,⟨(R u48 Z2467 48),Z6682,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,(R Z7721 u40 40),Z3506,Z3506⟩⟩,⟨⟨Z734,(R (R Z5074 u86 86) u90 90),Z734,Z734⟩,⟨Z1706,(R (R (R Z5747 u103 103) u120 120) u124 124),Z1706,Z1706⟩,⟨(R u53 Z2736 53),(R Z6991 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3745⟩,⟨⟨(R u4 Z978 4),(R (R Z5197 u90 90) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,(R Z6006 u40 40),Z1954,Z1954⟩,⟨(R u121 Z2934 121),(R Z7347 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4049 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4644,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),(R Z5384 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2320,(R Z6489 u64 64),Z2320,Z2320⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7639 u110 110),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z599,(R Z4999 u124 124),Z599,Z599⟩,⟨(R u32 Z1511 32),(R Z5583 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2585,(R Z6792 u64 64),Z2585,Z2585⟩,⟨Z3586,(R (R Z7758 u40 40) u64 64),Z3586,Z3586⟩⟩,⟨⟨Z751,(R (R Z5111 u86 86) u120 120),Z751,Z751⟩,⟨Z1788,(R (R Z5811 u120 120) u124 124),Z1788,Z1788⟩,⟨Z2753,(R (R Z7033 u64 64) u110 110),Z2753,Z2753⟩,Z3789⟩,⟨⟨(R u68 Z1015 68),(R Z5247 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6074,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2977 121),Z7425,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4243 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1097,(R Z5288 u120 120),Z1097,Z1097⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6294,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R Z3077 u64 64),Z7453,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z281,(R Z4912 u86 86),Z281,Z281⟩,⟨(R u91 Z1377 91),(R (R Z5414 u90 90) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2406 48),Z6557,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3376,(R (R Z7674 u40 40) u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z692 78),Z5035,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1593,Z5693,Z1593,Z1593⟩,⟨Z2671,Z6908,Z2671,Z2671⟩,⟨Z3642,(R (R Z7807 u40 40) u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R Z5160 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z5854 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z7237 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4415,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,(R Z5328 u90 90),Z1160,Z1160⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨Z3183,(R Z7482 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z345 4),Z4935,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1412 32),(R (R Z5538 u103 103) u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2439,(R Z6638 u110 110),Z2439,Z2439⟩,⟨Z3445,Z7694,Z3445,Z3445⟩⟩,⟨⟨Z718,(R (R Z5057 u86 86) u90 90),Z718,Z718⟩,⟨(R u32 Z1620 32),(R Z5723 u103 103),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2716 u124 124),Z6943,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3719,(R Z7840 u40 40),Z3719,Z3719⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5183 u86 86) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1917 117),Z5914,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2917 57),Z7296,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4540 u103 103) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1197 32),(R (R Z5360 u90 90) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u48 Z2259 48),(R Z6434 u110 110),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3245,(R Z7561 u110 110),Z3245,Z3245⟩⟩,⟨⟨Z515,Z4971,Z515,Z515⟩,⟨Z1495,Z5565,Z1495,Z1495⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6702,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3531,(R Z7727 u110 110),Z3531,Z3531⟩⟩,⟨⟨Z738,(R (R Z5080 u86 86) u90 90),Z738,Z738⟩,⟨(R Z1736 u42 42),(R Z5752 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2740 117),Z7006,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3760⟩,⟨⟨(R u4 Z986 4),(R (R Z5205 u90 90) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1971 u110 110),Z6022,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2941 121),Z7367,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4692,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5391 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2336,Z6494,Z2336,Z2336⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z627 78),(R Z5006 u103 103),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1536 78),(R Z5654 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2610,Z6819,Z2610,Z2610⟩,⟨Z3594,(R Z7767 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z755,(R (R Z5127 u86 86) u103 103),Z755,Z755⟩,⟨(R Z1813 u103 103),Z5823,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2757 53),Z7177,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3800⟩,⟨⟨(R u53 Z1032 53),(R Z5255 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,(R Z6086 u110 110),Z2083,Z2083⟩,⟨(R u57 Z3000 57),(R Z7430 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4272 u90 90) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5299 u120 120),Z1102,Z1102⟩,⟨Z2189,Z6309,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7458,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z304,(R (R Z4917 u86 86) u120 120),Z304,Z304⟩,⟨(R u91 Z1384 91),(R Z5521 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2410 48),Z6570,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,(R Z7678 u110 110),Z3384,Z3384⟩⟩,⟨⟨Z706,Z5045,Z706,Z706⟩,⟨(R u91 Z1597 91),(R Z5698 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2678,(R Z6916 u64 64),Z2678,Z2678⟩,⟨Z3651,(R Z7821 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z879,(R Z5164 u86 86),Z879,Z879⟩,⟨(R u68 Z1863 68),(R Z5858 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z7262,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4480,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,(R Z5334 u90 90),Z1174,Z1174⟩,⟨Z2228,Z6370,Z2228,Z2228⟩,⟨Z3206,(R Z7488 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4941 u90 90) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,Z5551,Z1447,Z1447⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6654 u40 40),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3489,Z7700,Z3489,Z3489⟩⟩,⟨⟨Z722,(R Z5064 u86 86),Z722,Z722⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5730 u103 103),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2724 53),Z6964,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,Z7846,Z3729,Z3729⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,Z5970,Z1931,Z1931⟩,⟨(R u57 Z2922 57),(R Z7303 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4592,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5365 u90 90) u103 103),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6453,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3259,(R Z7577 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z538 91),(R Z4976 u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1499,Z5575,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3542,(R Z7740 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z742,(R (R Z5086 u86 86) u90 90),Z742,Z742⟩,⟨Z1744,Z5795,Z1744,Z1744⟩,⟨(R u117 Z2744 117),(R Z7016 u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩,⟨⟨(R u68 Z999 68),Z5226,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1976 u110 110),Z6046,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2945 121),Z7402,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4712 u120 120) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1309 u10 10),(R Z5395 u90 90),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2346 u110 110),(R Z6518 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3337,(R Z7651 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z634 78),(R Z5010 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1556 32),(R Z5661 u103 103),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2634,(R Z6833 u40 40),Z2634,Z2634⟩,⟨Z3614,(R Z7782 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u48 Z765 48),(R Z5133 u86 86),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1817 u103 103),Z5827,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2761 53),(R Z7187 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3806⟩,⟨⟨(R u53 Z1041 53),(R Z5260 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2100 57),Z6174,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),Z7435,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4148 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4380 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z5303 u120 120),Z1135,Z1135⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7466,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4921 u90 90),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u91 Z1389 91),(R Z5528 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R Z6606 u40 40),Z2414,Z2414⟩,⟨Z3422,(R Z7682 u110 110),Z3422,Z3422⟩⟩,⟨⟨Z710,Z5049,Z710,Z710⟩,⟨(R u32 Z1607 32),(R Z5703 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2684,Z6927,Z2684,Z2684⟩,⟨Z3677,(R Z7831 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z5169 u86 86) u124 124),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u53 Z1879 53),(R (R Z5863 u120 120) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2866,(R (R Z7279 u40 40) u110 110),Z2866,Z2866⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4500 u120 120),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1179,(R Z5338 u90 90),Z1179,Z1179⟩,⟨Z2236,(R Z6386 u110 110),Z2236,Z2236⟩,⟨Z3211,Z7512,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z373 68),(R Z4947 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1470,(R Z5556 u124 124),Z1470,Z1470⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6666 u40 40),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3500,(R Z7706 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z728,(R (R Z5069 u86 86) u120 120),Z728,Z728⟩,⟨(R u65 Z1689 65),(R (R Z5743 u103 103) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z6976 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3737⟩,⟨⟨Z966,(R (R Z5191 u86 86) u124 124),Z966,Z966⟩,⟨Z1944,Z5989,Z1944,Z1944⟩,⟨(R u57 Z2929 57),Z7334,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3884⟩⟩,⟨⟨⟨Z175,Z4616,Z175,Z175⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5370 u90 90) u103 103) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2304,(R Z6470 u40 40),Z2304,Z2304⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7620 u40 40),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4993,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1504 32),Z5579,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,(R Z7754 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z747,(R Z5106 u86 86),Z747,Z747⟩,⟨Z1765,Z5806,Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R Z7025 u40 40),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3783⟩,⟨⟨(R u68 Z1008 68),(R Z5231 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2002 u40 40),Z6061,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u57 Z2950 57),Z7412,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4100⟩⟩,⟨⟨⟨Z228,(R Z4727 u124 124),Z228,Z228⟩,⟨(R Z1314 u10 10),(R (R Z5405 u90 90) u124 124),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2356,Z6537,Z2356,Z2356⟩,⟨Z3352,Z7657,Z3352,Z3352⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5025 u120 120),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u32 Z1563 32),(R Z5676 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2659,(R Z6857 u40 40),Z2659,Z2659⟩,⟨Z3619,(R (R Z7786 u40 40) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5137 u86 86),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1828 4),Z5831,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),(R Z7196 u40 40),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3827⟩,⟨⟨(R u117 Z1067 117),(R Z5266 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6202,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7440 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4165 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4192 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,(R Z5281 u120 120),Z1088,Z1088⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6253,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R Z3073 u64 64),(R Z7447 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4907 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u91 Z1373 91),(R Z5410 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u48 Z2403 48),Z6549,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R Z7667 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z686 78),(R Z5032 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1590 91),(R Z5684 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2666,Z6901,Z2666,Z2666⟩,⟨Z3637,(R Z7795 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5147 u86 86) u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1851 68),(R Z5836 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),Z7220,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4408 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1153,(R Z5309 u120 120),Z1153,Z1153⟩,⟨Z2216,(R Z6346 u64 64),Z2216,Z2216⟩,⟨(R Z3180 u64 64),(R Z7476 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4931,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R Z5534 u103 103),Z1394,Z1394⟩,⟨Z2419,(R Z6626 u64 64),Z2419,Z2419⟩,⟨Z3430,(R Z7687 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z715,(R Z5054 u124 124),Z715,Z715⟩,⟨(R u32 Z1614 32),(R Z5720 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6940 u40 40),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3686,(R (R Z7837 u40 40) u110 110),Z3686,Z3686⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5180 u86 86) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1905 117),(R (R Z5869 u120 120) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7291 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4524 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1186,(R Z5357 u90 90),Z1186,Z1186⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨Z3237,(R Z7530 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z401 1),Z4967,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1475,(R Z5562 u120 120),Z1475,Z1475⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),(R Z6690 u110 110),(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3527,(R (R Z7722 u40 40) u64 64),Z3527,Z3527⟩⟩,⟨⟨Z735,(R (R Z5076 u86 86) u90 90),Z735,Z735⟩,⟨Z1712,(R (R Z5748 u103 103) u120 120),Z1712,Z1712⟩,⟨(R u117 Z2737 117),(R Z7000 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩,⟨⟨(R u4 Z980 4),(R Z5200 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨(R u121 Z2936 121),(R Z7361 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4051 u86 86)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4648,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1245 57),(R (R Z5386 u90 90) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,(R Z6490 u64 64),Z2321,Z2321⟩,⟨Z3317,Z7640,Z3317,Z3317⟩⟩,⟨⟨Z615,Z5000,Z615,Z615⟩,⟨(R u32 Z1513 32),(R Z5584 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2601,Z6798,Z2601,Z2601⟩,⟨Z3589,(R Z7762 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z752,(R (R Z5112 u86 86) u124 124),Z752,Z752⟩,⟨Z1789,(R Z5812 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R Z7035 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3791⟩,⟨⟨(R u68 Z1016 68),Z5249,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6077 u40 40),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7426,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,(R Z5289 u124 124),Z1098,Z1098⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6298,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R Z3078 u64 64),(R Z7455 u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z301,(R Z4913 u86 86),Z301,Z301⟩,⟨(R u91 Z1378 91),(R (R Z5415 u90 90) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2407 48),Z6558,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,(R Z7675 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5042,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1594,(R Z5694 u120 120),Z1594,Z1594⟩,⟨Z2672,(R Z6911 u40 40),Z2672,Z2672⟩,⟨Z3644,(R Z7816 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5161 u86 86) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z5855,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7242 u40 40),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4416,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R Z5329 u90 90) u103 103),Z1161,Z1161⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨Z3197,(R Z7483 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z346 4),Z4936,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1413 32),(R (R Z5539 u103 103) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2440,Z6646,Z2440,Z2440⟩,⟨Z3446,Z7695,Z3446,Z3446⟩⟩,⟨⟨Z719,(R Z5059 u86 86),Z719,Z719⟩,⟨(R u32 Z1623 32),(R Z5724 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6944,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3721,(R (R Z7841 u40 40) u64 64),Z3721,Z3721⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5184 u86 86) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1919 u103 103),Z5954,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2918 57),Z7298,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4544 u103 103) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1200 32),(R Z5361 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u48 Z2261 48),Z6442,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3246,(R Z7565 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z517 u27 27),Z4973,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1496,Z5572,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6705 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,(R Z7731 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z739,(R (R Z5082 u86 86) u90 90),Z739,Z739⟩,⟨(R Z1737 u42 42),Z5790,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7008 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3761⟩,⟨⟨(R u4 Z987 4),(R Z5206 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1972 u110 110),Z6034,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2942 121),(R Z7369 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4696 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5392 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2342 u110 110),(R Z6510 u40 40),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3325,(R Z7646 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z628 78),(R Z5007 u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5658 u103 103),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2611,Z6821,Z2611,Z2611⟩,⟨Z3595,(R Z7768 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z756,(R Z5129 u86 86),Z756,Z756⟩,⟨(R Z1814 u103 103),(R Z5824 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2758 53),Z7179,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3801⟩,⟨⟨(R u53 Z1036 53),Z5256,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2095 57),Z6094,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),Z7431,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4125 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5300 u124 124),Z1129,Z1129⟩,⟨Z2194,Z6310,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7459,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z310,(R (R Z4918 u86 86) u124 124),Z310,Z310⟩,⟨(R u91 Z1386 91),Z5523,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2411 48),(R Z6577 u40 40),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z7679,Z3385,Z3385⟩⟩,⟨⟨Z707,Z5046,Z707,Z707⟩,⟨(R u91 Z1598 91),(R Z5699 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2679,Z6917,Z2679,Z2679⟩,⟨Z3671,(R (R Z7822 u40 40) u64 64),Z3671,Z3671⟩⟩,⟨⟨Z882,(R Z5166 u86 86),Z882,Z882⟩,⟨(R u68 Z1864 68),(R Z5859 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z7264 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4484,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,(R Z5335 u90 90),Z1176,Z1176⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R Z3207 u110 110),Z7501,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4943 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1450,Z5553,Z1450,Z1450⟩,⟨(R (R Z2449 u103 103) u112 112),(R (R Z6658 u40 40) u110 110),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3491,(R Z7701 u110 110),Z3491,Z3491⟩⟩,⟨⟨Z723,(R Z5065 u86 86),Z723,Z723⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5731 u103 103),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2725 53),(R Z6965 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R Z7848 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z956,(R (R Z5188 u86 86) u120 120),Z956,Z956⟩,⟨Z1933,Z5974,Z1933,Z1933⟩,⟨(R u57 Z2926 57),Z7304,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4604,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5367 u90 90) u103 103),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2295,Z6454,Z2295,Z2295⟩,⟨Z3260,Z7586,Z3260,Z3260⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z4977,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1500,Z5576,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6716,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z7742 u40 40),Z3543,Z3543⟩⟩,⟨⟨Z744,(R (R Z5087 u86 86) u90 90),Z744,Z744⟩,⟨(R u106 Z1746 106),Z5802,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2745 117),(R Z7021 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩,⟨⟨(R u68 Z1002 68),Z5227,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨Z2946,(R Z7405 u40 40),Z2946,Z2946⟩,(R Z4080 u103 103)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4716 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,(R Z5396 u90 90),Z1310,Z1310⟩,⟨Z2347,Z6526,Z2347,Z2347⟩,⟨Z3339,(R Z7654 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z635 78),(R Z5011 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1557 32),(R Z5662 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,(R Z6842 u40 40),Z2635,Z2635⟩,⟨Z3615,(R (R Z7783 u40 40) u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z766 32),(R (R Z5134 u86 86) u120 120),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1818,(R Z5828 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2762 53),Z7190,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3808⟩,⟨⟨(R u117 Z1062 117),(R Z5263 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z6190,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),Z7437,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4157 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4392,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R Z5304 u124 124),Z1137,Z1137⟩,⟨Z2210,(R Z6326 u40 40),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7468 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4923,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u91 Z1390 91),(R Z5529 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z6610,Z2415,Z2415⟩,⟨Z3424,(R Z7683 u110 110),Z3424,Z3424⟩⟩,⟨⟨Z711,Z5050,Z711,Z711⟩,⟨(R u32 Z1608 32),(R Z5704 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2689,Z6929,Z2689,Z2689⟩,⟨Z3680,(R (R Z7833 u40 40) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5170 u86 86),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u53 Z1883 53),(R Z5864 u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7280 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4504 u124 124),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1180,(R Z5339 u90 90),Z1180,Z1180⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨(R Z3232 u64 64),(R Z7516 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4948 u90 90) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1471,Z5557,Z1471,Z1471⟩,⟨(R u48 Z2455 48),(R (R Z6669 u40 40) u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3501,(R Z7718 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z729,(R (R Z5070 u86 86) u124 124),Z729,Z729⟩,⟨(R u65 Z1692 65),(R (R Z5744 u103 103) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),Z6979,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3738⟩,⟨⟨Z970,(R Z5192 u86 86),Z970,Z970⟩,⟨(R Z1945 u40 40),Z5994,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2930 121),Z7335,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4632,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5371 u90 90) u103 103),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2316,Z6474,Z2316,Z2316⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7622 u40 40) u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4994,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,Z5580,Z1505,Z1505⟩,⟨Z2576,Z6781,Z2576,Z2576⟩,⟨Z3566,(R (R Z7755 u40 40) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z748,(R Z5107 u86 86),Z748,Z748⟩,⟨Z1776,(R Z5807 u120 120),Z1776,Z1776⟩,⟨(R u117 Z2750 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3784⟩,⟨⟨(R u68 Z1010 68),(R Z5232 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨(R u57 Z2951 57),Z7421,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4104⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4728 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1368 91),(R Z5406 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u48 Z2362 48),Z6538,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3353,Z7658,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z680 78),(R Z5026 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1567,(R Z5677 u124 124),Z1567,Z1567⟩,⟨Z2660,(R Z6872 u40 40),Z2660,Z2660⟩,⟨Z3620,(R Z7787 u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z5140 u86 86) u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1833 4),(R (R Z5832 u120 120) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),(R Z7198 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3828⟩,⟨⟨(R u117 Z1069 117),(R Z5267 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),Z7441,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4168 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4212 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1090,Z5283,Z1090,Z1090⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6262,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R Z3074 u64 64),(R Z7449 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4909 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u91 Z1374 91),(R (R (R Z5412 u90 90) u120 120) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u48 Z2404 48),(R Z6553 u110 110),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3373,(R Z7672 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5033 u124 124),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u91 Z1591 91),Z5685,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2667,Z6902,Z2667,Z2667⟩,⟨Z3639,(R (R Z7804 u40 40) u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z840 65),(R Z5157 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z5837,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),(R Z7232 u40 40),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩⟩,⟨⟨⟨Z88,(R Z4412 u124 124),Z88,Z88⟩,⟨Z1155,(R Z5310 u124 124),Z1155,Z1155⟩,⟨Z2219,(R Z6348 u64 64),Z2219,Z2219⟩,⟨(R Z3181 u64 64),(R Z7477 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4933 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1406 32),(R Z5536 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2420,(R Z6630 u40 40),Z2420,Z2420⟩,⟨Z3441,(R Z7691 u40 40),Z3441,Z3441⟩⟩,⟨⟨Z716,(R Z5055 u124 124),Z716,Z716⟩,⟨(R u32 Z1617 32),(R (R Z5721 u103 103) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6941,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3688,(R (R Z7838 u40 40) u110 110),Z3688,Z3688⟩⟩,⟨⟨Z940,(R Z5181 u86 86),Z940,Z940⟩,⟨(R u117 Z1907 117),(R (R Z5870 u120 120) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2914 57),(R Z7292 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4532 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1187 32),(R Z5358 u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2242,(R Z6426 u40 40),Z2242,Z2242⟩,⟨Z3243,(R Z7533 u40 40),Z3243,Z3243⟩⟩,⟨⟨Z493,(R Z4968 u103 103),Z493,Z493⟩,⟨Z1476,(R Z5563 u124 124),Z1476,Z1476⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6694 u110 110),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3528,Z7725,Z3528,Z3528⟩⟩,⟨⟨Z736,(R (R (R Z5077 u86 86) u90 90) u103 103),Z736,Z736⟩,⟨(R Z1734 u42 42),(R (R Z5749 u103 103) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2738 117),(R Z7003 u40 40),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3758⟩,⟨⟨(R u4 Z982 4),(R Z5202 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1963,(R Z6014 u110 110),Z1963,Z1963⟩,⟨(R u121 Z2937 121),(R Z7364 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4052 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4676,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1253 57),(R (R Z5387 u90 90) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2332,(R Z6492 u64 64),Z2332,Z2332⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩,⟨⟨(R Z620 u14 14),(R Z5003 u103 103),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1515 32),(R Z5585 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2607,(R Z6800 u40 40),Z2607,Z2607⟩,⟨Z3591,(R Z7763 u110 110),Z3591,Z3591⟩⟩,⟨⟨Z753,(R Z5113 u86 86),Z753,Z753⟩,⟨Z1799,(R Z5813 u120 120),Z1799,Z1799⟩,⟨(R u53 Z2755 53),(R Z7036 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3793⟩,⟨⟨Z1023,Z5250,Z1023,Z1023⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6078 u40 40),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7428 u40 40),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4260 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,Z5290,Z1100,Z1100⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6302,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7456,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z302,(R Z4915 u86 86),Z302,Z302⟩,⟨(R u91 Z1379 91),(R (R Z5416 u90 90) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2408 48),Z6561,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3380,(R Z7676 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5043 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1595,(R Z5695 u124 124),Z1595,Z1595⟩,⟨Z2673,(R Z6913 u110 110),Z2673,Z2673⟩,⟨Z3647,(R (R Z7819 u40 40) u110 110),Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R Z5162 u86 86) u124 124),Z864,Z864⟩,⟨(R u68 Z1860 68),Z5856,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7256 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4420,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R Z5331 u90 90),Z1163,Z1163⟩,⟨Z2224,Z6361,Z2224,Z2224⟩,⟨Z3199,(R (R Z7485 u64 64) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z351 4),(R Z4938 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1418 u27 27),(R Z5540 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2443,(R Z6650 u64 64),Z2443,Z2443⟩,⟨Z3462,(R Z7696 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z720,(R Z5061 u86 86),Z720,Z720⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5726 u103 103),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6945 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3722,(R (R Z7842 u40 40) u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u91 Z948 91),(R Z5185 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u57 Z2920 57),(R Z7301 u40 40),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4548 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1202 32),(R Z5362 u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2266 u42 42),Z6449,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3247,Z7567,Z3247,Z3247⟩⟩,⟨⟨(R Z518 u27 27),Z4974,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1497,(R Z5573 u120 120),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z7735 u40 40),Z3538,Z3538⟩⟩,⟨⟨Z740,(R (R (R Z5084 u86 86) u90 90) u120 120),Z740,Z740⟩,⟨(R Z1738 u42 42),(R Z5792 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2742 117),(R Z7010 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩,⟨⟨(R u4 Z989 4),Z5223,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1974 u110 110),Z6038,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2943 121),(R Z7385 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4700 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R (R Z5393 u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u110 110),Z6513,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3327,(R Z7648 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5008 u103 103) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1553,(R (R Z5659 u103 103) u120 120),Z1553,Z1553⟩,⟨Z2613,(R Z6823 u40 40),Z2613,Z2613⟩,⟨Z3596,(R Z7770 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z757,(R Z5130 u86 86),Z757,Z757⟩,⟨Z1815,(R Z5825 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2759 53),(R Z7182 u40 40),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3803⟩,⟨⟨(R u53 Z1038 53),Z5257,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2097 57),(R Z6098 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3002 57),Z7432,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4133 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4304 u90 90) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,Z5301,Z1132,Z1132⟩,⟨Z2196,Z6314,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7460 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z321,(R Z4919 u86 86),Z321,Z321⟩,⟨(R u91 Z1387 91),Z5524,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,Z6582,Z2412,Z2412⟩,⟨Z3386,Z7680,Z3386,Z3386⟩⟩,⟨⟨Z708,(R Z5047 u120 120),Z708,Z708⟩,⟨Z1599,Z5701,Z1599,Z1599⟩,⟨Z2680,Z6923,Z2680,Z2680⟩,⟨Z3672,Z7825,Z3672,Z3672⟩⟩,⟨⟨Z887,(R Z5167 u86 86),Z887,Z887⟩,⟨Z1871,(R Z5860 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2845 117),(R Z7266 u40 40),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4492,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,(R (R Z5336 u90 90) u120 120),Z1177,Z1177⟩,⟨Z2233,(R Z6378 u40 40),Z2233,Z2233⟩,⟨(R Z3208 u110 110),Z7510,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4944 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1461,Z5554,Z1461,Z1461⟩,⟨(R Z2450 u112 112),(R Z6661 u40 40),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3496,Z7703,Z3496,Z3496⟩⟩,⟨⟨Z724,(R Z5067 u86 86),Z724,Z724⟩,⟨Z1659,(R (R Z5740 u103 103) u124 124),Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z6970 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R Z7849 u110 110),Z3733,Z3733⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5189 u86 86) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1941,Z5978,Z1941,Z1941⟩,⟨(R u57 Z2927 57),Z7305,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4608 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5368 u90 90) u103 103),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2299,Z6462,Z2299,Z2299⟩,⟨Z3261,(R Z7596 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z551 4),Z4978,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1501 32),(R Z5577 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6719,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R Z7747 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z745,(R Z5103 u86 86),Z745,Z745⟩,⟨(R u106 Z1755 106),(R Z5803 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2747 117),(R (R Z7023 u40 40) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩,⟨⟨(R u68 Z1004 68),Z5229,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u40 40),Z6054,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2947 57),(R Z7407 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4720 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1311 u10 10),(R Z5403 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u48 Z2350 48),(R Z6532 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z7655,Z3341,Z3341⟩⟩,⟨⟨Z641,Z5021,Z641,Z641⟩,⟨(R u32 Z1561 32),Z5672,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2639,(R Z6847 u64 64),Z2639,Z2639⟩,⟨Z3616,(R Z7784 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R (R Z5135 u86 86) u124 124),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1822 4),(R Z5829 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z7191,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3823⟩,⟨⟨(R u117 Z1064 117),(R (R Z5264 u103 103) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6193,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3036 121),(R Z7438 u40 40),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4159 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4400,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1143,Z5305,Z1143,Z1143⟩,⟨Z2212,Z6330,Z2212,Z2212⟩,⟨Z3158,Z7472,Z3158,Z3158⟩⟩,⟨⟨(R Z332 u103 103),Z4925,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u91 Z1391 91),Z5530,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2416,(R Z6614 u110 110),Z2416,Z2416⟩,⟨Z3425,(R (R Z7684 u64 64) u110 110),Z3425,Z3425⟩⟩,⟨⟨Z712,(R (R Z5051 u120 120) u124 124),Z712,Z712⟩,⟨(R u32 Z1609 32),(R Z5706 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2690,(R Z6931 u64 64),Z2690,Z2690⟩,⟨Z3682,(R Z7834 u40 40),Z3682,Z3682⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z5171 u86 86),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u53 Z1885 53),(R Z5865 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2881 u64 64),(R (R Z7282 u40 40) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4508,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1181,(R (R Z5352 u90 90) u103 103),Z1181,Z1181⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R Z3233 u64 64),(R Z7518 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4949 u90 90) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1472,Z5558,Z1472,Z1472⟩,⟨(R u48 Z2458 48),(R (R Z6670 u40 40) u64 64),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3503,(R (R Z7719 u40 40) u110 110),Z3503,Z3503⟩⟩,⟨⟨Z732,(R Z5071 u86 86),Z732,Z732⟩,⟨(R u65 Z1698 65),(R Z5745 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R Z6981 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3739⟩,⟨⟨(R u4 Z973 4),(R Z5194 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u40 40),Z5998,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2932 121),(R Z7337 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4636 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1235,(R (R Z5372 u90 90) u103 103),Z1235,Z1235⟩,⟨Z2318,(R Z6478 u110 110),Z2318,Z2318⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7637 u40 40),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4996,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R (R Z5581 u120 120) u124 124),Z1507,Z1507⟩,⟨Z2581,(R Z6787 u40 40),Z2581,Z2581⟩,⟨Z3568,(R Z7756 u40 40),Z3568,Z3568⟩⟩,⟨⟨Z749,(R Z5109 u86 86),Z749,Z749⟩,⟨Z1782,(R Z5808 u124 124),Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R Z7030 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3786⟩,⟨⟨(R u68 Z1012 68),Z5233,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6066,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),Z7423,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4732,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1369 91),(R Z5407 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2373 u14 14) u42 42),Z6541,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3355,(R Z7659 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z681 78),Z5027,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1568,Z5678,Z1568,Z1568⟩,⟨Z2661,(R (R Z6873 u40 40) u64 64),Z2661,Z2661⟩,⟨Z3632,(R Z7790 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5142 u86 86) u103 103),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z5833 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,Z7199,Z2806,Z2806⟩,Z3829⟩,⟨⟨Z1079,Z5277,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7442,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4176 u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28782 ok28782)
