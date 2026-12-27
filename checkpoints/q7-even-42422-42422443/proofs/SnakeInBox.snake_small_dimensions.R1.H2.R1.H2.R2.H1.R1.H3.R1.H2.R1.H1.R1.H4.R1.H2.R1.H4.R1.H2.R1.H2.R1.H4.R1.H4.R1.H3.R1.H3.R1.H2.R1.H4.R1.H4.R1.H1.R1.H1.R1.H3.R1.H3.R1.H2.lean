import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31474 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 3154468899) (lf 8486484153190006341676) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192721) (lf 124808529051668) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 14899724308) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 1080958477495304236) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 9372026949020989390894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 999920073622388758) (lf 2007269) (lf 2007269))) (node (node (lf 3691192343) (lf 1080966174210916410) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 9150566947541339553850) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401054597152) (lf 999895883695128588) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9408965512754617893054) (lf 999906880153747488) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 1144037459110920197) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 9371954915616207143002) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 990896381156360206) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522869) (lf 936853187909517360) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 9372026947921477763116) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761491) (lf 84669039607834) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 6493974572352735019030) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 1008901983103090734) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8855234388183685070992) (lf 136347495530550) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136903762043033) (lf 14899724387) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 104463939895322) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 126452897726540) (lf 3825410069) (lf 3825410069)) (node (lf 1564849) (lf 981902372551442508) (lf 1564849) (lf 1564849)) (node (lf 827491) (lf 6124994650483552600078) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 999895885305741348) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 1117024658043895920) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521091) (lf 9150666047623862812768) (lf 6107521091) (lf 6107521091)) (node (lf 132506789388457) (lf 828744798566531092) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 999913478834225208) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 8855274920576303972398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854691524) (lf 138003608764448) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057856689) (lf 747680005542428694) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473615) (lf 117656670355510) (lf 3288473615) (lf 3288473615)) (node (lf 4094107685) (lf 1035951066443415606) (lf 4094107685) (lf 4094107685)) (node (lf 122610245066907) (lf 5903597691702104670220) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712114393) (lf 6789149504627947126816) (lf 16712114393) (lf 16712114393))) (node (node (lf 10404369013426299748362) (lf 1080981567239487574) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55530505183301) (lf 1144037459110920268) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644005) (lf 7674539167076483022862) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 7674728330355460833316) (lf 3277077) (lf 3277077))) (node (node (lf 127005338443943) (lf 963864884029079596) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344237589254090412032012) (lf 1022413881831981068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909387) (lf 122056528363540) (lf 909387) (lf 909387)) (node (lf 3408215) (lf 122059749982268) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187975) (lf 94566925910060) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 8412697177994545545262) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653084887) (lf 1022431475763118118) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 936831191234347030) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 139647037456438) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136281) (lf 1008908577555447866) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101321435) (lf 693631312455745548) (lf 15101321435) (lf 15101321435)) (node (lf 25502122044) (lf 8117396142730743578656) (lf 25502122044) (lf 25502122044))) (node (node (lf 14765260940) (lf 1035947769988956250) (lf 14765260940) (lf 14765260940)) (node (lf 12027736550504384708614) (lf 9371927891819419615318) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608413863) (lf 792711603769704462) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 999906880556400678) (lf 3309861) (lf 3309861))) (node (node (lf 7046832169) (lf 963864884029259820) (lf 7046832169) (lf 7046832169)) (node (lf 16040845511) (lf 1022418280012775438) (lf 16040845511) (lf 16040845511)) (node (lf 1859755) (lf 122057602236436) (lf 1859755) (lf 1859755)) (node (lf 3375457) (lf 8560181070686570725444) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 11611234467) (lf 8412724198492798189612) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078722576) (lf 1022401787874983958) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1957999) (lf 122060286918676) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 1144008872278605868) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 1008908577555300406) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882073) (lf 124807723647036) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 720660606801412122) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 1144016568389681159) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 8855446063959214129210) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321433) (lf 122055186415628) (lf 15101321433) (lf 15101321433)) (node (lf 16712081633) (lf 8560181050895361425440) (lf 16712081633) (lf 16712081633))) (node (node (lf 11476983971) (lf 1035953267681312868) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 8855473103149164445786) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 8117459183229922230286) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473719) (lf 999917876343930928) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 963865983540707374) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698602707) (lf 1044959918455324698) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7231844335302459260950) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1080959577006932014) (lf 11611021453) (lf 11611021453)) (node (lf 417827) (lf 1026938369496236086) (lf 417827) (lf 417827)) (node (lf 16711885001) (lf 1022425980218163268) (lf 16711885001) (lf 16711885001)) (node (lf 66528440295481) (lf 990896381961666586) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5973155865) (lf 136347495530501) (lf 5973155865) (lf 5973155865)) (node (lf 1515681) (lf 1080981565829988428) (lf 1515681) (lf 1515681)) (node (lf 1876195) (lf 855766402102116366) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 7674674287159932289060) (lf 3260681) (lf 3260681))) (node (node (lf 1026915284114751620) (lf 1144050653250650119) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663115) (lf 9372026978707803340900) (lf 1663115) (lf 1663115)) (node (lf 136905372803241) (lf 122055857192980) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293509) (lf 999920075904090168) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 981880382318805038) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184259268) (lf 1022418281489170468) (lf 134155184259268) (lf 134155184259268)) (node (lf 16175145169) (lf 792716001816215574) (lf 16175145169) (lf 16175145169))) (node (node (lf 5435957261) (lf 119855827861558) (lf 5435957261) (lf 5435957261)) (node (lf 1387141674337452068) (lf 1035953265466703926) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 9224371956933029609626) (lf 855762003921321996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 8560036935707285307424) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698111115) (lf 1117010363385823239) (lf 14698111115) (lf 14698111115)) (node (lf 13490495683) (lf 1144039658134208588) (lf 13490495683) (lf 13490495683)) (node (lf 9003074085041039229092) (lf 720654009731645454) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 8560081975002093977638) (lf 3277079) (lf 3277079))) (node (node (lf 1035920284480454790) (lf 1035922479140749356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027415751) (lf 124807321583628) (lf 14027415751) (lf 14027415751)) (node (lf 614443) (lf 104464610787348) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 122060555386940) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187973) (lf 94566926090284) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 8412724199592309817390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 124806381404208) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 1044917583901851670) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 102263641702458) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 1116994970222952506) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 7231844329804901122060) (lf 140202699612375) (lf 140202699612375)) (node (lf 210015244697710) (lf 936836688792485920) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1812127759) (lf 1117012563281772634) (lf 1812127759) (lf 1812127759)) (node (lf 15503777987) (lf 9371954913417183887446) (lf 15503777987) (lf 15503777987)) (node (lf 8781695141208057757862) (lf 828740400788733966) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 999920074696130598) (lf 3309863) (lf 3309863))) (node (node (lf 12416524455) (lf 1035922479140929580) (lf 12416524455) (lf 12416524455)) (node (lf 1071978771065159878) (lf 1022435872199081998) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224444023323630321834) (lf 972878680487821332) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 1044957172494827588) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 8486529189186280128556) (lf 12550791339) (lf 12550791339)) (node (lf 15101206673) (lf 1022425977131155478) (lf 15101206673) (lf 15101206673)) (node (lf 8523735143) (lf 6493947550754970746902) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 837765197128482862) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 1116994970222805046) (lf 11879702697) (lf 11879702697)) (node (lf 12691900403601495359512) (lf 118753900298300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800631) (lf 8117288053041151606810) (lf 8523800631) (lf 8523800631))) (node (node (lf 117657945956486) (lf 119855693643852) (lf 117657945956486) (lf 117657945956486)) (node (lf 499757) (lf 9150611983537613340730) (lf 499757) (lf 499757)) (node (lf 15101305049) (lf 693632409685622798) (lf 15101305049) (lf 15101305049)) (node (lf 139654621692128) (lf 999920074293477408) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 3020202019) (lf 1144039658604183652) (lf 3020202019) (lf 3020202019)) (node (lf 14564270277) (lf 9372026973210245202010) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 8560226076996030562318) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391803) (lf 990893079265771576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1116988373153005614) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1022418281220735008) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 8117288050842128351254) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3154239499) (lf 1144009971790233646) (lf 3154239499) (lf 3154239499)) (node (lf 12550824099) (lf 1144031961552699446) (lf 12550824099) (lf 12550824099)) (node (lf 1558296054712647754) (lf 1022435875957178438) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 1693419988264353848) (lf 6493992592248802672672) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12416458905) (lf 139646903238732) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 1026940568519524428) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 999881590177972238) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 104464610983972) (lf 3244301) (lf 3244301))) (node (node (lf 56628003282983) (lf 7895990184446622285868) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 9372063008604333998182) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150634525732254580904) (lf 792721498568917012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227975) (lf 114361960628284) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 11142328842871013457934) (lf 1144009971320061998) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48934106488855) (lf 1022425978070679588) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 855785094336938006) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9731956877) (lf 126452763508790) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 1080990361923141686) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817037) (lf 738667307118788620) (lf 53332555817037) (lf 53332555817037)) (node (lf 136904835801273) (lf 7674638256163890004000) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14832378011) (lf 1144031961552699399) (lf 14832378011) (lf 14832378011)) (node (lf 1026930679425286276) (lf 1117024657037197388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 8117288046444081840142) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8560118003799113007142) (lf 3490079) (lf 3490079))) (node (node (lf 2751782949) (lf 837764093791649836) (lf 2751782949) (lf 2751782949)) (node (lf 16040730823) (lf 124809469067276) (lf 16040730823) (lf 16040730823)) (node (lf 2056429) (lf 1044925280483049492) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 122059079794758) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1253521) (lf 981879282806915077) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 8486529190285791756334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 1044959919931719728) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 990896381693231126) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 10403111059) (lf 10403111059)) (node (lf 1414163272303001642) (lf 8486466146488078221370) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (node (lf 210015244697710) (lf 1044923081459990560) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6509830169) (lf 1026943869269082208) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 9150621006130030886998) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 8560117990604973473806) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359023) (lf 104465416290352) (lf 3359023) (lf 3359023))) (node (node (lf 15637749925) (lf 8265105209906579554348) (lf 15637749925) (lf 15637749925)) (node (lf 1071978771065127054) (lf 124804636262420) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584194637) (lf 12751175700) (lf 7584194637) (lf 7584194637)) (node (lf 3539301) (lf 999920077514702928) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8855473077860397006892) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 138003608682518) (lf 6107619411) (lf 6107619411)) (node (lf 1974511) (lf 7231817313704694988822) (lf 1974511) (lf 1974511))) (node (node (lf 7453250302387237781643) (lf 963865986829303854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 123151745384502) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 16846143548) (lf 14564384969) (lf 14564384969)) (node (lf 17114800375) (lf 792718200839471130) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 125351037075461) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866543) (lf 9371981919621785370682) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 990869989521260558) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 1117019160485757030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 9371972933313251541088) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 1044957168870948878) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 990896383974932536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 792728653582860428) (lf 8043618181331607306286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832836805) (lf 1022424878290599968) (lf 14832836805) (lf 14832836805)) (node (lf 16175194321) (lf 738672806287671318) (lf 16175194321) (lf 16175194321))) (node (node (lf 783705509597364358) (lf 5100716037) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825623077) (lf 1080983764853276726) (lf 3825623077) (lf 3825623077)) (node (lf 1558295504352788506) (lf 1044959922079203408) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136905775456473) (lf 7231862355198526914592) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 1008923973201428566) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1026943867054456908) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 693632411967373326) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244303) (lf 1044925280483246116) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 9150368781461153497132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 124803965157388) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 882793492458504212) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 127556100358204) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335897) (lf 117656804573189) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 8855401021365870575662) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713690646) (lf 1044959919126413348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 811091) (lf 8560117995003019984918) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 131948911968263) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 1144046255204073526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 6789077436038792790028) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 828750296393383968) (lf 2056379) (lf 2056379))) (node (node (lf 120957017735308) (lf 1026940568519524357) (lf 120957017735308) (lf 120957017735308)) (node (lf 12027664485213765386246) (lf 8412697199984778100822) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 855774098683625486) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 1044926379994873894) (lf 3244321) (lf 3244321))) (node (node (lf 3288670245) (lf 8412553061706957799468) (lf 3288670245) (lf 3288670245)) (node (lf 16040730767) (lf 1022405085873045518) (lf 16040730767) (lf 16040730767)) (node (lf 2056431) (lf 122056931065876) (lf 2056431) (lf 2056431)) (node (lf 3473755) (lf 990910678028746840) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646745) (lf 1026915281966759980) (lf 1646745) (lf 1646745)) (node (lf 62125695688745) (lf 8855473078959908634670) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571222) (lf 1022425979412856888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 999907978994302998) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1008908580038639674) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8265123232001670463546) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 855775198061051916) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114718431) (lf 122058542678048) (lf 17114718431) (lf 17114718431))) (node (node (lf 15100813465) (lf 1117015860944044037) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 8412724223781565628506) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 1044913185855340558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244337) (lf 972874282441343024) (lf 3244337) (lf 3244337))) (node (node (lf 8560118009301034123428) (lf 9150548925446248644652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418185) (lf 124806918242324) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315693613) (lf 14898659348) (lf 7315693613) (lf 7315693613)) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 8855419034664868462636) (lf 3959808043) (lf 3959808043)) (node (lf 12396716473473078755400) (lf 124809065988116) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177901) (lf 122058944577556) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033271307) (lf 1080958476085460999) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914795126824) (lf 9372062977818008420398) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526963769431) (lf 12751495228) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 1044957169407819798) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 1116994971095728186) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 9371927876426256826426) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212121) (lf 999900281741705228) (lf 123710025212121) (lf 123710025212121)) (node (lf 2089209) (lf 8560172043696106668064) (lf 2089209) (lf 2089209))) (node (node (lf 2617548835) (lf 1144037459580928096) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 8855464095949909688410) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 122058542530574) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359031) (lf 990896383438061616) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9372062976718496792620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794259) (lf 1022431474957811738) (lf 1794259) (lf 1794259)) (node (lf 2089199) (lf 6789122477532624715798) (lf 2089199) (lf 2089199))) (node (node (lf 81000834017446539126980612) (lf 1026916381478387758) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 139646433067062) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 15235530942) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 122056125939738) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 131950321729612) (lf 5972893717) (lf 5972893717)) (node (lf 1564833) (lf 1008923970718318668) (lf 1564833) (lf 1564833)) (node (lf 843875) (lf 6493929531958414721038) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 774711505958748292) (lf 1144046255673950320) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107521035) (lf 9372026976508780085344) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899593) (lf 82467398795284) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 8560226100085774745656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 3506557) (lf 122887) (lf 122887)) (node (lf 1062946280693858444) (lf 9150422825756193669166) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120960776290500) (lf 1044959918857977888) (lf 120960776290500) (lf 120960776290500)) (node (lf 16175177937) (lf 855775198732140566) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957263) (lf 119852807667717) (lf 5435957263) (lf 5435957263)) (node (lf 4094107669) (lf 1080987063388209206) (lf 4094107669) (lf 4094107669)) (node (lf 122610245001371) (lf 6051171644292049518604) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114361) (lf 747685503100567584) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 1080981567373705302) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 1035953265466703948) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 999883789201260558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 999913477492047908) (lf 3293461) (lf 3293461))) (node (node (lf 127005338427555) (lf 981879282806997036) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 1022418279878557708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 1044923081459761172) (lf 909355) (lf 909355)) (node (lf 3424599) (lf 1044949469739221052) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253511) (lf 837764092583575557) (lf 1253511) (lf 1253511)) (node (lf 105015105904783) (lf 8855419035764380090414) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610110881943) (lf 1044959919260631078) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 972859988790181910) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 102259682131973) (lf 14027202705) (lf 14027202705)) (node (lf 8120639529) (lf 1026922976333365306) (lf 8120639529) (lf 8120639529)) (node (lf 15101321431) (lf 6051252709085342334988) (lf 15101321431) (lf 15101321431)) (node (lf 208914457788476) (lf 999900283083882528) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 2214813719) (lf 1035947770123173978) (lf 2214813719) (lf 2214813719)) (node (lf 13490512067) (lf 8412724221582542372950) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 855780695753490446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326245) (lf 999907980068044838) (lf 3326245) (lf 3326245))) (node (node (lf 7046897705) (lf 981879282807177260) (lf 7046897705) (lf 7046897705)) (node (lf 14966907023) (lf 78071969841166) (lf 14966907023) (lf 14966907023)) (node (lf 2056395) (lf 101159096746004) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 7969930296323065118788) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 8855446056262632734764) (lf 12550774955) (lf 12550774955)) (node (lf 15101206729) (lf 1022405086409916438) (lf 15101206729) (lf 15101206729)) (node (lf 7584211047) (lf 122060555386900) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 1144008871808172039) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 1026922976333217846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769417) (lf 108858295500860) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147447) (lf 855771900465643546) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 1144016568994218042) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124077) (lf 9150593969139103825978) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 1044912086343712780) (lf 123710025179297) (lf 123710025179297)) (node (lf 2040049) (lf 999913477223612448) (lf 2040049) (lf 2040049))) (node (node (lf 12013854883) (lf 1080989263820882020) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 9150621008329054142554) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 8560181040999756775438) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 999920075367219248) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 981880382318624814) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 7305631311597431685142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 1080959577141149742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 417811) (lf 1035945568885194806) (lf 417811) (lf 417811)) (node (lf 16711884953) (lf 1022431477776384068) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 122058542628890) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 136348368306252) (lf 10805780631) (lf 10805780631)) (node (lf 1450145) (lf 1117010363385823308) (lf 1450145) (lf 1450145)) (node (lf 1892579) (lf 7305586271203111387150) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 8117396144929766834212) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284316102788) (lf 1144050653854679160) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14698504387) (lf 9372063007504822370404) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579048063176) (lf 720660604922314772) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342661) (lf 1044957171689521208) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 61026184060967) (lf 1008901980485681198) (lf 61026184060967) (lf 61026184060967)) (node (lf 134155184308420) (lf 90166597746724) (lf 134155184308420) (lf 134155184308420)) (node (lf 16175145137) (lf 855780696290361366) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288604689) (lf 123154228576310) (lf 3288604689) (lf 3288604689)) (node (lf 1387141674337452052) (lf 1080989262411497526) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9224362949183415074970) (lf 7674485122781442850828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712016089) (lf 6789194540624220913696) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698373275) (lf 1117010364392734806) (lf 14698373275) (lf 14698373275)) (node (lf 125907571876035) (lf 1080990361923141708) (lf 125907571876035) (lf 125907571876035)) (node (lf 8707908163813707907236) (lf 855771899660337166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 828753594928267302) (lf 3162395) (lf 3162395))) (node (node (lf 1035923583082487942) (lf 1080958476085542956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966989003) (lf 1022425976460066828) (lf 14966989003) (lf 14966989003)) (node (lf 13355938164704931299370) (lf 936838887815544852) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3227993) (lf 1044956066809086012) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253509) (lf 94563100622855) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 8486511175887282241582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631495) (lf 138000520937520) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 882809990636142614) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 963872580610506757) (lf 1812111379) (lf 1812111379)) (node (lf 16711622809) (lf 1144016568389828666) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 7674566187574735667212) (lf 17114587355) (lf 17114587355)) (node (lf 210015244697710) (lf 972865486348320800) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 157232310468630) (lf 1117012563415990362) (lf 157232310468630) (lf 157232310468630)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 855785093800067086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326247) (lf 828759092486406192) (lf 3326247) (lf 3326247))) (node (node (lf 15637749927) (lf 1080958476085723180) (lf 15637749927) (lf 15637749927)) (node (lf 999913480043151502) (lf 124809469083662) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941613) (lf 990893079265738772) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 8117504250012521594950) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 8855464070661142249516) (lf 12550758563) (lf 12550758563)) (node (lf 16174948497) (lf 1022431474689376278) (lf 16174948497) (lf 16174948497)) (node (lf 7449927727) (lf 6789095455934860443670) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 95666437718062) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 1144016568389681206) (lf 11879702673) (lf 11879702673)) (node (lf 103972048137830297584074776) (lf 120952923586620) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 999887088541499418) (lf 7986798679) (lf 7986798679))) (node (node (lf 117657878806662) (lf 119855827861580) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819325103) (lf 9371972912422530613306) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 720654007852498958) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 1044957170078908448) (lf 3162371) (lf 3162371))) (node (node (lf 3020234789) (lf 1144039658738401380) (lf 3020234789) (lf 3020234789)) (node (lf 15638012101) (lf 9372063002007264231514) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659625) (lf 999917874062229518) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440955) (lf 122058139205688) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 130304007577765) (lf 1144009971319881774) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832836819) (lf 87967574491168) (lf 14832836819) (lf 14832836819)) (node (lf 13577312604388730732592) (lf 999887088273063958) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 1144009971319816199) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 1008926169741606966) (lf 12550824083) (lf 12550824083)) (node (lf 1558296054712647706) (lf 1044959921408114758) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 16712130793) (lf 6789140497428692369440) (lf 16712130793) (lf 16712130793))) (node (node (lf 14563942553) (lf 139647037456460) (lf 14563942553) (lf 14563942553)) (node (lf 97322144410151951708749891) (lf 1080983764853276748) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139018789) (lf 8559964868217642598414) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 936838887815741476) (lf 3260685) (lf 3260685))) (node (node (lf 56628003266595) (lf 8043564137036567134252) (lf 56628003266595) (lf 56628003266595)) (node (lf 42336231399437) (lf 9372063014101892137072) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 828750296124751892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260743) (lf 118760007204924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 3539327) (lf 204817) (lf 204817)) (node (lf 11142328842871013425166) (lf 8043744282121173909550) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 47834326425623) (lf 1022431475628900388) (lf 47834326425623) (lf 47834326425623)) (node (lf 974947) (lf 7969822184643240591382) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 126452897726518) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 1117019159478976566) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321755) (lf 882782497342128140) (lf 6510321755) (lf 6510321755)) (node (lf 9187586568371679461560) (lf 7969786161343779700768) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832328845) (lf 1144031962157006934) (lf 14832328845) (lf 14832328845)) (node (lf 1630279) (lf 1144046255204073548) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 999887087736193038) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522847) (lf 104464745201702) (lf 3522847) (lf 3522847))) (node (node (lf 3288670247) (lf 7896044227642150830124) (lf 3288670247) (lf 3288670247)) (node (lf 14027382927) (lf 1044959917515800588) (lf 14027382927) (lf 14027382927)) (node (lf 1941707) (lf 91263491948564) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 990906279982235728) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384593) (lf 981879285692973100) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 8855464071760653877294) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 101161714024504) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 122058542596118) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 981886979388424197) (lf 12013723795) (lf 12013723795)) (node (lf 1414163272303001626) (lf 8855401027962940342330) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332555800657) (lf 855774098549407756) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114783983) (lf 936853186835775520) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509830161) (lf 1035951068658057312) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 9150666042126304673878) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 104463134588942) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 882802288551755824) (lf 3440943) (lf 3440943))) (node (node (lf 12416589993) (lf 8412679162496524402732) (lf 12416589993) (lf 12416589993)) (node (lf 1071978770662473870) (lf 124805307432980) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194605) (lf 114354578489364) (lf 7584194605) (lf 7584194605)) (node (lf 3359079) (lf 999920078051573848) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 9150620983040286703660) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151171) (lf 1044959918186889238) (lf 5839151171) (lf 5839151171)) (node (lf 16175194287) (lf 7305604289999667413014) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 981880385204600878) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 125351037075510) (lf 16174686381) (lf 16174686381)) (node (lf 16711885015) (lf 127550328954940) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 855780696558796826) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 125353251864652) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044462) (lf 9150666026733141884986) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272225) (lf 122055320305678) (lf 15101272225) (lf 15101272225)) (node (lf 3293443) (lf 6789194542823244169252) (lf 3293443) (lf 3293443))) (node (node (lf 95119098552483) (lf 1144040758115811430) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 693636807732150292) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 122058542874680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907620) (lf 8264979110216524578862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16443482329) (lf 1022425977802244128) (lf 16443482329) (lf 16443482329)) (node (lf 16175194289) (lf 855774099220496406) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 8926101558) (lf 1187857) (lf 1187857)) (node (lf 4094058533) (lf 1117012562409111606) (lf 4094058533) (lf 4094058533)) (node (lf 122610379350227) (lf 124809469689944) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905775456441) (lf 999889287967440928) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127827) (lf 1008923973335646294) (lf 6107127827) (lf 6107127827)) (node (lf 14161600707) (lf 1035951066443415628) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 855768601125404686) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178773) (lf 936853187104210980) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120682653817520134) (lf 9371729710346070769708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 1022399588180606988) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 936836688792256532) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 1044942872669356092) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598041) (lf 119855827861509) (lf 598041) (lf 598041)) (node (lf 97318524477583) (lf 9150548926545760272430) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 1022418281623388198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 679987) (lf 104463671459862) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 136348368306230) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 1144050653250650166) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 675616913946230796) (lf 15101305051) (lf 15101305051)) (node (lf 7315628093) (lf 855785095008026656) (lf 7315628093) (lf 7315628093))) (node (node (lf 14765260954) (lf 1026940570734198874) (lf 14765260954) (lf 14765260954)) (node (lf 12027736542807803314182) (lf 8486484176279750525014) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 8560027918612425900046) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 936853187238428710) (lf 3277089) (lf 3277089))) (node (node (lf 3825541157) (lf 8855274919476792344620) (lf 3825541157) (lf 3825541157)) (node (lf 14966939847) (lf 1022407284896333838) (lf 14966939847) (lf 14966939847)) (node (lf 1958091) (lf 828759092217905172) (lf 1958091) (lf 1958091)) (node (lf 3490139) (lf 122060287754328) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646761) (lf 1026915279751708679) (lf 1646761) (lf 1646761)) (node (lf 62125695688721) (lf 9150620984139798331438) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076770979996205891734) (lf 1022431476971077688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 8117504223624242528278) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618670227) (lf 1008908580172857402) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911276715) (lf 8412697184591615311930) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 792710504258076684) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114718399) (lf 1044939577892864032) (lf 17114718399) (lf 17114718399))) (node (node (lf 1319057) (lf 1117015861816655968) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 8486511200076538052698) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 891817189354029070) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260721) (lf 990888681219260464) (lf 3260721) (lf 3260721))) (node (node (lf 1400875) (lf 9371909854331165917228) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 6644269076) (lf 62128917192781) (lf 62128917192781)) (node (lf 893005) (lf 127550328635412) (lf 893005) (lf 893005)) (lf 3539303))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 3154468875) (lf 9150566939844758159404) (lf 3154468875) (lf 3154468875)) (node (lf 12396716465226405969936) (lf 16846143508) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 122059749982228) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812062219) (lf 1116987274514333740) (lf 1812062219) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 102259682132022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348761) (lf 15235268668) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523817079) (lf 6493974574551758274586) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691175955) (lf 1116994971229945914) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998013082) (lf 8412724206189379584058) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321437) (lf 104463000371212) (lf 15101321437) (lf 15101321437)) (node (lf 2089201) (lf 7674737335355692335136) (lf 2089201) (lf 2089201))) (node (node (lf 11208532131) (lf 1144037459110920199) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 9150612001129799385178) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 1044939576684904462) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408183) (lf 122058542809136) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 837765192095285294) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 1022435873004388378) (lf 1728707) (lf 1728707)) (node (lf 17114718383) (lf 720658407778156566) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270329483268) (lf 1035923580733145134) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 450611) (lf 981902372551442486) (lf 450611) (lf 450611)) (node (lf 16711950553) (lf 16846143678) (lf 16711950553) (lf 16711950553)) (node (lf 1144050661371723990) (lf 936853186433122330) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3825475609) (lf 131948912148487) (lf 3825475609) (lf 3825475609)) (node (lf 12416589985) (lf 1026938369496236108) (lf 12416589985) (lf 12416589985)) (node (lf 811075) (lf 6789077437138304417806) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 828752495416639524) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 1144046255808168048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 9372063005305799114848) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 104463671148564) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 8117540271112959230008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 9371783754641110941742) (lf 1433647) (lf 1433647)) (node (lf 134155184308434) (lf 1022408385884373028) (lf 134155184308434) (lf 134155184308434)) (node (lf 16175177905) (lf 7305658333195195957270) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731789) (lf 119855693643830) (lf 2214731789) (lf 2214731789)) (node (lf 3825508373) (lf 1117015860944044086) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029675210) (lf 6493893502061884063756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 855775199403229216) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111123) (lf 1117010363385823237) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 1080989262411497548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497435301) (lf 6493974567954688507918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326229) (lf 6789194543922755797030) (lf 3326229) (lf 3326229))) (node (node (lf 783718705347707014) (lf 1008900880973873196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939107644646129676) (lf 76972458213388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 792723697592205332) (lf 811083) (lf 811083)) (node (lf 3490135) (lf 990910671452045372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 837764097616855084) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 9150566940944269787182) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 990874387568099350) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 102263507484730) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 1035930175722324026) (lf 8120639513) (lf 8120639513)) (node (lf 17114603743) (lf 6493974566855176880140) (lf 17114603743) (lf 17114603743)) (node (lf 208914457788476) (lf 8560118000500578123808) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 2214813711) (lf 1080983766262743130) (lf 2214813711) (lf 2214813711)) (node (lf 14430052551) (lf 8486511197877514797142) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394310) (lf 7674638246268285353998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 8117504232420335550502) (lf 3162407) (lf 3162407))) (node (node (lf 11342766245) (lf 1008900880974053420) (lf 11342766245) (lf 11342766245)) (node (lf 16040648847) (lf 1022425976594284558) (lf 16040648847) (lf 16040648847)) (node (lf 2056363) (lf 104465953128468) (lf 2056363) (lf 2056363)) (node (lf 3490145) (lf 8560226106682844512324) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 9150593961442522431532) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 1022418280549646358) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 127558247841812) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624254603) (lf 1144008872412823596) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 1035930175722176566) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 114355853721660) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800679) (lf 7305631313796454940698) (lf 8523800679) (lf 8523800679))) (node (node (lf 83573018345606) (lf 117656670355532) (lf 83573018345606) (lf 83573018345606)) (node (lf 499771) (lf 9371954898024021098554) (lf 499771) (lf 499771)) (node (lf 15101321425) (lf 122058542514188) (lf 15101321425) (lf 15101321425)) (node (lf 2040033) (lf 8560226086891635212320) (lf 2040033) (lf 2040033))) (node (node (lf 12013887651) (lf 1080989262411497479) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 9371981937213971415130) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 8117504219226196017166) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277113) (lf 104465953161272) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1008901980485500974) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 7674566193072293806102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 1116988374025961518) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 1080981565829988406) (lf 3959873587) (lf 3959873587)) (node (lf 9150593986187843141784) (lf 1044959921273897028) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1693419988264484952) (lf 1044939577490210842) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12416393367) (lf 136347495530503) (lf 12416393367) (lf 12416393367)) (node (lf 104465954111648) (lf 1144031961552699468) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859779) (lf 7674521152677973508110) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 999900283352317988) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 783720896786710572) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 9150666050922397696102) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 122056125661204) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162439) (lf 107764890763324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 25841409253391) (lf 1080959575597350958) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 124805576097828) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 999895884366217238) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 123154362794038) (lf 5436088337) (lf 5436088337)) (node (lf 1387139474911428628) (lf 1117018059967332406) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9224371956382669815962) (lf 8559928838321111941132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712016057) (lf 792721499374354464) (lf 16712016057) (lf 16712016057))) (node (node (lf 981886983751221386) (lf 1144031961552699397) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15369543875) (lf 1117019159478976588) (lf 15369543875) (lf 15369543875)) (node (lf 9003056068993060733092) (lf 7305631307199385174030) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408159) (lf 855785095410679846) (lf 3408159) (lf 3408159))) (node (node (lf 1035923583015338118) (lf 1116987273641377836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415695) (lf 1022431474018287628) (lf 14027415695) (lf 14027415695)) (node (lf 1958125) (lf 990882084149297172) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 127558247841852) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 94567060308012) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 9150593962542034059310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976631447) (lf 1022431476434206768) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 936853186164686870) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 963872583764852794) (lf 5570207763) (lf 5570207763)) (node (lf 136351858360472) (lf 8043744288718243676218) (lf 136351858360472) (lf 136351858360472)) (node (lf 17114587351) (lf 999887087601975308) (lf 17114587351) (lf 17114587351)) (node (lf 25636626550) (lf 990879885126238240) (lf 25636626550) (lf 25636626550))) (node (node (lf 157231907782670) (lf 1144034161046044762) (lf 157231907782670) (lf 157231907782670)) (node (lf 15503909063) (lf 8855464093750886432854) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 8117396132835138928654) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 999900284157624368) (lf 3457325) (lf 3457325))) (node (node (lf 11879653541) (lf 1116987273641558060) (lf 11879653541) (lf 11879653541)) (node (lf 1071971074081079438) (lf 138003608616974) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194661) (lf 122058139172884) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 999917878491414608) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 9150611975841031946284) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898621072) (lf 1022435872735952918) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735087) (lf 693636810013884438) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 95666571935790) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 117653516156982) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987383320) (lf 14898978876) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986798647) (lf 738675005310926874) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 123154228576332) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 8855473085556978401338) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 78069352267790) (lf 15101304993) (lf 15101304993)) (node (lf 3195139) (lf 747687702123823140) (lf 3195139) (lf 3195139))) (node (node (lf 6778331173) (lf 1080990363332509798) (lf 6778331173) (lf 6778331173)) (node (lf 14564335817) (lf 8486529217773582450784) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 999920073085517838) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473723) (lf 1044936275599523896) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 130304007577741) (lf 837765193303277614) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352197) (lf 124805307662368) (lf 14564352197) (lf 14564352197)) (node (lf 16175194345) (lf 8560009908611962896406) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 1144009971924451374) (lf 11745239183) (lf 11745239183)) (node (lf 102266595197074) (lf 1026940568519524406) (lf 102266595197074) (lf 102266595197074)) (node (lf 1558296054712582170) (lf 1022435876628267088) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 16712130777) (lf 738678303845810208) (lf 16712130777) (lf 16712130777))) (node (node (lf 14564139161) (lf 981902375437156438) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1117012562409111628) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206660) (lf 6493947546356924235790) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3326221) (lf 990882084149493796) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 8264925065921484406828) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 16845135932) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052578913616040) (lf 87964957016084) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293511) (lf 120959030493244) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335889) (lf 95666437472263) (lf 335889) (lf 335889)) (node (lf 11142328842320922066958) (lf 8265105211006091182126) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104419557713788998) (lf 1022435873675477028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974931) (lf 8117396137233185439766) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 131948911968261) (lf 11879456911) (lf 11879456911)) (node (lf 11437512781245968695334) (lf 1144040757645852726) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6241869901) (lf 122055186087948) (lf 6241869901) (lf 6241869901)) (node (lf 2089211) (lf 999895885037305888) (lf 2089211) (lf 2089211))) (node (node (lf 14832377997) (lf 1008926172224684122) (lf 14832377997) (lf 14832377997)) (node (lf 56630687899719) (lf 1144050653250650188) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 8560009904213916385294) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 990883183661121574) (lf 3178785) (lf 3178785))) (node (node (lf 3825541159) (lf 8043618180232095678508) (lf 3825541159) (lf 3825541159)) (node (lf 16040845521) (lf 1022399588314824718) (lf 16040845521) (lf 16040845521)) (node (lf 1941675) (lf 104464745021460) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 122059750883408) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646737) (lf 981879282806915079) (lf 1646737) (lf 1646737)) (node (lf 26941189365801) (lf 9150611976940543574062) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571270) (lf 124806918275128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 1044939577221775382) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 981886979388424199) (lf 14161207443) (lf 14161207443)) (node (lf 1414163272302936090) (lf 9150548933142830039098) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332555800609) (lf 7674584201973245181964) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114783967) (lf 972881983854805024) (lf 17114783967) (lf 17114783967))) (node (node (lf 1297089471455625232) (lf 1080987064797626464) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 9372026971011221946454) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 990869989521588238) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 891809487940714544) (lf 3457327) (lf 3457327))) (node (node (lf 15637815465) (lf 8486466138791496826924) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 124805575901204) (lf 1712209) (lf 1712209)) (node (lf 893029) (lf 118753161871380) (lf 893029) (lf 893029)) (node (lf 3408231) (lf 1044957173837004888) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 9371981911925203976236) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1022405086678351898) (lf 6107586627) (lf 6107586627)) (node (lf 17114718439) (lf 7674539171474529533974) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 981880385338818606) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 126450682921014) (lf 16174686377) (lf 16174686377)) (node (lf 14564384921) (lf 127558583386172) (lf 14564384921) (lf 14564384921)) (node (lf 16712130775) (lf 855785094605373466) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 125351037075463) (lf 5972893719) (lf 5972893719)) (node (lf 12819308705) (lf 9372026955618059157562) (lf 12819308705) (lf 12819308705)) (node (lf 15101206689) (lf 1044913185855012878) (lf 15101206689) (lf 15101206689)) (node (lf 3416479) (lf 792723698397610020) (lf 3416479) (lf 3416479))) (node (node (lf 125905424130211) (lf 1144040758250029158) (lf 125905424130211) (lf 125905424130211)) (node (lf 5167996995) (lf 9150621011627589025888) (lf 5167996995) (lf 5167996995)) (node (lf 136905372803301) (lf 720658405899026452) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 999906881764360248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 8412553062806469427246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443449541) (lf 1022431475360464928) (lf 16443449541) (lf 16443449541)) (node (lf 16175177961) (lf 999889287296352278) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973581) (lf 5100716039) (lf 1140973581) (lf 1140973581)) (node (lf 4094058517) (lf 1144034160575987766) (lf 4094058517) (lf 4094058517)) (node (lf 122610379350219) (lf 1044959922616074328) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775325369) (lf 8560027928508030550048) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107127819) (lf 1026938371710943318) (lf 6107127819) (lf 6107127819)) (node (lf 8338874188302428700867) (lf 1080987063388209228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 7231817309306648477710) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 122058542710820) (lf 3195157) (lf 3195157))) (node (node (lf 96218610196643) (lf 837764092583657516) (lf 96218610196643) (lf 96218610196643)) (node (lf 51132458639373) (lf 1022405085738827788) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 972865486348091412) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 972891874627551292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598057) (lf 139647037456389) (lf 598057) (lf 598057)) (node (lf 105015240155279) (lf 9371909855430677545006) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110882003) (lf 91266109374502) (lf 122610110882003) (lf 122610110882003)) (node (lf 1666396739890462770) (lf 882787994900594710) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 136347495350279) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 963872580610654266) (lf 3825655849) (lf 3825655849)) (node (lf 1810651) (lf 855766401967898636) (lf 1810651) (lf 1810651)) (node (lf 25502253148) (lf 7674674284960909033504) (lf 25502253148) (lf 25502253148))) (node (node (lf 120957017735308) (lf 1026940568519524359) (lf 120957017735308) (lf 120957017735308)) (node (lf 98531217821732469624815622) (lf 8855419057754612645974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 747675607495917582) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 990896382766972966) (lf 3227941) (lf 3227941))) (node (node (lf 7046766629) (lf 9150422824656682041388) (lf 7046766629) (lf 7046766629)) (node (lf 13624729743) (lf 1022408384407977998) (lf 13624729743) (lf 13624729743)) (node (lf 1958059) (lf 96761050169364) (lf 1958059) (lf 1958059)) (node (lf 3539291) (lf 1044953873557291096) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7379454317793767374980) (lf 1026915282100977708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695672361) (lf 9371981913024715604014) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 1022435875017654328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114405) (lf 999913476552523798) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243006692703223812) (lf 1026922978548154426) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098144) (lf 855780695619272716) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17114587327) (lf 7305793446681575456800) (lf 17114587327) (lf 17114587327))) (node (node (lf 15100813457) (lf 1117015860944044039) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 8855446081551400173658) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 936853185627815950) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 122057602334768) (lf 3309873) (lf 3309873))) (node (node (lf 3154485291) (lf 8265123224305089069100) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395921) (lf 15234203668) (lf 53331750395921) (lf 53331750395921)) (node (lf 892973) (lf 114361960628244) (lf 892973) (lf 892973)) (lf 3178857))))) (node (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 9371927868729675431980) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755344) (lf 127558583386132) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131957302001836) (lf 1044949469739221012) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9597722763) (lf 1144008871808172037) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795126800) (lf 963872580610506806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 107758783856700) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 6789122479731647971354) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 1144016568860000314) (lf 5838659603) (lf 5838659603)) (node (lf 1126002723126591642) (lf 8486511182484352008250) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 936825693676208140) (lf 123710025179345) (lf 123710025179345)) (node (lf 2089185) (lf 999907979665391648) (lf 2089185) (lf 2089185))) (node (node (lf 12013838499) (lf 1144037459715145824) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 9371972930014716657754) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 8560172033800502018062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 999913478297354288) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 95662612332590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728659) (lf 138003608715290) (lf 1728659) (lf 1728659)) (node (lf 1958063) (lf 855771900197208086) (lf 1958063) (lf 1958063))) (node (node (lf 11610988683) (lf 1035923580867362862) (lf 11610988683) (lf 11610988683)) (node (lf 483379) (lf 1008923970718318646) (lf 483379) (lf 483379)) (node (lf 15101272217) (lf 127558584090728) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 972881983452151834) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 131950455947340) (lf 5972959257) (lf 5972959257)) (node (lf 1515697) (lf 1035945568885194828) (lf 1515697) (lf 1515697)) (node (lf 811043) (lf 675618013457858574) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 855785095276462116) (lf 3227913) (lf 3227913))) (node (node (lf 1026913085091496068) (lf 1144050653720461432) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1794251) (lf 9150621013826612281444) (lf 1794251) (lf 1794251)) (node (lf 136905372803273) (lf 972859988789870612) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 999917876880801848) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 26941189349415) (lf 963865983540887598) (lf 26941189349415) (lf 26941189349415)) (node (lf 134154915823812) (lf 1022413883442593828) (lf 134154915823812) (lf 134154915823812)) (node (lf 132507057660081) (lf 999890386807996438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 119852807667719) (lf 3288473613) (lf 3288473613)) (node (lf 4093943829) (lf 1144037459110920246) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675162) (lf 639588116927201292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 999890387479085088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 1117010364258517078) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512800755716) (lf 1117018059967332428) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041039229124) (lf 6789122473134578204686) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 792724797909237798) (lf 3162391) (lf 3162391))) (node (node (lf 8486285992611741450374) (lf 1026915279751790636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114897932) (lf 124803965485068) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811051) (lf 828752495148040212) (lf 811051) (lf 811051)) (node (lf 3178841) (lf 122060286918716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 837764092583575559) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 9371927869829187059758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 96763667513392) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 122055857504278) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 102259682131975) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 1080966172667117626) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967070935) (lf 855771899526119436) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 104464342548512) (lf 2089087) (lf 2089087))) (node (node (lf 2214780943) (lf 1080983766396960858) (lf 2214780943) (lf 2214780943)) (node (lf 14430036163) (lf 8855446079352376918102) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394278) (lf 999895883829346318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 999913477626265638) (lf 3260711) (lf 3260711))) (node (node (lf 11879653543) (lf 1026915279751970860) (lf 11879653543) (lf 11879653543)) (node (lf 16040845455) (lf 1022431474152505358) (lf 16040845455) (lf 16040845455)) (node (lf 1663147) (lf 936849882931986452) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 9371954890327439704108) (lf 11745452195) (lf 11745452195)) (node (lf 16175079633) (lf 82470016352278) (lf 16175079633) (lf 16175079633)) (node (lf 7584210991) (lf 6051225692985136201750) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 95666437537838) (lf 10403045515) (lf 10403045515)) (node (lf 132503030849709) (lf 1080966172666970166) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691792317210438467608) (lf 124808529051708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 7674566195271317061658) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 117656804573260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 8855464078357723643962) (lf 4094124077) (lf 4094124077)) (node (lf 15101321377) (lf 675618010907705358) (lf 15101321377) (lf 15101321377)) (node (lf 1974497) (lf 999917875270189088) (lf 1974497) (lf 1974497))) (node (node (lf 1351717) (lf 1117018060839911524) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9150666044325327929434) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 999913476015652878) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359035) (lf 936849882932019256) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1026916379263418414) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1022413883174158368) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 7969714098252183502870) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3154255887) (lf 1144009971319816197) (lf 3154255887) (lf 3154255887)) (node (lf 3691405331) (lf 1117010363385823286) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 1022431477910601798) (lf 1794139) (lf 1794139)) (node (lf 1693419988264484920) (lf 999913476820959258) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14563877015) (lf 136348502523980) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 1008926169741606988) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 8117243010447808053262) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 8560118002699601379364) (lf 3195149) (lf 3195149))) (node (node (lf 30239724216359) (lf 783720898263105580) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 9372026979807314968678) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 738678302235164692) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211591) (lf 108864402407484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013457958) (lf 1116988373153185838) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 48934106587207) (lf 124807321780260) (lf 48934106587207) (lf 48934106587207)) (node (lf 16174948529) (lf 828744798835245078) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436219409) (lf 125353251864630) (lf 5436219409) (lf 5436219409)) (node (lf 1387141673934684180) (lf 1144039658134208566) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1810525) (lf 720652908340871180) (lf 1810525) (lf 1810525)) (node (lf 16711884985) (lf 855780696961450016) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805797005) (lf 1144031962022789206) (lf 10805797005) (lf 10805797005)) (node (lf 15369576645) (lf 1144040757645852748) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440927) (lf 999900283486535718) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 1144008871808253996) (lf 1384489) (lf 1384489)) (node (lf 14966988999) (lf 1022435872064864268) (lf 14966988999) (lf 14966988999)) (node (lf 1941731) (lf 122056796831764) (lf 1941731) (lf 1941731)) (node (lf 3293529) (lf 936856487383924804) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646725) (lf 963864887183458348) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 9371954891426951331886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068487) (lf 124809469362224) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023603) (lf 972881983183716374) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 963872580610506759) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 8265105217603160948794) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 8560009903114404757516) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 25636626542) (lf 122056528592928) (lf 25636626542) (lf 25636626542))) (node (node (lf 1318945) (lf 1144034161180262490) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8855473100950141190230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 999900281875922958) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 8560118009296671146032) (lf 3522861) (lf 3522861))) (node (node (lf 12416524453) (lf 1144008871808434220) (lf 12416524453) (lf 12416524453)) (node (lf 1071978771065159822) (lf 1044959917650018318) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 925805) (lf 1044936275599491092) (lf 925805) (lf 925805)) (node (lf 3457381) (lf 8560262142076933308496) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9371972904725949218860) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 124809469149206) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 855768601662275606) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 963865986695086126) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 119852807847990) (lf 11879686313) (lf 11879686313)) (node (lf 15101272279) (lf 15235530812) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 855775199000576026) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 123154362794060) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 9150620990736868098106) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 104463134261262) (lf 15101272273) (lf 15101272273)) (node (lf 3227907) (lf 855775199671664676) (lf 3227907) (lf 3227907))) (node (node (lf 6778363941) (lf 1080990363466727526) (lf 6778363941) (lf 6778363941)) (node (lf 15638077641) (lf 9150612004428334268512) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 8560280120191559106574) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506491) (lf 936853188446388280) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 130303739076749) (lf 7896044228741662457902) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832787653) (lf 124807321747488) (lf 14832787653) (lf 14832787653)) (node (lf 132507192074449) (lf 6789140491931134230550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 102263507337270) (lf 11745222795) (lf 11745222795)) (node (lf 4094107699) (lf 1035947767908483126) (lf 4094107699) (lf 4094107699)) (node (lf 12765561280206010400794) (lf 124809469624400) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130745) (lf 855774099891585056) (lf 16712130745) (lf 16712130745))) (node (node (lf 972878685320454294) (lf 981902375571374166) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13624713411) (lf 1144034160575987788) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206628) (lf 6789095451536813932558) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162383) (lf 122056797028388) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 8412499018511429255212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 1022395190134030348) (lf 51132727140421) (lf 51132727140421)) (node (lf 909421) (lf 104464342319124) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 14899724348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 9060319237) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 8486466139891008454702) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788950) (lf 124809469263908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974899) (lf 999900282412793878) (lf 974899) (lf 974899))) (node (node (lf 14026940559) (lf 131950321729590) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695318) (lf 1117024657037197366) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510321741) (lf 5903633720499123699724) (lf 6510321741) (lf 6510321741)) (node (lf 2056411) (lf 8560081971703559094304) (lf 2056411) (lf 2056411))) (node (node (lf 10738679948) (lf 1008926172358901850) (lf 10738679948) (lf 10738679948)) (node (lf 56630687883331) (lf 8265123247394833252438) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 738668408241160206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 122056931246118) (lf 3211553) (lf 3211553))) (node (node (lf 7046766631) (lf 8264979109117012951084) (lf 7046766631) (lf 7046766631)) (node (lf 14966988943) (lf 1022401787338113038) (lf 14966988943) (lf 14966988943)) (node (lf 1958115) (lf 990883183660941332) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 1044949475510779984) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384601) (lf 1008900883457245228) (lf 1384601) (lf 1384601)) (node (lf 62125695688749) (lf 9371972905825460846638) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191327264458147414166) (lf 1022424879901212728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 999906879482658838) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1008908577555300357) (lf 12013756563) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 9371909862027747311674) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332555735073) (lf 999889286625263628) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114783935) (lf 990896382364319776) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319065) (lf 1080987064931844192) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 9372062999808240975958) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243913) (lf 122055320633358) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211569) (lf 936845484885508144) (lf 3211569) (lf 3211569))) (node (node (lf 15637881001) (lf 8855401020266358947884) (lf 15637881001) (lf 15637881001)) (node (lf 53331750395977) (lf 124806381305876) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693645) (lf 120952453562388) (lf 7315693645) (lf 7315693645)) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 9150666019036560490540) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107586579) (lf 1022418280818081818) (lf 6107586579) (lf 6107586579)) (node (lf 1958119) (lf 999883789738131478) (lf 1958119) (lf 1958119))) (node (node (lf 9887652990688889487364) (lf 1008901982968873006) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 131948912148534) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043081) (lf 124807724646468) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 999900282681229338) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 126452763508812) (lf 2214797333) (lf 2214797333)) (node (lf 1564857) (lf 9372062984415078187066) (lf 1564857) (lf 1564857)) (node (lf 8302034753247350751392) (lf 6051207674188580175886) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3514795) (lf 855780697229885476) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 1117024657909678192) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 9371981940512506298464) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388489) (lf 738672804676943892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424579) (lf 999907981276004408) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907596) (lf 8486340039101441851438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16443482309) (lf 1022435873407041568) (lf 16443482309) (lf 16443482309)) (node (lf 132507057856721) (lf 8560027923010472411158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214731791) (lf 9060319286) (lf 2214731791) (lf 2214731791)) (node (lf 3422855189) (lf 1026943867054456886) (lf 3422855189) (lf 3422855189)) (node (lf 122610379350171) (lf 127558584352872) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712114409) (lf 6494001599448057430048) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1117015860944044108) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 7305604285601620901902) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 1044939578161299492) (lf 3227925) (lf 3227925))) (node (node (lf 127004935774371) (lf 94563100704812) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827939109294114947140) (lf 1022407284762116108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 990879885126008852) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 990906273405468732) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014184452) (lf 783720902088310828) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 8265123225404600696878) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 1022425978204897318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 891795194289553430) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 139646903238710) (lf 11879587985) (lf 11879587985)) (node (lf 8120639543) (lf 981886979388571706) (lf 8120639543) (lf 8120639543)) (node (lf 1843421) (lf 999881590043754508) (lf 1843421) (lf 1843421)) (node (lf 25502253116) (lf 7969822190140798730272) (lf 25502253116) (lf 25502253116))) (node (node (lf 14765211788) (lf 1026940570868416602) (lf 14765211788) (lf 14765211788)) (node (lf 12027736550504451858438) (lf 9150566962934502342742) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 135805324288167) (lf 855775198195269646) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 122058542727206) (lf 3260709) (lf 3260709))) (node (node (lf 3825606697) (lf 9371783753541599313964) (lf 3825606697) (lf 3825606697)) (node (lf 14966939791) (lf 1022413881966198798) (lf 14966939791) (lf 14966939791)) (node (lf 1859787) (lf 990888681219162132) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 122060556189788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 1035922481221517356) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 9150666020136072118318) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 138003608961080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 999917874599100438) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 1080966174076698682) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 8855419042361449857082) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401323032608) (lf 7674638245168773726220) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 140204310257855) (lf 7674728328156437577760) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1843361) (lf 1117015861950873696) (lf 1843361) (lf 1843361)) (node (lf 7047028805) (lf 9150593986731289870426) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 972881982646845454) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 1044931877553012784) (lf 3424565) (lf 3424565))) (node (node (lf 3959791659) (lf 8412697176895033917484) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418129) (lf 124807723646996) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 120959030493204) (lf 7315497005) (lf 7315497005)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p31474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453e7928e3905a63c523b6c81d0ed945362528430a03f080c80f513f8b2a1a6c89f5075883212ca375c6df20ea1baa3c7c4bf02991c86390878ea2970ad433d514984060bc28a3c29b0485451601d803d051e081c11e51438eea1e52821d0430cb945060e88c62a25344a402f513f8c2e159a89ec03f088e112424084cf09f5167621184dd0891151e294867d0b3a151a89dc4d121f11fbe40e87eea27318442aa472790521c9c02f513788124446888805ea26b1fb4418883ea26704b403e4747906a1d1a410c83d10421972394c72900bd44c63e4873d906e1cf2397c4d5168111be397846f051544be18689d6a25b0c344ef512b80be027c894d11d0e491f2e3e58829224f1d640ba512589aa134c48b5123825e0432890c8310f0d208e41888230cb9447e41487ca8e6f20d439b511d906e1cba88dc13301be01f288cc04b00a20fb288bc0e100f94456054823e92bf257c4ad807c8e531ca407e88130e81444e1bb849520db017c83687cca2231c9c41487bc8ebb20a43ae510f9322264c03e510d81ae01f2885c13500f943c614f829d00f9112e30d826c88870bd43cc84b88863110c332844a841b43c426585e9086210bc1068209005d40ee156813f206612cc3ccc7990f3a1f723e9c4ff20761f4a876c69721d91f0e41887c2a213038c03e51078f3a1e62882c28d04d1440e146826c908f1e243fcc81d0ff11bae423878f0dd6440632b82f0a1ff1a3c37450fda07e20e287dc419096143e609f84b4a1ef20f43f150f58296434a879c14b201543c62ef8675099543be1d385e8a1db042416c50eb8fca425a874c6270bd1439e0bf84cf02b543961c9807ca13b1b647fb83071ff20ac4159909c8e9720d43a550e3a0da017a7fbc6d90bce084c10a8ff6a1c307c42d950df8832115a407c80f0b95437630190db874e42da86cc61b04d1426e36c867905620acc84d84cca1af1b64263867906111c7638e883aa1ab17ec84647218e4220e436f50d38db208441898304a1a308442f450cf8fca432484b50b5a16a1f0a866c6670cf21112180c6d904220c6431283010cde1c02865c481088943263e9872110721b72863c8490fa5425e25a84b30b82425a862c1091ce51f96423884b0e421c7441c87d521891c7e38f87e4a18b12d42dd86dca18703c408950c18c1a411a85fc2db04e60cb285ec425084e00ba85dc109036a390a23ec6d9062a1c0223bc47d0cda11da85cc615208d42de30c85e8a16b20c442650b387520e9401750b18dba420c857c68d0c221baa2acc5230ab142b6295861f06da1a8c2b650ab892e147a854c1eb03ca152283cc5df03d6079483c50a78a5614bc0e348098e4220242e550a58b9620e44248808a14714a4333900120a207ac2a447db8e3e1f6a850c4a700f9427e41e87d4a13b0eb484dc3ab005d40e681c87d4a1331fdc42650978caa1ba284ac52d0a5e00ba3ddc81d0f75424e3179091907620f440b508f9ffa20523b8c5f3210218bc3b888491029423642387211072135436e508b8c1a1ba283cc5d320f142260c581cca10f084413650858a5218148315083a0ea211a3fbc8310fed42060fe8277049d202e40585caa0ff0fd431847d98b961f6440e880ea0fb0ab4178507b84060ab417c50798d02152283bc7d320eb212441c4775903a1dd2839c1c50c420722838c04f038a1884828506f85ce017c3c6906d90261ca2835c03d03ca06140d350698cde19e423a4f639f3e07547b1445d88ba118433d5065a0ca3b2c0f18ed6a0cb077c0f08ee49e1b06140d24f058a5214b41a84f0383ce079411d4effa0ca3c0c1bd8f0c9dfb3bf41ba83731dfd3bf6782837b1df9419e8338f0906e63c0a833c37906fe3bf2832c38306fe3bfa831c6d9041617a2830c1d303c23b2282fc03b046e02aa82ec1e103ba3ac282dc04f03d201f2237c8370eed11ae237846b0cf541663248414a0af01441c6807ca0ab14ac36a869f0cf5414e1cb86cd0c9216ca828c1e5009e06140e447ad809e079c0e54791906a1eb23a6c2f902da1e4441e874ca09f12d4826c7d30e4220e4372504b8f1e1e5c390871f10721f6c25a85bb0dc9412617482eb00f9411e34886f0a08b0e5c03e45b98b721b9441c87210f1e207c17885c70cb916e62dc85bd0cba0bc4821c82310621e4a80dc42309b21b5c270901aa083189c1f9503f90921e3a81ec2ad0d220be481286eaa07721243f050398e3a212a2d6c5ad09993eb67d68d0507723ec2805c6d92015407629085f9203940de2948546a06b04e40ad4ad195a22eba819c13f05f140c67fe87e0a05f04240b5502d8b7a0bc2815c6d70852139c80dc3a70989404636b842909ce0e9c2664ad1a02220e4390884715a1404680d9010a04317f418886dea0334084390883920321e4438e90299096409e37785b70dbd40964259023907a1e42810c78f108e0bcc32b86eca03f0a9c178501d832e14e280dc4d71695406617a85bd0dbd405e41c90158e42211c37650138db20c02808c6dd0bf62d2a807c7d30faa1c8438e88391096403636e85b70dd1402e1058304a00f04fc10190070965402616f86b0a00f196c17c50058dd6172c425880b907a202a801c5fb0dbd400615881c89fff04fc17a4ffd9092211a568cad11ff71a443764ff9899619e41834ff7899616b62178431005d16ae2d5807b0b59) (ReplayFast.packedGroup 6 0x10148c851ef8d421c028c8c4cf153e0e7c8bc917510722ab486386a1096a43e409c8a8f062a464438051ed874e13128eec62307dd364e28b91dd1cfe059c6c951dd8a3a145c78751b3825604328bec3170e014446302854e880b10142709110a2f7112409983910959444620284eb15b22b0c2738aad0d1e45f437648d98416404a202cab9080a138c8bd440595722b0c26991dd080a235633f8710880b477455c91b3105a1f8c56188d511b21c0c56b84ed155a1a248ba848309fa13ec35886ad02e205cc1c181e3222210128eecab923ba47ae26a8a9ea3d3026c1e251dd957247743838ad90e1a2b5c2718aad23cf10648f2c685239d47768ee84ef23c72b0c55c8a9f0e22126c34e842115b243542fd90af15a20db430f85650ad615bc565917910821fbc29a833f088d4786425871d0db9477e2fa86dca3bb2ae4276917ba2f62ab28b7c45722de12ca8edc21323b3085485e51d78d460db4210849708e915ae34d856aa3ab0db41f451d389a6473a8e8c3132315473e80784b10b76170436e90830dd147363f187e1237f1c747fe900ca1531fbc29a456b8b2215942b585cd0c4242a48df81c4a397108c22051c9a1061b7a8e3c6210ac947160c381a2a387052c84e51c18c0e17a28dfc1850a9146f6153830d23771b7c87e82f28f3f1f143cf51b98c3a1a7c1c583990ac946de30e869f0ada15948dac1eb0b6946ce38e86dd0bea1a0456551b183d607128d7c18b038946b684f84b0a3570d0c3cd805ea2fb212c38e917ca35302441f651a78d5a46963f9882aa3470aec29b51a18fb61e7a8cfc08f0171467638e882ca33703c48ccc12d0219465e2b986aea32b082c183519383ee16ca8c8c5dd0609463e3e187d6a31b1df439242898e4a1df4144518b8422404a8c4c3a70846461e26e84c4a30b042c3a38718a3071a0481b429385260a4403e518189a20e7c87d517f89a245728bed179153d45ee8ba8a9ea2f3135c8bbc5fb0db945d62fd84d52192459a8b9c45f095945c638f84faa2cf106426a915d873e12c28a8c1ed0355451e0fa85aea2730a6414b807ca14703c4086508d873e12d2840c7250efa0a2a7fcc5fb09ae42c2424c47708ea10b4086483d89061ab241bc1f50b6520d6057882887d7176c1f54831866a0dba417c5730d5920a63898718841b1b5c1064091809602423b8c2770ee116b636b85ac904f17bc84648258db23fe240fc52322cd207636b915c9037148c89c48138c06451a408c60322a1203e02790a29007183c8404801829e36d229ac5210a6915562918554833300dc0cc434380720d0a1a2c0390689028e01980a2813f00cc04f40a180660282052c0330149042e022810a8167010c05941b9808e06e20ddc047037506de02381b6868f00e41a340fd806a03f21adc04906b50d76024835c86b301241ac436180920d821afc04906bd155e29185568fd720f43f5472d90921cb23f9c8490fe51e0e42487828023204c00847a790261e9a3b3c8130ecd1d7e409875e8e67204c39947e79026200a3bdc8130ef51efe40987be8f67204c3d9471790521c5a3d8c82910011e9641487a48e7f20a439f479d90521ec23c5c79d0f151e063ce87808edf1e743b747538f3a1d4a3e2c7e70f891d463f38750901b20744074807903a206a199c83106651fb6418882e8eff20c43bf47ab90621fb23cdc79b0f5520163cd88068fa31e6c3e847b78f361eda3efc7df10091df63ef877c8ed31f7c3b447618fbe1d8238ac8370e291e8e41b87a28e2720d43894765906a1d9232ec8270cb91e7e412865c8e5b207c32e45cb9022172a395c80d0b950cce3cf833280bf1cb402f47258e56017a391c72500bd1c66391805e80231c64008471b8e36004238bc71700211c5638a80108fab04fc179865b05ea172432b85c30dd2212c41e87d5097114de29085368a73148429c5123809a448a844c04f211141c60f29070a0e7013c83950a98a5242a2861c04d21853c360f28f0ca0bf037482f505383ee414a0e2c04f0389071e02781c68393013c0e441cd809e07321b7c05106dd1c0636a87008397013c0e541a5807a0692800c04f2001132636b84c8898f1b5c26343098db20c22266c6d70999131636b84c489971b5c265433d8a5a0cf22b6c52b0ad9043e026810e822701340894111809a044205cc04b017102ae01d80aa821b013408645498a5215222a6c5290a9915ae295856a8ad314ac2b445678a56159a2b2c52b0ac9068e01e81a2835700f40d541a7807a069a0d4c03d03510d4601f835086071b6418143058db20c12183c6d9060d152e294854a8a9f14a42a74e31807a38c22a3c6010a8d45163019144a14f013c8534f05807e3c128b7c16309f91c4e38980108127024c0da810916dd024e0848a58812302e404880930bd145b6215842d005d02662f085df013242528b5cf471ed60b4c724516982c2056c04480aaa2cf18442ab51658096013c13551638bf2065c112516180a211da378c6130d1a1bc28afc421088d457633f84230cf53a4675d8dc1058a3b8a718c065003e069a6a8ce911c6205a46a8515b9ffa1fa28acc5230c261a548ac50f78406455a41dd0f7107545660da8556a2af1854375514d807e45328aac1b51ea5454e2fa86de9e2b0c440cb81b51e2944fe295913ea2a30a6c105823c8f0f0424418878705ad)) (q (ReplayFast.packedGroup 6 0x19ea952c51708294a8e29d8350a50f034494352a18a860d4294fc0f70cf54a7607480fca537061c0d352998a82069a006c5430b69002602d80570012003494c46d18da20bb294cc09f24cf499c07e529781d603f294ac0f502254a4e39e80fc8a7f14fc1a847438ec21d0a948c2d3030606ea947c07f01654096374902505e14a360f681a6a127424c36e526da16649b2945c4d3241d4a262a885b0a1cb00fc8725137870213e40669136a50f021c0555285885211e2941c7ed0d5d4a06344848308a949fe89a8534a4fb030405f8ed0880f03340618d448807100c02b8406a4f70e0465c5279a2da11e293bc20304a120c61c38830a4eb1fb4426527384620692938cc07058e3162049c4dd012549be0958110a4db187c2f44d4b82d2352a935c77f059549a60ee90e2a4cf1ccc3a05263a1c6498a932c6850dd9498e3e68490a4c317ec371525f81e2043a92ec6550b8212c292dc2a505ad4966428884324af1bbc2db86dca4ab042416b5253831e0cfc2a752518d0a405a32bc7dd0fb6441c4288656a49f3fec202524d8c3e1a8c1b68564a4970e642da5249832e14da923c2a5104549162e482f8a487212c81190328caf1bbc37685c30cae0be2920c30d203d48d630a86eea45b1a1c4115229840e09b290ec13f05ed48460cb82c8a3fb17d42fe8a12a3e3189418c8700a3ab40e425a50c5836a43b23ccd0b30bd119763c5865c812710143cc8093218a2e4426f9232a18b101418a86230e021a845ae921b2189405e80b86dc8f3310143cc86910dce1bb486a84df0e222cf49088b29175f10648e947998f322ebc8c7c4df0e2140ee30f91d4975f1e643868ba316a645d45d78b748ad719f42b54ca18b8a12c2505c56f22b11e6604984cf080a282c38187070f3232848be86a1231e04fc91487db108647f2650c4cf20760a9465091fd107e20e4411903f083247c491a47998e0e0a94267831f06460c5c81d879923fa20fc41c9121207e431c91682df243a3b8a916c4b50b920e7c17c8ae6a3fb47f436e85fb16791e665a8839f163604fc3cc922c9417101404983150e0649049178707099e188c380866f20260c0c105813914154906049831523e1463e5848b1b15e6463c573523f810e00ba8bec62522f940ee32a868b14fe40ec58d4a0ba4521f5c3ed87c31086282c909c5fd0db9282e4fb8a0b2426287a91ec6950d162eb2049c4df012548ee19f83c4a4731a443458bb2a46f0a94913523595e6296409f907aa45f1a5c3458b72a09b17ec8264093812610149178b9124673fec425871d16fa48c68bc8b32a45f024c27784050e2248445d78ba2a4231a7426786911ff6483c427884b21aa04e409f87f90e3a19fc24d8ae721a6293481086dd13d617d48058b45063e1b4c2b78591245d2ebe38884cf080a2d4c210867f093617ec1cf8baf163a04fc9164baf873e1a7426782a522f2210441f88390ff2448486384b5096204e432a90d31502484436982db063e0b5418281ad036a17742b38baea4232a0436c869d0ade45649088baea45f45645a5522d861a413a423c84705a9489e291869510454846295861f06da166c33d856d05620712907c7e50dd9115e2e484b481271c0c37e86f90dea10140498b7d171e2ccc3459179107e44843e187ed08ae298c9088aff055a13b45ae81090906116487686ad06a6154c90752118d16259c4b290d32316050c0a386670cf20ac416f802f0d621abc240856f088e0d3419a8b830aca15cc5c444578d16484432d84ed16ba04242418456a31f1a2c08484190906463c8c05207842a0c12049c4cf0126481c5848b3d027e17ec1cf8ac30db9481e8fe8839207e431c9128ae722ce481a8fed1790dba1e64573409381262cf48ba84ed16cd024e267809323fa20e486384ed245204e48698a4d22ea296290ec16305ad47f626791790dba29342f585fd0422434c4f581532439024e38186fd0df21bd4267824523fa13b4913883f107244843f690c7245204e418182a305be1a2c16a82d70d5e06b4049922b8ade159a914c4b509660e7c20c8b28a44f1a2c8bc86dd165216ec0848419090643ec8c7d18f08ad47f65a8917523f94896156813f05f2172487c47998b7616f4156813f05f21e6487c522383fe0c3c83e52218fda1ac290fc207243b0a3411f521b8226430c0798302a4331cb441c52178cb2203290ac2ad21d9484e084848321bd48463459179107e44843e187ed09da2d74084848321da116435681b506a6483e2b78565171148360bd807ca417179c11f520982121a5c86f520789da2bca902c2ad05e5480e82582f2a40304bc088503b840640ea8ffc1e9039547f62768b72a3f71a048fcc38706a147de22284310d020d428fac5c9097147ce24b91eb88421112561d07709691016202901b157247ac5614fdf8426404a561c4050e1a2b5c3838ad90d0a137c80790eb151f04e446ac17f02b5101620288d5151e2a7e21191ec951f235456184051572134c54787110d4e2a7c7ef4f8b8fb6210c8bc4a9f863e0c841918fa91f163c447e480cb03be05c4173878d0ef60c441454a8f95722b0c46a8405151e2a7c8ba8aad23e31a848f1c6230e012a3e26983151f920c3454748d589ba23528c8c0710829235656184051572478c8c888d4a3c72ae48f88ad9153e43548f18aad0d1e1bb28f8cac31572) (ReplayFast.packedGroup 6 0x31ac18f933ca7ef11340884541839e00a46348c6b03aa076c0f18f471e3a3dfc0e4855f0a824b6a9fac6c925b54ebe9d78d60a7e70ca476653f180524a6496d53ef83923d1a9f6c12301ce03f439e875700aa05d427c8f7707ae4fae6b093e982ce059472480f11d314f9e06483b901414f8635593e0a7cb4b6c08653e38d4213b48f153e186523daa9efc37506b14f760fb807ca7b713749ecc42309954f5e1dd83b91ef610e47b953d59eee4f4e1e98d60a78f0edc95946ffa5ba1bfa9d7c2651ee14b761918f708dff37747668f7d278e31a463586ff02c2056c04493af1c9201140b380e91ac23dc406883e301720f7c7ba83e707ae09941318f771e8e17a41ba80cd01a21ca40e880ab046e3c7237fcecd1efa4f1c9e78439087613747b984ef0dfe3a649d793d31c923ddc0b393d08dff3df46348c6b02c639247b886ff025e4b729e9c153275e33ec72483b902ce03a49598d6107c63dd29e8c3d71ac14f3e2848f7ca79b1d5c0ba53cb83e2415a9e4c3d31ee94f1e08f8ddca78b108c26353c3872a146425652af80924aba9e0c015003a01f29dfc18705694ef6009801b00f94eee19b8350a7731a7434d836e8ebb012419891aa8013017410e800903321d743af87310e82027c00380fca76f07dc2d84b79967213545bc53b590624ece30f8566804307c401f80dd25420084013833700fa02ac253822f0c6d4ec608f92968117022c04685e8a75f118c9d34003806a05d43ab87590e7a1c9c00180fca68707949a153ad80ee0442394c0350e514eae01a812307021ca29d4c3310aa60d6a051c07f0772028a9d3c12f24bd036601d80d900f94e961e683d90bd14a961ca92a4a7470dcc198835927430d0c3d187aea73f189c9c051f189da47c29cec3dd07ca17a212fc25704be17a29cdc0eb25654e6639d80fca72f01dc03c85610b6500361c9800c8a831504835534981d644c609180fd2262123a236c46d26914e560789122a727009405c53918842126c33f8446a08b038c822538f80720df48714c1b88a2306a3f5c5370fd61fd29c6c62b26d94e2e0479094a6f7309427c8c22a28317848a04c75a6f6312463a82c717f12f9e05f8be6a2830904946823e995b18ac61e4cab824630fa5a6c571169931666558cad06f632e2622cc45228231629c4c127023e300a9c3cf0303914e163a080fca70703449c0c08701714dfe01e803b04814df6040809ea51b14a4297928ca6f74dec5fe82c117e94dee16182c518994de6289935e988b07740eb8c4499570e0c1bf8caaa6ef03140668bcca6eb175c2ef83e8a6cf32e427c8cbc903320643174cbb87164d9a65bccb709f232ea9b9cc0309f230029b8c5290a5e4d6a61cc53318714dbe3d38748982301240228c10a6db032c840536b8b9212da9b4c7df0e494d9e295852d08be0dba9b2c38f06a14d8e02f879b068d4d861c7935f81ba10528c6d18d05014d768358268a6b707bc0d35359986230ac1628bf2a6af01e403b85aea5fb4bf411d53558292051401753538c1a4d4634286e8a0db41b4247534f83160ad29a6d06b26864d2e3029036a693109c0875347874e0fba9a2c1e903914d0e0c281a2a50310649404fdf85623f7a9a0c56d2362159299fc54f03e240da684cd091e6e08747be533d865a4cee35b86c30cf54ce6327832ca66f034c8cf44cd8cf213322d6c5e7042608542d65335883212e2910d22110992ebe3478baea09b459c26a904ca667472437453318256043a997c679097613047fb8308a65b41dc25b532b8d12134c24193298dba467435653278aaa1ab41a9848108e94c961b6924d263211fc2b6912303d64c8e01481c4a64313a4380531f825a044298ec7f310714c6e42088070c59426e038810c899b13341d6909aa6330db43518474a62f130484e51278e4e449a98ac605047d4c4e2be86aca62321343f686aca61f031c140809f223a1dda986c6e90b860bc2985c6af10331fb440c5309a4ea1ba2983c1f103554c16152872ca6070e4c1a853018b221b4a929c7bb0eda0efc9298224a5ff07fc17852fd84e618ba97dc1850389476633c92d523b20c1a97cc543088d4a0e941884ca5ef15f429b92f5a5de1aba979c42109594bc62be8534a2b7456c29a52ef8fd620b2854d0a910654bb630688270dd14bae2b88534a5d304e486752e78cda1b4a972c30d0dbd4b8e1fd84d709f52e6e847862c8ff72b445cd478b8ff61e2c16c51af8b3646bc2b652e1882a035c1f952df81e603d435cc6c50d7219ea96ec10f25b703d4079867a8f3b030c05087310f3a0d6296cc20f0386188413452d7805246ca96ac2b104260c1a959c373066203f49598342a5a70094016835101561a04968c19f259f18142a452cd825a07a417652cb8aa606e41af87b70ed54b2601980c90e314a8e1c983cd254617a2232c55d08ca0dba963c0c5006601140748728a58b07dc368c1350da118de1cb84150c7e18dc2f447cb8f96123a0cac19506890fc6198834287d70fac1f84e798092011473c477d8c3a1c02142c7250efa0a12961c3430e6b1e6c39a52c18b664afe03b84aca57b10cc33d52bb81c6105295cc07109594ade95980fca56b197c3368444a5671e6c3a252b1826612b2849c5ef21254abe1bc8726a55b174c2f3823aa557048c074845102154aa6256867f0d3619ea953c435087a))) (q (q (ReplayFast.packedGroup 6 0x4eac0668ecd02aa3dec121838d07263dd49e38f728487050401181550156028c1218430873b028c0a08ddd25f20ccc01180ab255a039c07e87410ebe120402c839704863dcc1ce938e88370e5c302863f0b690e7601180ab18d231ac218815509be3b3431b80bf040e02e46b0424380560d44298853b04850cce02c80e7017603749d58f7684873c7402c82170476066437f81831e8d088e6ee8219a5123c720a0cddd25f233ec0a082231ef2048c1ce80e701fa1d0402c802b0666090c9e08f790246015c06280c9017a3b347bb82191ac10e7602c80e706e20e5c9e787288667039c09180fd0e824be402c802b0176090e9c7853f1ee5088e97c805901ce007400a83990d8a10f47b982231c92045c121807d27fa02ec39483731eea117c7be4243822e0164099940f1d9a3dd41b992c684470e6497c805901ce007400a812f00fa02ec111872906e63dd423393fc844703c474c8081002a0e6400e812f00fa016c08f81211d9a3dac9d7940901a64ffc7bb8d61089a119c7ba83310f3905066ee8c6918d6050408b8123024239247bc8f6b25be4cf496d414199f63774073801d002a03f40a080bb00ae031406480bd1d9a3ddc6b08397275e01f47bc8219825604c49e48e49072e1d143e8873b0e8e008c014802b18d231ac22892ab048612448b583310d4e02e42ad826125463dca0a0ccfb01ce377407e87410e661cec3a5874725f2028c78e803500b2008c00e8015005200ac6338c6918d61ca41b8855f27ae12049d5837d06ee3dcc7ba8351217a111429d84cf08d64b6c33d8e4901ee3a64a0180811e8e027c0c18223043200441ce83bf24a61ee43ca833308361074085907d028111ae6348c6b0cde15741b7846b1ef94f5e6ee80a31e3a33ec2af92f901ce016439483711ef24fc47b993d708723ddc9d78160a7e30dc41b9837b1eea3ddc9d7940c8abf4be407380590e520dc407e87410e66007400a802b18d231ac050800b010201fc74c8d6101e203e407b8e490cf6157c7bc84651eea0dd47bb80d700fa4dbe09a9289858a3daa2afc0e700b203f49d5824327923dda208c39920b1090e1bb936e847308e42ea8242814737740518e4927e24be42af8ecd0256104402c80e7003a005494487291ee602ec03e9057072e3dd47bb9413a5660324a08c3b719f650060aa8f7aa7e331a4635812302423de47b592df27e24cf623493fea5f300a499e505f80921ca22afcddd023e104402c80e7004600a46348c6b25f2157c7bb933d0e52031405f8cfb1ac2417c05c83cd0c4e17a411780aaa67b01240238f7528063d1a2afc4111bba033408f805901ce157a97ccddd023e104402c80e70176157e394804900864cf47ba44118146392407980f5005631a4635837125f23dd49448f7306fa0dec7bc8f77025e119c9e0836f08224aa2051c55f1eea4a247b980a306f650029d7c13301c24f02051c55f1eea4a247b9838d1bba045c022803500b2007401493af282201c405d87270e624f5476680d901c2034c67d8f771ac2028c10b81a2a823005482b940f8266503676693d59efa0f8c9f553af8abe3dd49448ddd022e011407f805901ce00549d7940d20ae04dc39493d502aa10c29eaccfb019202f49ea540d822e011402c80e7281702ec39453af822e011402c80e7275e1ca2a04c07101b2038467d83b91eed4ebe00a80bb20ae04c476680cd017e4f522afc02b25f2157c7bc93af1ee64fb61c992a0a79f03247bb53af88a200a419881a70a620d661a283590f414dbe228873b06b31e441ac455fa5f2157c6ee802907324a247b993af26de069a9d7c0ff003a005401480bb00fa04d4099916b1d9a071405f93aea6df14c41988117008a00d402c805f0f360d1297cc37325123dca2afcddd022e011401a80590abe3de41cc92891ee60cc47be92f900be1e6c9b7853106894dbe01481a6a5f3007400a80bb00fa04cc76680cd017e4f447bb5289805215022afc02925123dcc2a0c543034d016601481cf00ba150472480591ed6076c0f18f1d1efe157c1c6839907263dd47bc8f731bba0b74944c1a70a620cc4955936f0689416609980d88abf007400a8029004642f46ee80591ed6078c7bf81db1e3a07547a381cf034e4a642a1844703924f3c02c8f6b03b63c740f18f7f0a863dcc298801d002a00a401190bd03aa3d1c02e8c6918d615442b0855f0b223dd433d833101ee0d1474c87a10f361e443a2835d276211349588ecc8dff00a410381c48ab7156c0e3861b0b6501666ee80591efe077478e8029039e068c0d3860503ae3d1c0e28207047e41cc34093f9069e1bfc82c81311d9a3de49f68f7ca0b34f04068831f24511bfe0e781350d9e0bb20cac6ff1ef1016600e80150052008c85e81cf1bba01647ba94031e8e074478e86d1034e4a6497c4059803a00540148023217a150472481cf0da23de422880591ee6111c36392990d020bb478e80792512065202cc1cf0da23de402e805900aa039c82c86a70f93124494987c8a0b30e4c3688f7905da01c40988ecd0f9613e427890591eed501e2a185b0832b0cc402e845106ba1ebc3d18194a80b07248398564a80715840e454019eee0f3c7be419580ba06529ffc13507324ff69e784aca7f71a040d353f983464d2c0d3533d9efa0f8c6b0454181e603d40e785411ed604b4176832918d2) (ReplayFast.packedGroup 6 0x7b40d1520d872e19348fdc1f50b6945ae410878505a944a6340854ca22f0e4ca03434781920ee41a3873501493a660c181989cd319f42a440b3801602ca731c5d307dd398631383ec8f4b03ac09180fc8687180c328400580721e9439380050685397e06a919e9cbb17742f383f298d7193495d4009801239741b98e5f06f631ac73046d1a36e16aa004c6d11cbe0dd473083771cc6145c004405b8b9a177411d40098da2397c1bc8e691b4644a471c8e990da2397c6d191291c720de473483751cc2445c29886490da2397c1ba8e6100b6015c1b893612576002466d51178da2397c1bb8e6306f239a41ba8e6106e2445a3bdc77b0eb544a63688e5f06f239a41ba8e6106ee398c1b8854303e2445e32486cb0b69411606e80aaa07b07d48224f75812e02542f44f47879217a2362c6810d893c7607181f50c9a0a826eec0e1082900260048e488f73193441b46d198d61ee473083811cc60e0c7348da31c723c743688ddc9e3b368c74cc1f71bbb0b1472747b9866a0dc463587b91cc135862a2835098d70f3c73347b987064a8473447a7a56a111421891fb08f51e762fd839f09aa0efa3afc12b222d1d2e0a3814321291d2684886308e8f07bc11c426f80ea4ae2133c26f0bba099a399c60f04a11bfe291860b10111b2619191e28d7340bc3a98853208d18de2f692ea89d310a427484c4892b3fec817875110a1112e14a844a86bf17bc9724333840640f210cc1172539036687187cd0925028e066912680b3028c02c844d01b24eb472440599bba028c24a86b91ef20d7c7ba82190666377401a80a300b2039c07e87c90e821aac7b581e91e8e011c31b90e28d8b18042a446b986be3dd406c8e49014601dc03d802b18d231ac23393fd277219fc96d421981b2392407980a300ee01ec0158c6918d608647bf838506fe3de47b9846727fa4ee495342199bba0864051435f81b2392407980f5014601dc03d8c6918d60d7c1bb837306f23de47b98f7f0d7210f49fe846925b50d7e6ee80a306be3d1c0f48f6b03ca0b1478e4465842e06a21afcddd014611941af8553092b3dfc10cc1f103ee0862232c3331bba039c94987ae866703647248ddd014601dc03d8c6918d6048c0908f791ed60ccc96d86c927fa118c7be41958172091496540d988ca0362085d3690b19036606c844d021606521ced3b306dd03e607c929e82170364022805908a23dd47be839d07c60f3c6b08f770702125474c8ddd006a1c9c39893e902163b322afc3bb08d701fc235449581b23df42288f7507c605a46b040d981b24b74766446b817a0282232c1171bb9104611785e8821705447bd814f19f60eec03f80a081b3011407f80a300e60164073802b0232058c74c80f901ee377401a846b1eee033406c90e30e321d243c8810b27d23df47b88d61233e09941f18f4722d63dd40fb835f0aa63dfa0a0c38b00f903661b8838306ea3dfc7ba8c6918d60dec1c08f731ef210f4232867a81470164073801d002a37740518f7f01b205047bc83850abe104424a812b0d8a3ddc070807d0712417c7ba46c58abe1254095841101463dfc0a08f79070a03646ee805901ce007400a872901fa01240218001000a1d047ba8d610e661e9c069807d070e3dcc9f394110685125620880a31efe05047bc838501b2377402c8ecd092a3ddc27c80028ab7012489344959bba10440518f7f02823de41c280d900b2039c394804900864f4c7ba44118176157c00e8015092a01f40958ecd019a02fc2088f76892b028c7bf81411ef20e1406c8ddd01ce156c7bb80cd01923b3467d81551ef613cc07e87450fa24f8424a455b80f218dc7ba80a31efe05047bc838501b237740738029071e3dcc19893990f221b142ad835c8d8b4fdc2af4637873a3df22afc0a31efe05047bc838501b2377402c80e71c920114394855f08a23df41ce8f748abf03f43a287d1070a1f2424786ab02e64fcc7b5455d8f6e017a2adc5510aa64fba1cec3cf07c63ddc0618d6082830504766839d27aa3dd229fc0f102ad0e760a08ecd073a3ddc235d3e908234f447be439d81b2028c7bf8ddd00b2050476680cd06f201241ce42438d821ad496d414181b2028c7bf8ddd003a0054099846b1eee0504724804504863dd490680e707223dcca09838300b20e760738728848705047248133003a00540158c6918d60e2c03e80d31ac205a474c80f901ee3df41c5813308be142c954836e828304cc00e8015005631a463580f501e605047ba838b08ce01f41b7817d255105060518f7f08d63ddc1c1813301b2377402c80e7003a005402481411ee60e44a05807c828301240788e99070600d402c814119f60204064912927cd05060788e9902824e6a06ccddd022a016c08f8117024604847668e491ef23dac0788e9901b233ec040839d1ee610447ba833104863ddc235c395275d10466348c6b0716119c19993f527f90e760798c6918d60e4495383338d7a11a49fe424387724b0c9f340d99bba048c7bc811f1d9a016c08a80a31efe007401480d907160e441ca8f751ee63ddc198814127420cc49d4835b1e8e15440e44141876e5002051cddd003a0504051811f02463b342088f78814705040518f1d1bba007400a82431ef20e642088ecd26de01f406893ea8487377497c81410666039c07e87410ebe120402c839d1eee)) (q (ReplayFast.packedGroup 6 0x20aaa70d02b095948ee04d923aa9bf17ec80b47998c321e629e2c4dd278953762699016a9b717ec26b9016a1df1b5c87754d9808e011416c50a18d021124222834f2141530618694c0a48b491425c54d78cf603e415a54d582fe137c0ad513b873e44ea804c4832011534e1fd84faa9a34ae413554cf867e1122a66c207047552f60c194bca997120c27d47d5870a1c9a221c7d5220e214c22154c9840e186c1478268a98f441c42987970fb6106437494c58b8212e2a61c5e704d5530634594a6a97f125c98c54bd8ed21d840dc9197033152ee1b6847ea94f0ab481286df294e52a2a5cc20704d552de1ef85e8a96b01cc03882eca96708ac11985e8a963185c2b443338c2a0ccaa57c5e504d94c561059314a95b052c26454ab8aea206a26dc4db2055496e16f925aa953409499954a79072170c81f907ca82715d40da877085e3080c178536b855a04fc2e3941326d55296079811285e352941785223861e488ca52d0fd0dc9528e2ed826aa39318348e454018c3a1a7ca0054a18efe0b22881c6252205527e2f786dc8fb3148c30987d8a93b01c415052198a4248648ef549b86ce0cf2935d26b107d5266351836aa92f065c7935495836a1e4c89082d4994320fc41c8823218e3282a49c3112665478630691e0a92310a4273948f20214dae9b582f8a91f1a8c1b69319272a11faa46c1b52835410e2e485c5208640ca2e3c2ad027e171aa45c5750aa9522683a9039a07243faa43c60d21fd52161888a0ea9070a541335481a0560544808547f80221d6aa3ec5dd047d51ee3009036a8f3180c11f5477899e40aaa3ac573249151ce38e92e4972b15f45ca547189d61df280fc30d203d51be2f6880ca8db056c0b08089029951ae0f382a0a3fb47f436e546982964652a33c1870cf5519606b919ea8c7179c1d583ad26fe00baa30c6a10cf5517e0ff93aca8bb052c808545b89d6478a990c6a1264151661b686a30c3e4d02a2bcecf1c96059c6b1545586a60fcaa29c66f0e0151464219176a89f163c926544d827e195c259544b8fda452aa24c1b50ab1511e30a86e8a88b3ff49a9529d8c1a17bc999501fa53a407a868c61b21a14e6e30d939aa887163c32854419b0239c40b38ef6a87f17ec59c436b86d64d02a1ec31923154c163459304a87718742b2543987ea0faaa1bc03f007a153aa1ac6a108e950ce0698090a86315bc926542fa50e055a916c523245950b6139823e8f031e0442240d9870a0362264c4db099150ae34e9284a5cf199497354298a7a181a92ac69724a9509e1b494258d361592129c0470086094aa11c6670cde1b4aa10c04f00a215b29f5c60b27d5507e1cf83c2a83b06d4401541b8c1615d43438556a83300e401983c6a29715d434386ae947f28dc9268a3e89930e9c27084c8902b00ac016914a8dff1bfc40a42f5896e172417a50ef8c4e43baa0bc62707d1505603c80770b69504e3c984b72823171441148198bda15f440c936ea4571dd4403824f0c5e06b4915540f8c3a1a7c2b3540d87c609c22e3c7d70fba208c88385c705f1502e053815ca81313948f154078ba6179c1205403807a00ec11c5401835a159a1d7c3af0c614ffe015814ca7fb03e40a652478d16491a9fac0db01554fce7338d7782ce35da94fcee3253e395a9f8c2050e254fbe0da93c8a7d715d431745ad84220c12266c5ad099a0c1a97bc5ed25ed4fa6307862ea7c316449ebc69b0acd4f560b080db22d139966ba8eed02ce39929e9c56f031e1522085c38302150dae028836b005d1fce3f98814a7a3189c13451a98bba17842f391a8a1af435c2f384c8a79f41a4891847ea7931a1c30585750aae469435753c78a9e4cfc0d151ada1fe10648d6884a8f130b5412787750f114f0e2b7862e8a6f17d429b4ac3873e135456191dea55717b42be87ef100e4aac1db862ca75f04fc26a920ea75b1b7c87e907ca753180c9d0c20b04754a0e9419352a73f15cc8ac52939072170c949539b840e180c2f44443827e1bbc37685c30b82195422153998dbe420c7fd538fa042420c91a536f8afa4baa827c39f09aa413a985d30b0c5d1fae2f685710fd64be29b4d2eb24ea4d4a99ec31103fa09dc8109163262f1dbc42252ff8bde1a149a9857d109e213442587ef0fda1c7429b86af05821b7a423c695036a211c97c52fba5ca43f492052f98ae24562978c2a706164bfa975c2df0d161aba001c11f000549b6295926c812f178c04b51e18bde47828e4c5ef23911e9e21087a680430e5401047c982461f223aec3730eb946be33791aea26f049c89b4d938a1a364a1a3c37b068d4b1e08c92c6a5830e6496044bb89764c5a3b8c60f0ee14b7e15692fea5431874950475f809a1d7a3a3c1f30e8d4b761bf93a8a597047c07e43f186ee0fc28cbc687232d445e0f891168a8307c42a047b9872e1ee26b0c38f1ac14a660f89298a58704cc9e1400d83e2003295cc1eb280547c635091f0a55717b497851418b9e4502947c0bd251d49ce0f69272a4fb030c93e4407819e101a8fec5ef23f9207e346881e90371a3440d52a981a24e7a951c1e525f51df634f877ca0e306148384f0d807a3c32950c69f2681025e07c809702994a7e0b38d6ea3c3478482351c9a392411a94ed107108a1b82949d03f05e140962db85bd2049442e0f9910aa5130d4401380aaa4a7) (q (ReplayFast.packedGroup 6 0x2e3c26984b308324f8c5b9481fa15e426440f4b7f89ba2cfe211950a8403214c1008b7f167e1374a854b3f8402108c5bf4b0b8bfa5512562c69529291e5e290946e8e4314842fa90a522a50f1e39082f684032cfc1008b0b061a13542fd839f0f2e1f6c1008b0b027e12dc32d91ba87830f1c2dd83c094db14ac29485b0941b17ec26a941e90a7214c2fd8b3e90a70804585830d10a525feaaa883890a72e941008b0b12fe170c562907d220e2114429902692ff2e944bf88391ffa411a4bfc20125ca2c2a3cbc7971742210c100835f161525ee2f786de92f30a9c986479790a21c145d2879714da42e456247978e0a2e94428820116161e5c5068603040e2b1434890af173a14ac8778b3f275e2dfa3cbc79704022c2c18792df1589203ea7d81b52286093a2fbc207220908064bf897b0402283440790d325aa29b45629155174a0c542fb909d062225e28f4c1f705d945ae0f881a4a2ab203c8698a6d0c2a411c425871d04024084506509da5aa0c0c18286670cde0acc2ea85dd042a4f1c9a08335005d425e15882130611411e8238ac4901f203c0a58b7e972f087471d497d9ae63b9c0b38e5a92f32e740e69154901f080450685fd02720c448278b3e8f130d3422445f7972e3f7c1008a0d03520c440cb8f30899b431c7fe9096897b3ff48638419298a43fa197c68f239d08161a693c684032b142fb8b9712fe25ec1008ba5040a0c4c536832f173a1e245bf814b2386133426784bd23c2421430c8ba08f131a442fb8b970c0a082c376884f0f761fe48ac86810f1215bc5d0903705360cfc59f823f0bf60e7c26a91e8865f2b141008ba50d220cbca34956716fd1e264138b3e865f17dc5cb860504161b644bf897b05620acc9364205958a08042fb8b970c0a082c36c897f12f623647ef82b324da2e94805897f12f63f7c0a388d9056600bc33386910bee2e5c3028b9d101e1844374884f0ff20d3481b856f22b229b4a64871084032b1415285f7172e1814105897f12f625f44bc831511b2402c7ef82b3028e052c382802f16fe2e84197909d173a203c29186950c16441453681b51ea650c40a98151047e33e47628dd504e60314161811f0f1245ac0ba82050402107ca3f5431a016052c5bf8f5d09aa2cfa882c6252209427618a8fdf0c0a082c36c926c8bef55a45bf814b2ad22dfc5629431174a1a4459f85f712fe25ec84e84cf202d55a65629431174a1a44ab3cb3f2acb43543765431967e082c18a83050272052c5618b7ea52702240174771835a50c43b85025a04a52a494986dea1fb43f48a45563862a4f8aa0dc687283646949895561827e487432d84b2aabf106409f84b8aabb12e43ee875302d920f6344883c8c2f185c9a053278d0e4c9aaadd24d16c155668ce86deaaaf199432f84ed2649206e1a98573103555567fe90b8aaa708a40638224aaa3554427f80cb018a089aaa8c0cf0192089aaa7d0d51ff549d6342935324ea4c4aaa6d24d0d91552e7fd92351461529e84186ee9eab0c3ca534d759ef635d41248f54a2031bbc37685c32201552613d83ff0c61551e30686ee8e6709dc399554583fe0c3c9d655438ae253faaa0c691294d54fe863903f200d54f61c6953983e216d2992c61f264954b63fc8554a63b1944941c5d307d147b634385ef0aea4ca258cc5ef28364c7436e4b1781a602e258ac68525052c1e31183e895fb0e2c1b74ae58d3a1b4a364c6c915fa137458a8ae52a5a2c1c33f8b170d922bf421184d7151a2c648f686c909d62bf258acae52a722c54a968b0709ae0fec3648afd09ba45e4421871f0846111424084faaa770a6ca3c5539aa5a2c1c57284d70e162c5c3828b1915ca2a3634294de8d932b943648a8d163154de14481df03c21aba546d0d5151949662fd84d10caa43248bf4af189a2435492c86ed0fb619548bf46c995ca0e7ca968b0709a23e2c8c084b515e204e43508705162a17ec8bc83fb10821eec27683c30d92026c0ab5535907613fa9fecf7527f92a367fd8a8caa6703c4a36553181e254be047814caa5b1c1c386870f16322c5c58a935320362bf486a8ae4a7bb0e5c9ee543989f60d4ca1c552b8d021522a94c4d323bd549e099807d07160e541f5552586ca0faaa91c421093611e2a90d27521fd547e088810d0d3a4b6aa8ec391007e012c06a910aa153465c2b990a8aa370acc18454a1907e1b7aa28d2130622065ca50883ea1d3084487451358fb6514229bc537226a477aa8cc37d07021e72a8bc0e90e5154561cf880ca8eb17e4a3a50d18db243428ebc4e323ad510e3009442a49317e4924535b830e4d6a0cac1d70329533614694ccaa2701cc2da5511873e13441e1550f823e1ca2a4ac2ad292a53ea395d2270e5554362ea8270a8771a7ca1d52238bfa488aa69c71f29a5542e27591ecaa1306240e6550786d24d0293bc16524ed43ee84f90faaa0b163c2a55503833e4ab2a80c7e309f553fe305862c9deb3bd40b38d7ea73f477c98e939ea9fb0c5c9f153e58daa1a8433d847f20d204bc9f254fb855a4522a5dc6a3297553e61c2906ca9ef44d436e54f5851e0d0aa79c56f0a6d53c619a8350a48b408c84f9244a9df1a049a554ed8c320fb2a75c65922fd53a61fd85f10c61539e306862ca887185ca2154e58bf617d44f353ff804e4ffaa71c4d309ae278a8dfc82d237e) (ReplayFast.packedGroup 6 0x49ecaac800708cb1aac26f8200800f001c6584099983a30dc5ff93cf24f614ac65b936726e6026463e81e3000e32c44188471258e3052003c1e3183a031401985290a5e012495787230e621cf496582c5000e3154232809e813330745ff93cf26ce4dcc65b80c5006630dc93d803f09f231ec0f1809918be32bc02487230e7a175c2ef82191826013481983ec98bf30745ff852b106211c49638c12813330745ff93cf196e031404d937b18be32bc1f1809898bf03ac82f4c3f83ee4392140c1750ef60a0261dc049008e317a61bc127024a31f25f3c0cd17cd306e65e8c1b196530b6043808f02bd2db62b98b6c983b30745ff85290a5e3c1403d8329034e31d260ecbff2ace2f64294852d26064f3c6218c3d07062fcc61d8bbd019232ac60e8121024630c4a8e8c3e983b32a46158c9f185a011c62181dd006e1c8c39e8c37252e307261bc0d52a0230da655cc3d18762ef40648bf318860e0c6548c2b03ba00dc025803f0bae17842e78cad0ca248f411e8883195640cca8b8c0a9957220c5de8bf3183a4df439881590e4e10e46554c3b97e614a42968c3b024655ac61f4c3b987a32a461d80cf185e0c9c9ac4c3b988632a461581dd187a0e0c61d804b0a5a14bc01f8087005e039c3948bf2987714a42968049187532a66548c4326e230c49e7866b0cc610e461f86d30d564a342eb85cf195a1944214556b87220d42ab4c6750cc61112987c439195147e60e9821f04924c3a61dd1f91875559e5ff85290a5a4d945ff80ad0bae177c1f695598a5214b48fc55558256428aa8bc1172a2d451e2eb85df07d91936294852b0c9a451aaa5c5290a5a4c0aaa2c30f0dc932a633a85290a5a198c654835081334f3c01f85d70bbe19d433b852b00a220c404c83ef08e203ea8a1c5f5228548fe095925ea14f013407890a6a34f177c2eb83ee98ef0e2c8d34bff98ee2ffa3c6d4e313c91d9e025923e85cf193c95d41b782360b4c0db82e70ece1e32949c6490b55429e297852d00764a4a64fc1e704b6429a644c081018e027a63bcc9f18ee0b0c6444c9f863e327aa80c25d233d0eee07392ca814b0eec05254f782aa1122a64c38d07d106de0ea82d3036d531e05f80cb17bd53162b98571085151bea37816302ca2f52a47c62f212225eaa3fc52b0a5e079c0e4546f981605a45ec545581024c3a901c13f09a6480aa18c1530891507e18686c8a7c317d497d4c6198c232ba93dd27b070a0e0c65a527ba4f632f29e7c5290a5a4d92630ccb90aa631829e5c52b0a5e4d129d7c8e1133a06d445a4c399872310a3a5c5e10cee1d2a88cc5d70bbe44629c5c76f04514d060fa8a6ca64330bc10d8c34a25b0c44896530d978e32241dc8c8ea5bf133c0b05245a28a222291ecbbd185e0874615522f847e0692604d5590d5d2f5e6048bd702ce307290ec1db03be311a903c1df01960a2a8d3c52b0a5a119c1b751578bf6135c371474b8e960c1a61ccc3918551cbe8ab84d30e5d455e5c084d7166d450ea7b8534a21b049c8935099854e0c341644cad988632b46174ca987221112628cc51196614cc654503381e24e2a2abc6870ae6469c2ab4f3585860b1479a5027854a0b52803c3952219398e2e68e629e8f18142c88e68976749ac37245a98bf615d498d91768b4f169c2d4807c975b197c3328a7e974b15bca3d4ba1874e409a5cec4d316e654025c7d0af0d912dce38e90a4905f1a1c4174b518c3a1a7ca1045958b2a509258dd18115fe521c5814ad7807a4f2a53fc04d00a211fa50fc66f279d26869f086050b224a8c734499f84be02423cac3d11e8d050602881408e9b034c2ded4b5065910a62148b1b0b7a2e3c4d0899f0126470a2acc4dd205510a6214884b0e3a0c349038ba509ae2d42214c42917422eca214c4290272401a214c5bd171e13ac8038b9d14fe188c3a68ad70b7a2e3c1d3820320f61e543ba87f908522eb491e8558885310a4a4745598c2606d412a8559015a51523a6cb73200e1d3450f8ad68e9b2dcc5ce8a7f200e080c1908ad721860ab4917810920661d341248e4ca00f401c84c4b9d8b7a2e3c5ce84eb213316f49e28b8ea00f16f42758b8e973b18942de8b8f09d62b5c18b932116e6287e08491568e7304b492f45bd973a287c986920709a616f41868b1b04160c541828139248a12d43ed88430e7116f690384d30b7a2c6c1058315060a04e49229143096916f690384d3054e04fc825921d0b7a413c5a84b9da40e134c18892df240e134c9098839207e431c1888b9d163607fcab04b9da00e29fc18b920709a6484c41c90c7173a434a803d20709a6484c41c903f218e0c4496f9341200e2c6c18a9098a68340fc86393e3062a401c58d509996e61064259813915ae486c84c530d97662e8486a8b50a5bf2ecc5d090831749481e56b92070d221bb4425871d0402406c5c78739a14a2d42059c05f0e4e1edc39c80b306b549161cf8b50a40f08043838bb2a2af430c739478b8f161562407c613101d455618781ff22ad450e83b8ba4a20b17f4a4950a589aa45da5d2cba50dc5427605c919f240d42665b981091c2e04fc58d900b143e0c4472d504782ca360a819c109048a080c15682d90f0a4484811884d2066552c5c78b7f1765409e31183f2974b17ec5a84ba19ff62b5a17cc419298e491417c884b0b861ba25cec1390296))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6632f866d08912f5633c844697a700fc33f859c979f3a2c6a58e26979b04946f44bcba2f2484c4344bbb83a252f24c6c8c505be25a2492c17f02c1220e26f914c90f70a34a01486b89be18fe01f84970861158e2f790b08a8b0a9c18694a884c3013c02585e70bb609c211ec0d528d506260c48e79047a18042b182611cfa011c7238bd3031208f43008f0d1c7a2f3466f83b910d6247410e85331c9a19047414261808e391c5e98189047a18047868e3d179a337c73c83890c8e18fca788e4d1d0639dc10e853310f508f60218d311cf208f41308e8317761512130c98d17a62f3466f82610312010c69880471c8e07ac29d853d1cee38f41dc886b043a393406a82a08a8b26345e98bcd19be06244418925077239dc2a28e3d0442399a4c6cbd3179a337c0238e471cf23c345e78e3d1d062eec4c689250a662f2ca788e7697a72f3466f8189008e391c73c86030c0a2f3c7418bd307122f2c73e8bbb12492f4e0c48605008634c473c94f11cee08f473c80471c8e06243018605179e3a0c5e68cdf17760ee44924bcf83d60e342b085ae979b010c698826127052f2e1c483871cfa0ee473b45639cee0f961c394f084c3011c72380431a620994739423d87a639f20c4c0431a62098405a80431a62098406b8e7d01a2337c06a8e4d00e6011c7238e79038a072c95181890ac6158471e823d1d06194410e8bbb110509860218d311cf2306460b826107ca02425ddcbbb0c563932130c0431a62011c7238e791832305c130939c977718a40238e47008634c412d81e701aa0a845dd83271cad2eee0218d311cf2306460b8bcb273a08ac5dd4bcb84662eee73382c11c792d8e26f92b48ecf0b146fd4325864a001c19f86750cc650c419283590cea19dc294852f01f61d9c5b18bf317b20304617927318560b1c61a4bb9800e0cfc33a866308912d8e33a8325000e0cfc33194f68ecf00ec297852d0ecd0c96003833f0cea198c223832516c603241ac8c3d018e0cac6364b6396c60c9406380bd179e2f7a5b1c0bb0c9e4a92192c675000e0cfc331832517962f4465d8446864b2d8c5e680cf17820d645de8325176f4a3463a4b6397a22d8c1eb8bb696c72ee400383311776015c06180c1179a2f043268bd316c614cc9468bbe96c7001c1a2879b0e8a08621acc359018a02fc5db937707ae2f421acc0cd06b214bc5f3852924e6314c64782c7180126260c1805700aa1da43ef81bb05be16321acc007017e2ff45f58be506622f9c3268bef0a5e14a49398bdb0a6600ec02b80bb06b201342058395025e01f41a281e70f422f743c892dc8817001c19f86750cc6111a1acc0bf17ca001c5f3864d17de14cc33586750a522f541ac839508162fa423d845102e62d8a1acc0bf17aa001c1988be70c9a2fbc299805713122fa42288358931302fc5ea80070a662f9c02a80bb0a5214aca3f8bdd25ba154c3da89890ed2442c9488be097d702fc5fe83cf17d50be634882ad05f12ff604383d717ce02ec5fe464d872e19325fec0b904ba328a5f3c0cb298e03346368bcf87ae31ba007c1cf03c207740074bc38a5214ac94948f7819605d2003cbff261e001a232c46504311f461ba90e28e97097405c44658e7a4f32003cbff2a96001a007c5e10a52173c297922f188d001e007800726e21192248c0d52a0111969e58c44801f12442328cb1001e30745ff93cf196a033465e9389180600d49578c22801f12445ff93cf24f630742958cb70e962f3c007883108e230549639372801f001c3a58c1f09222f3c5ff93cf24f6306c6588c1d17fe4f3c65a80cd0a5214b41a8807927124dcc02f92c70ab61edc3948c1526f6003c92f844d27bd1d2e60e8bff2ad24f3c2488cb5019a001c93d85290a5a4e249b98351070e306c2ad815326f512460038bff279e30743a584f90922032c1938c6c892330743a584f9000e2ffcab493cf24f6119460d812711ee00d4391805f0e7a1edc3e88bc30ab612449bd86a717ce054c5e64be7995e4b2c963800f18260d749668c6091ef30743a58bff279e4dca3a5d56917fe4f3c93d846517ce14a4296835100ce001c60e803f09be1d2c0018bfd18520c3447b4c29983644325f3cbff279e307406680cb17ce4ddc6368c25a7060a349434c238eb205d460e4c1f806a00cc5dc4c1ba79630ea5e1c44d183a049c5ff93cf195e01242288c13025a497c611855b18011196aac8bfe8133039c087400797fe4f3c93d8c1d0a5214b461b8099000e119465e8cb917a64d9c0668c0706a200d41c38cb3009241b43918c1b0e7a429c9d88c2888cb2ffc04c8007183a30dc9e7927b0a5214b42328c7d18f62f0c5fc84f9019a00d41a8838718f20124836872308a21cf460693b1214e307a232d56917fe0264003866b0cc61b4c60e8c37279e49ec26f846518aa32d46018bcf019a054c39480eb18493156355820109f24dcc1618c8e88cb2ffc294852d0cc655a41a88387279e19ac3698c1d009232c465784f908c9156e07587288133178429485cf0a5614bc0e7809903c607740eb8c4918b64e1c0d24099839e14ac2978c8103aa07246314007813230740628bff279e49ec0038003180d001e5ff93cf000e026460e80c5006630dc93d95590ab631e2003c0990cd6198c3699569000e119460140078132307433586630da630dc5ff9569279e) (ReplayFast.packedGroup 6 0x228c44888e5062240840cb81ff0e120a9c420883f0fde1db43bf87ed203a4924112955321320b3c1a081e3024254dc83748e5813a00fc342868f115a4e4444b48bb807600f440948698d1e4cca408c8bb124621a460a891b0bea0274449803b007a4bec40888e48dd70c3c37548bb8bfa027445d8691123e22a430a9492923f01b404e8017038a00f401f8995227e151c449891b1e2a247a4cac09d007a00fc4959021054a0b7c188883f10721dfc3f68ffd05924bac85c81970ade44a4451498b9ffa511a4b8c685288d23b6300803d007e5412468c09d002e2504a2c8994919f0a945e948cba1162206841949e90f70ecc40648798cfa1532437d03f1ffa440240dcdc11c0a13e470447098d223d5222ac60d0c5d027622a8709013a19fc01f939111da00f446788c12252151c2b788bb11ae2fac306948712c2213c462880709b218b41fd88ca8e13027433f845510f2206c43d88ed0c1a027433f803f272200f42a7860510de21a44b0887308461364384887710a20fec38f913c9037027401e803f1036151c2a78605110121e64b887c18e3a40822cec0452a2d165618891c888ab167422a809d1316453222ac59d013a23b401f93910cfe21e446088cb131610c42248481082e108c462845511ae1f04a43445591da2304347809d0c3611542ca88d1215e1f065ff884a88ab23041a984550f822ffe45d909f22fd262e26791de92e3212c384487991da1a4404e867f0e12212c290803f23be133c2248417054a20822cec59d10723ff4384cffb11d9167604e867f007e4e4441c8ffd218e23b4460948711ae22ec38488cb23021674462481b931621e204ec09d09be30244768971204220fc3f68685013a00fc218863f0902206c358901b1319256e136907304cd206e4ad88ed12e2206c85288410fde13548f386811812027449e8c1f2491256e4ad809d181225c440d8bff2042256c04e84d911da25c4342883f0fda26343574bff91da1a1401f90a5107e1fb45ff86ac92b7027460c84d9103625c401e803f0ade44a460f870f12b5307e47684d523ce24f42be870f1281306601f8421092e111a604cc090e1e0272604c81b013a23b401e803f00da01bc60491290d02153c2d986051102183426c887312c2475c43744d9807e108c26c844898133064604887b90f621e260cc87b1101302604e803f11da25c493a8bff8902137c2184971813a137c40d809d0c7e251c80d917512d125861cf84d52359206e495809d11da00f401f806d00de206c48d9129182a15bc2d989230c1a21fc26784d91222479c8eb890c90ff1a1401f84310c7e120448695210d59206e04e88ed0d0a206c240887f105620e49898923228a4084434487fa02a23b240dc03f0862133c26c891123ce17d436e890d108210843fc844723ae138c32f891f103611d204ec09d122a30644b888ed11765304472887f09a643d4488487f8bea0a9416f94510dba21a441f91450fda4dbc491409d9812308c2b78971183215cc43f8c1f22f220e47fe8961228a02724b0c57d249e23b243fc06b007e01bc2188bff095a49344b0409d9832307c4b88c23181223b43429179107e1dfc2b9856f013a493443f88d1032e0c44155c2df054a0b2204ec06d00d60bb48bc883f0fda16142c18015021e0aac04e84dd13190aae430900910dd02760cb9179107e1fb426b803b006200f4a288cf11b8e1ac471b82a50556027408b8483008a4612611cc2311da1b9c8a287109847302460c8971180621cc462924925de4baa60fcc091806255260ec4cf08612e6e5cd9352981323b44b88c190d0a14c4373806d00de45d486a92ed158642bc09c8c1d183e45142da8c08983f306447688612982434c4324c1d92e223b4561813921aa434c60e830f088530764768ffb116d30664b888ed040224ac26b91df10723ff47fd88da92e323b43738c19183a25c260cc8ed0dce306460ecc150e21306e1fd931a9833246c8bc88391ffa23b47fd88ce9813250492687fa92b725942be895a929f0b1c1628c0891db23b44a78930982f01ac01f806f1831304e6f782c71f29253e4768c171346253c4d38c1d182625b4852883f0fda306a60ec06b00d200f401f806d00de15bc2be9129221d306e476894f134e4bac46f4c1791da305c4984c1988624bcc2244c1791da304c4b684d511da253c4d38c151322491446f82a505be514260ac03d007e1a04300854e9827406c4a78c0389ba2ffe035803f00de53842184bd38a42208a4a7c883129d1e7e20c879f2411253e5e988ed007e4e444a78983002a01ac087806900de13bc46f81090e16268c498841507f639f25fec21f1e4123e6035803f00de197c47c498ba28a262a3e9c7d323012fbe2b7912897d717ac2fa85ef286e262a5f4c03f0b392f962f786e291f319b435084ad088d23b6476803f086201ac03787030e0e23e2476c03b002a004c01f84dd09be23b40ab814d0632462c3338679088e01ac037870311f12f2e1fd8b9c91f353f425648ed899e137c43d815121a623b447c88772446232a476c4cf09ba1c0c43d815121a62f945e588430e3e20e481f90c702de13f42418be911da2f9c912830f10c123b6a7e88ec97d353f449a4be7a1f21724ab04be5920622144b4892b027e17f4187904e97c317ec8274bdf82d238ca5eeceb3058e3b625edc6790891)) (q (ReplayFast.packedGroup 6 0x4122384c01327b901a61bc80688bf30cc41b983448b9700cc06487248a970dec01c80cd024a1c8a26cc033017a1c62264c07500e616ca1dec6b70d8603e21dac67f08890b9e1ca82e687670dec1c18fe087631a24241931286171fb4890868b05be4bac16a856f28010bde1248f5c85e30fec8c090c70fc2532a164c28d2452099c838805a813b17cc0fe8277044901be18581ff054e065c2fc8841107e20e43f7876d0efe40fc80e82252aa6426416782f706fe077c090855a80db0a9416f921080d7004c337867914fe526c0174069806e49a201fc21104d100f618f88d88077004c0269132806300e41dc837b235500662e685dd0481005e6aa82491d91005618682f080271364018801313460054483835f0062004c26c89a3013a22c400b888904ee00544838203061a183c420876d100e458c1d98990802f005c1399402802f00c404e8013116200544838203061a0a9c26c89a30bde183c035806900da01bc00b8983126200ec4208839207e0bdc09c80190c0a443c3cb839f099225b200cc0310bde0c3400b8983003200ee01d83b10dc9006601880171306210440380310bde0274458860f00d601a401e803f00da01bc317856f0a96443c2be870d134d005e01885ef013a22c4307801925c9005601884d90026268c2f7809d1162183c00b8015130624c48bc83fb0e91006642088070c620fec498401780620274458827304ee500c44440158062004c498803109b2004c4d1809d1162183c035806900da01bc38689a7002a00c426c89a30bde0274458860f00d200ec01f806d0542222418881fd2042319c7b98cfb10f6210200ac20b26fe237c3028819221d004e04e8013002a1c0c45640158026172c00c827304ee1c0ca01888480270ed400c8273013a01ac00a8013062a500c9f1885f021e225c1889021107e1dfc353809d00d600ec03682ed111e0a9416f81090592087466c40138b96004c04e806901720ed400c827304ee0c54a0186a7013a01ac00b806d038a0bb443082df07790ed62e585ef003209cc04e87090e42224418693ad28060ed2390c5ef04e600ec01e827725f608e44324709813a223c97d88b68c7f17bc97d45cb89b21c0c214809d1152006403580690026005c03680b9038a235c17682a505be1a2c1de831511fe0c3492094950f261e1c46843bd9ad609247a6401989b2027400c85cb11520c5446b88ff054a0c3492083bd0f26234489081090d2e0b5c16f87030851172e38185ef003202742e5863f0e0e0c5444f888f11220a9418692031806226a31fc5ef25f6183c04e801700da0c540e288b705be1a2c9f7930b0d9215bca0745cb813a22b497d83151205006638380190d3223e200cc6230026027403480b928b650249f184d900d600f401f806f0e0612b400c8941128e225c460860f10321c248498bef12790066035806f095a0054087806d013a005c0e287210832006426c842911ae0b7c2e540198e12006403785ef0c7e210441c8807218e12c41cd85c1212618c42b783f5073a0fb2390c98d0b962312384c03f183918fe01f8c1d293d172e0848e4b064e394226cc70b007600f4409809d00d6005400b806d09b2221418881c505da236c60a898f032e04348a744d98e0a00ec01e8813006222240188311013a22c40358069002e00f4036806f038a237c17682df1e4a3d2c0cb81b5221e23b44cd43bd8406203a1dac09d040607fc42f43418682304a1d9c681007a00fca1b854d0bd64f0a1a0c2c10ecd00c6018809d007e0d041d988391ffa224ca43890d272225c449543b38766133ca4f803086830d0401886290dce1c441da8031077a521c04e803f2722225c85c88c0877b212c38e9178876b0d04018860d0dce00fc1da88530cfe4e4449c896117d225521dac341013a227c1d984cf00621a14a4f898b10710ece1a080310c521b9c38883b3007e10c42408341006219fc9c8844908460ed4a438939179624d21dac85121aa1c7c971895487670d0401f8915076619fc9c88449121a108c5d7891087670d040188c1712561a0497f891a868300fc26f843109020d048a680310c1a00f4495887f24ea15bc894891a86830d04018803b293e0ec626789248683220c1d8901b06810ec644183b10d02137c018860d12c200fc218863f0902251c93a893c8763220c41c8ffd0062183460c84d9068225849a98946868320e47fe803126a625a2018c031013a22a430a8811068225d48bc88391ffa0ec487f894087630274454803f272225c4214434180620d0443589408683027401888a90c2a20444b0901b12c908a618885fb0a42065c114901d0762484c420876d068220321d8c3b1077a4e2c2e54229862217ec3f487f10f5620243b7883f04520ed49094031982a22ec408809d007e00c41d9885f11460c4481088410fde49242b787091136413444b9391249a22b4a3a88a48e1300ec26e814b02bd0ece45d881107661c84425871d214a45e43844721a1722182384c873203621da1d9c03f0766408441c8ffd288e1a14347898f272224f21d9c31103fa185440891530e4221043f7870907664072384d15310821db440881fd0bf6065c1144031902217ec018885510ca1c2447e4855861a43da384c5210c2a17ec0fe902110821fbc3b6880d0622065c80e8341876608a2018c8110bf60274018885510be) (q (ReplayFast.packedGroup 6 0x4246d48e67063e0b0c72b45478a8e4602157c567057a0ae42198437084219e420b84df09ba26144c0898716822e04563839f09de4a5444d91d122ce042409c815102a6051c53787d71b5239fcaae8e3319be39dc43d91210f86049c1be807f015e000c0c0845b02ea06bc198875505b20abc389456785721374210841709be2cb45b08b6922fe151e3ed884321490cbe1be8344857b0ae421084df09ba0af45968b6124b22da215ec2b909be137415e8b4122ea2e0215ec2b909ba1a5c55e869724b22a8a15cc32f122a13742108417099e0ae4495892329be2cd215cc32f09ba10dc210841705720af4348868f154a496454a42bd899e474c15e82bf0ace45e441f88391ffa1ba42df8823054a2ae42a38ab48acf2cc42a38b32857f2204a4342bda3a62c845ac91790a8e20e45ae8ffd21150ae61978421082e137426791df10723ff415c9487057a474c48d42bd865e133c8ef88391ffa0ae4a4390c70842105c26e8691154a45fc54a42b9865e1374210866d082e137c15c86910d1e1c2c55642b9899e477c41c8ffd0a62474c90c82a5057242bc3748609156e159c83584ef05770af415d82bf1bf10af66e782bd1e6d0ae6267921923be21043f7883f0bea15bc29b8931057e0ae43668de2865f13742108679082e137c1974931a3462f4a197c4cf12621a3c1978b2f22ee20e47fe903f288e297c49a91d115f124d6347830d12f124c65918b570bf60e7c36e8839218e12c2495c68f16be248e8e78baf24b22caa48fd4211331163e2c7947a922b137421084df122a247c34284370cca137c26e84cf0dda213442587ed0e3a477c8bb949f165e2cc45998ba51079247e5ab8b2122f220e47fe891b9ff62a9248ac4cf082e4792488c49b092e080231ac00d222e18d42b643af8be2201c1d7880c921b0c1c96a867705661e620d8c30d03611bbe47e86ed0dde1f6c92e49078c0a39a2481c035023e032c38c48ff84220c4c13648fd90a2210c269925685e7196c17948f9873e429426a932c91db022c05548e584ee4fa2460c0330072230246fc4d524c10f162fd83c491b717d429c48d7856621fa468c0db05412316a618e60878b00cc01c839f09aa0f12460c3fb078122ee26e88a6916f00b41a840138026401a2d3c0130b4d050600981409163004ca9348ad802642823ccc0130f310dae009836a9153004c9ea475f80261d7a453c0132385229600993549147004c81e48a180264cba44fc01323b5226e00991d88977004c25d4897802649b244ac01324f1224e009916c8527004c1494891802645a2447c01322712226009911a910b004c7fb420d80260832441c01321e121fe00990b290f7004c85e487780264252439c01320b521ae0099056805f004c017407d802601f2432c6152911218610f821b1985217e10f821b19e9215697593051055214e2fa90b0906b1b54a30482784de4a92412d4a712f52066312861d038d204e009839522111d3606a874c866701241994015854e00520dbc1d5036d204633c8a1e8dff179437f4069809201a2178c4d105e11f4636c90e88f2717f4aa2474b81aa1d2a11ec25b047910ae215949a8ebb13ac5d045f7862e17da018c3170061062602281888e4b0a6c9d4419586f2065237fc5d523511bc635193248caf174ca3140978bbe025a2a9c39718d500869e7802088af00e43ae4031840e440a005c013073207d488d40058772001439880a10002002c0184333819a1f420d8c71d20460a9c81692e4820f25fc8bb40b1809601441f580b1020e13bc1d383ed1cc2186430f81b112ee22ac3fd86f110961c748bc89268363041c028804b07d613bc1d383ed0bba39840d888a10bde115c97d88fa8363012c02880b107d6041c27783a71cc206c4857884b0e3a45e444a93d90272052c4748333117d115e0a58824836302c4083805100960fac27783a707da187c49f948710961c748bc8920820f041c81580b10362244c210879312d6135c546424d8c3e50820d8c1070162134c12687db10a242bc7fd92350362189c30f88a6836306c4469424d8162041c12690eb0db2012c02887f100c2013409c84571aa2434c8d483230609115e025804d02c60594697424d88421e4c269824d073e115c48286852ac9115e09f865721f1093647481b3827e513432b84570e49041e81580b1009601444ab8917020e25dc30c83ed036225cc0d988a121aa1bc20d9c5e7052a4592083c04b00a2041c3138e6104c2179c190916483631a8ca104107802640ac4ab801d0036007c450810712e6187ca4c4107904e1bc2081c42109360ed2058c9331022187c4ce8619134a189c45a885d130e0fec126902b12a6135c028804f0082012c0268e7b1eca3fac6c68103020e06cc0d8835506ae02c441a424d902218644d285f1130e0fec30f899d0c4e22d4304804b00a2013c4b784d1073e3d947f58d8d0aa6093437f862c9023261c025805107d6018c026806507da0e6c1d3893309de25bc268880f135645e441c90c7096a238417682df1ada05a472a480f80a2013434e849b1013108423d47f18b9a174c1f647e98cbe199423d4797861a40623c9c051009a126c34e847a8f0f049c09286b08edf13cc785476781e2426c8cf43e787ce52da3a4c463240111ce096810d022211cc96d47258caa196c92186ec8e47087c64447218026) (ReplayFast.packedGroup 6 0x266a69acc6b270534ce74d81691c9534be27c8f8899cb083c10381a299ab339466a4bcd93fe2f320ebcdb11d7e3b5c0eb8d089a3f0e643658cc30e21345e9f184ac972b2e541004c23804a00a40a64233846650a208bc121023e045c711454b82ce152c7284c1f9846307a689d3bd029916061bd83448af316242c08579174d262e025898a99ff013c03e47378e6e4a3a672cce502ca058c6874ce59b3a05a46894ccf9b763bfc6d98d9d199e370c6dc811b19c932060bd8c8099cb078c0024ccb999603140668cfe999733940648ed082fb05f46a280bd19c933066658d170192030c6604d1799d602f46a74ccb818a033405f8cca9a2326dc66a4d099da23b5c71083830b39341e6c784f71b29340e0b38d6699f7049408c8da099ef012c068807c934726dc4d14cc5a4fa101c6b24b958aea2e52034cd1f1a6601a4695417d818a02fc662417982f205f403e4cf5873212b20accb510c3a05640174cf18bde523a0acc08b1eea056266fd27f22a5039605a80e499b314ec3034cd787f61e7266acd111b56059c6cd4cc78182353a661c5b316a201f265ed3b507d532e630388ec996f059c70e4cb5a7c64802658c451226132be0218d2a92ab08744aa4cad8182031c660433b86761122655c4ad063e4f8a654c4ed0959328e0b38e82993f059c6d44c899912345a647c119024e369a644c1671b492fa60b38e74979f2f3c5f44c81872a146420a4c7d99ae33a41bf859c98f7035c5d04c798c524a92121c243021d000688e8001013d31be9af9361072a111a636c471022531ae19683170e21318e6e1859d1c69318633e903698bf301462f831f1949317e63f82c31931316e1c5846718ab04bc2564c538bc617641f74c458daa1b5c2774c3784624fd2614cc29186e07840e98f50986f30a47a281d71edd30a60ea81e303be3d22611c1d703c63b0260fcec903aa3b9260ec2c3058e3c9a2a5c04319ba39ac73a8e6d00fe078c9f3911d0a95306632f866d088d305e12d8c1583ce0712609ccd50586340a604cf6d1f4218ac7d54c0389064822408c2b310212ffe351847a97fb47549a848d785be06d449a42e185c20b5c08e86b08fa30c4c8e887d11fbe235a5f7c5230aea21525f5cd491d1205a47124be99c2e3a2c0b38d3a979f2f3c0b281631a5126de5ef89b702c634c25efce93136e354a5e9c1210e512f2e1bd8004974b0d342a64ba1871e10525acc33d005d2a3609f90c7207e47d47ff4a7f8d2e106426a936a943f15d499342f9827e0be2098c13101c21c2250bc207142b14a430285e88dd707fc375406f90821fbc0379248942717f48aa480b87f60e7c3188817213e53ac40540138096004a508c38f257528263338679088127fe0918127025236ca4f9c5d90bc60fb24f8c02301710256047809504d9279e06b804b026a1c224ecd2db26611f2622880e90f91271e20282df085126de0b28bde934f01dca4e49a39a6a3a140b38e10933704247084979804a25e24cac18b039126464e2810913e1263e7eb8f3b0a663f3a4c6c18b0ad925d615389749317035403e49838e0613ba4bfc543260d25e601182b492eb0a945444973809e07ac03e4941830e06a242fc85f128125c62e985cd009601441f9496d9a1225a64b4821b044234024b4cbfd19ed259611089558a661822150c07500f60a824a3c69d2a452506799821d1a0d21864308d57043a331a49ec3fb163924e60d689358d220b52498d4910d9124ae07580e91c2d248e70f81671a85246e1528a84922b0a94549426384c60f342f4489b8c324d1a43ec30d2a8120ee09c87dd89ba1d561d393d88ea73cc47c682c51be118263a98a17138e21f43aa860913fe137445389d92982285438589e71426135c8f046098eaa1d4c50b89c70d22182450a870b14264bb44f347558ea6285c4e3887d14121c3426f8a152982276445389ff0fba279a304c9c70ea6285c3aa8691201e43ac09c8753142e53044ec90d3136e182485c47dd8ea6285c26a90a523ce20e44f98ffd23ae42bc5084743830607440cc874304311d4e3a9870714111d4e38287dd13b21d4c8fe8839218e40fc41d83170dfa26dc4e3922520f627fc09c93c49077226c3828703142a1d4c8fe883f0fda1f0c5098483107a47b42b78a1128761a7c1a9928128b627fa3a9c4cf09a61d4ca8589fe8fbb1f7418a883b11374f8c4f9483b907627fc18a8703142a1c14509848323da51c4508483b862a1c0c50a87050eaa47f441f883910861f0c863871f27c627cc20c8689090645ba3eec4d713cd1d5626889e68ea7134c21189fe8e6b077c893463389fe20ec371460990961c7485289e68aab0784836444f8d121fdc3f6922d0aaa113c35645bf86d20fb22dcc6132891159e7e08e05058e3d0a2a3c933134a0fec4c344b385be1a2c35844378be20fec31943f18b7a02aa15ec39f09a212d215cc0792321093612682bd0572105c26e84cf07e22cdc551936b15d50fc61268567057213741f8917516050fc615e8417099e0a9c18685b8855f17c41fd94fe849b159c15c84210cda19e426f84dd055e013402788e109de47440848e47049a4eba157c89f055e159c15e82b909ba10cc21b84210cf2105c26f84cf09de4a5444d90130272054c2df854709662a8c3eb87dd02121f0c3a98e7f19be39dc22d816d07e21cd423545bf957a)))) (q (q (ReplayFast.packedGroup 6 0x46dc340833882b3054c314856d106e44a40ac88350aee2fa468783751b1515fe1968153115115de2bf85870aee2e9a3d6c0030dfa285419681530f5a309668893828f5b18a4381870700061bf46358a15065a036c004815317b62ee437c86d51a2e3094118822d046a0a5c46c85e90282347c261943b0f5a34741b88159106b44a441a8cab19aa51b40738c891a061ca439e85790eae2fa40ba8d9109ee365a68ed3c128d930963148c249a2f000c37e8a15065a054c688c28d1151343e5f48d909a0f4e0c5e74a1580061bf450a832c99ff3e5c73682d31eb533a655a8ac9159a134c8f64c2589da34f250acc2500061bf45e7433981b60ce401280a724a60a844d38a150a990ce69fa8c372221000e004833902a62f64001831f23c5000e004833902a62f6400191e297b7199c5ed40038c52000c06e92a4800718a43838703064234d400184079e16363c0b38e7c80070ce40a98009062a31bc22486810c521c1c38183211a6a1bec5ec917d080e0fbc1f585d3071633a46558c1f253e18ac0ef80030b6a54f403992ad112133a6340862919d2343c2da9557257d000e6518d1d1a0e000a637c427084651b219cc7070e060ce418f89a298d70e5468b49a3826a0bb403d8d16880318a42d58d670af23b9219cc70700121c0c36a862902b610ec2198c6f08020ce41968c6b1a6a1bec37b831507de177c956867b25464efc0738bdf131a08bc6558cd5253e26dc4d18d1119fe077c1bd8728899303ec43b4339880218a40ad843b0e0e10cc6378321051a1df49c1862307de0fac9f1833915f91006314815b08761c1c2198c6f00121c0c36a92871aa20cb437d86f707de174c2ef88ed0cf601cc13791c52976343c264899518524a7c4db822f080233fa40ac52d1029354694393f5011a477269ec2a1134e12b2687c62908fe34f467485b31a1e16aa69ec399072a11fc674422f9d5e058c73e419b846e08bc0cd887f0bd1343e340933e800705d43ab873d0432000a684d34329de41aa681c2191a8533a6674880099ab011466a4cff9a7a059c70c4cfb831600ba674ceff20ca354463e4cd98c460fbc1f583a506dd331e0668383224d33166518d1d1ab60b1c6bc4c63807203346c6455b808a156a4c6c0cb198920d606680bf02e62e546c848019ada36ea23fc337198905665ee880080131c1c0ac400385860024001428182c63aaa0ebc0cb0501056621e8391086a10e438181d708fe345c21c8435072210f40eb86290e0611fc054833f000e1b5409a832d02b236a223fc15b067e001c19086fb18c62634a8193ba83af075c381928708fe09bc9f18073067e001c21e84350e0609bc41a91c50dfa0c7c6638d43193e343a663d29f02ce35dc661c2c31a3532ae08f8cfa983f340c726447f887222420ebc70703ae09cc19f8007087a10d421c87030c5211fc0068c1f01524ab40ad805b18c60cb409a81f71a3d318e36a86fd062a1bdc40c84c527f9307e36a833f000e18a423f8cd90e0610d431188ed04de52d426481d704e60cb463586fd0de111fe0eb8273072211fc0f081d920c2419475e8135268602a4439447f83ae09cc19f8007087a0e4421a84390e0611fc054815b25a6263419681351a2d263636a83150dee535a23fc62926c2075c21c928711220cfc003843d086a10e4381807304de11fc350883508be0f9440c91c50a91206636a85cd0ba61c04262831502b603e4a36447f84de1a8419b847f0dfa3bcc3158c62866f033c66341d78e0618a44c6870707224d8419b81d7001a3ac40ed92c51d95075e02a81cf03ae4194655804f026a02a403e4337839e0cfc003839108721b5406d832702b233fc969815b1152307c0318089051a08b411a8819264617a419b802e9957015476b81d7268641724c6c707131928560fa8cc2931b2854381862926c232ac6d88d09001a2632655c629067e001c21e839108721c0c36a80db02b236aa50ac703195618a400680bb02b236c44c6ceb1058e3b320acc33f000e10f41c8843508721b5441b832103ea1a7c30e905502b622443be85b501f208b411a834d142a05641ed898c99571c1c1c8870319d236e47658135195533a66dc8ce91b6136e61c880bb067e001c21e84390daa36ae4488da9846208b411a85492776188c2f44da783c207640ef8d9f1e5d1366021807f00661c9c26c873104ee027a6cdcd9f1b35318e63183751e11368e7ba802e9b4314bc33d4d9f839e4d346144d9b83b6078c7914d8d86f6449a6b8c1e10b3935b66d8862b1b8535461fa8c630c563422690cecb0c563b92674c2c31d9925e64bc814c8e6f00dc299837f26c5136639b84d898fb3bfc2ce8e2c8ab701240238e4488030dec09280cd0802335463e8d9f0ab6383a66ac0470086348263ec2c51aa11006066859d19a9001600280539ace3b940ee8eb2800b0fd477f800500a61004674400587ea3bfc6318ccf022e31f42ce80051c5133a66718eb901920012200c0c908020ffc6778ce90a662ce26b3c1db03c63af26b2d28d03da519c9fc4d57809e079c03e4d439a8638dc1638e4e97bb2f7416182c51d6935566aa8def03ba371a6aac1db03c637426a8c2c11b4520064008db3058236ba6a5ce5902ce35c26a4c1db03c638fc0b38d5a9a870b0c1628e3899ff073c67f8c1e933708041fd93e3166a2ba45508b2b027e) (ReplayFast.packedGroup 6 0xc8c5bf8bdb185a02e48c58096868314041a08f3e8a0318ac7b8830d062220dc4ee4097a50e057ca978029034607246148097000909b600181330a360c8c19583db0b6a209c13792b123720e441c5837100f64b0c0b786d50902188c5bf83ed0fe2451c2f383a9230623b413685ef0356072c0028c290a02133c0a88305142a527c41f88430fda1c7c27e8201172a4baa280cbdb02be404c0a68097812e20d441b8897019e268a1edc0030266146c2da882709020f6c069832b0e060c8c95892c300f60e448dc850102aa08e4684857f0bee4e4a280c0d316fe53bc6168bdb017223642fb81ad03923424014814d000a17bc280899b05be1a2c35893c9105a51cc36445019336286c54d941b15390f6e38180030266146c2da83db087253bc21d843302aa1b5413792b10656019c03d823904ae1bd445843db8e062dfc31180030266146c2da882702de120413792b125860cac191803100f60e2c1c891b90dfe0fb43f88bdb29de072c80992ad047e063c0a78b0719fe0f6c67485010fc61c7440c857d0df6477a583cb070caa17bc50a899b05be3e3435892f7061a20b457d8b7315c52c1e2f78a1513362fbc16f86c9061a3e324cdc201133620d437d862b1f95285650a8a1b25f62a1250dc3fb156645d45534a15944e0fec5164411846e104221ac435102a0d424d1cf231efe0b047b74897868237442ce8e3e906f15d4a0f483584020fec1868ae8812f01643158096904f000c19193e324dd20667038fa305863f0a3d6c30d13b91586017887b0679000e2b0874900051bee26984d7166916d63658cf48aff4fec9fc456180061c0c3838c5b0ac21bec314857f087610cc90093e50932177c9708b068aff4e540ad4561996a000a115cbdd1b5e36cc1608db4800b08ac0028df3058a3cca2a5c88f065908ae00282c30582372a04bc3411e7100167948de7058e3e3a001c703000a000c09a87ac800718a436a87030006001404b86fd0dea20d4623843b0866055c196928d03da359433d80f925360e6429e85b3030e47145a8822b112d0f6e5ca8a89061a3f0a04bc0970efa285400280030e060f6c6124401852e0cb21edc161065a10ec31483db03da4fe40b0802500523f7c26e814c87b70e6487040978e0e025a12fc035007200cc66940978dee1bec50a800500061c0c36a8629188e137421d8433062a0c5c0ab8ba7012e097c1ed83992a710f6e36a825700e6467c1f7425f872a4a9497080732a7a095e9fc929b1b4105661ca8ca8803307a44ca40058e06001400c850907b501a612b8158800b0064381862910320012004c1671af9001600c86f90dea1bf428480030e0618a40b0843b08720cb40028399106e16d4888854f0baa002422f8561281a34f2004c161087210ec2a785d3222218a42b6823d07d900160ab8161087610cc21c832d0daa13744d18005225200241c58cbb08be15fc33d80f900ee0f8c894816109ba055c034940f031601441b4802f028e25e2034c36f004e053480088271a863222004c32d0daa18a4a1d80091cbe0f7c146860718ea097a004c0090a9635246b540099956152c64480091a0601a43a040058c52100422f857f07c600142da93972222153ca868d3c800b44a40028ccf1dba359c63e44018c5210041cc88370b6a15b4888854f047a1fc2200d129000a50ec667840118f9268e1928cc10cf603e4025808f07c654bc15883df16b1267e0248cae80133224022816701d200246c248279912059c0748c711b09206628484ed104d045e08b8d9d023636ca379ce9b02c6392a2dac3990b6a1b4403b857e80331c0c00c86f30e0e268a39bc57d14351bce18f80198e0e00622bcc33f000e4eec8e04577839e072c614455b9b4e366a12bc0cb1995056666580cf018e33aa00cc6f300061c0c31488190efa16ac6128c4709ba10e419682e718d6006419686290efa16ac0ac828d1cbe33120acccab065a18a43be85ab0daa181c2a58fd7019a15dc0478e5f047a095c8be83010cd605349ce80e70ab605642bc8d551a061cf43ab817507f63d8c9598fe88af303343948e0c8aef0334655929f1b0e33346a48bca80330cb42bb8019280e0a3472f83ee8aef1df42bb8579172a32ac19686d50c52181c0b9862323c64f8c335826f1a7a3dd41808291029a00a407381c918e2267c1ee855b0e5237f41fd8dcf0e6e380a638cb9502e615e466a800898d700147794c69806a00dc0198cd0988f000c0b04c258006055a40cc6f70df61bcc00186d50c520c8418a823910312f060038239178231a46388965188d20660b0815709ba10ec3038c7527f91bce38386290e06309440c84390de520663be86812252153c96085cd23dd1bce3148703184a1df434088190de644a4224842125811bce314877d0d0214a436a92a727c61bcc413883125824a0c2a448198efa1a04294866f0cf24f8c40c92c10a91309600186f70daa0c545d3c6810a52058495e86810a5205840ab84dd01f225e250ac003106b10e40b047ad83de0bb22bfc38b22e500265ca8577191205c439440038012000c383870307b713b41d9c135095a0ce603d82ec8013000c37e8a1502a60cb4612800882b30dd41d940098f5a01dc03c80030dfa1bd40048a1502a62f6c1968bb90df21c1c38186d50c5215fc118822d046a0a3446c82e70bd2130c1ed81590396)) (q (ReplayFast.packedGroup 6 0x35426c7c32d026e223a2a2cd8f0a8a1dbc6c381608a8b15142774d9b87ca510c4184d9981d2543a6c7c5451b32363c4d181609b1f15146c78d9989de1dba6c7c54509de18e432486031b32050c0a39063079a31ac6c74d99853618e46cc8d8c9b1f10c46c88d8e9b331a046cbcc6f088936461c793ba9b1f10c41f28d2c9b1b180c9ff8d7d08611afe3138a168d671afc359867a9b17108c1da4d8980ea544a2a2c4c71b121dbc26083b50a8a1c426c4c1610a8a268a6c3c0dd133d35de08d8e2e9ab72cb40848aa29a9f0a8495d49a3a6c210c22a2c8a70a89112e1088313089522a61c78389067915ce2fe94e4841b18641d38603041915162b98545115115ce2638545074e18646a789a30ae616da6a7cd4f0a8a15cc6ad831f1fb23f4c27c8ef69ab70c6c19649a38c320e9c36b86011af2268c2f44d4f8a8a15cc6a784d7061a0c444e845b782c210c494383e507d915ce20988908a8b0a6c8c48573042e108c31486d7074e3594263939b041222946bc85451ef63bb47e284f9024e032c7df8649079e0f5c7e58cf503c20e1484080351bed151630c870b1a9e19241e7854509ae2bac5a493e114a1151626b84450cbe15946ad883922a61b7c5a18ae3168e16dc34385449ab73ff44378b8e8ae746246bb84230dae0e9c6b284c7041222946bc844527361864385865f08620cfc1f28161013602a437f83f50c9215942b98d5b1b0e45e22b9d14323be15cc6c3c8410f760f022b9c30d0d9215cc5744d7da6064d943284d77898e359410488a51af235dc26b830d15d535e6340834d239535de6b286d709864e6c30c870b1ada197c218833f07ca058426b86db0152356c37f86490aca35dc857941e9aef213c42687ef0fda14e418682c10d92465c5744d6d884611126adc30d15c512e6306903909711dbe3b78d5a9acf19fc8e54d5b9ab63c426aac6391aa9353e6a784f509ee3ef26adcff109f23fca263c4230eaa131a3b7cd5b0ede3c3a6b2c6d721b9356e27a84f71fd935563218d5181ba23b247ed1810fb623f26a7ceeb09e63ba269fc6391a7d353630190b69a932e6458294c1157d2b165868ac7173e2b145374d4583c207640e98f1899d733ac6644d3b9a76092474b4d4396fa135459e4d41a99e4072651cca315c134fe32185e88c6b15040c286349a7b308c9ff80f11b4534de26b84d3149134d67098d3702ce3a1a699c399072a1942696c61907e5340606580c51a0132ce003837f06e632ca695c6851ff60b7c9104ac585be2b12691c04b00a20faa55ccaff14c653ec55c4d218c324c7268fc367005d34763128211103209c268bc5ef219d344e7888e8102ce3652688cd331ac5343ea608a2c9a170cc41b9835c984f21fca0b4bdf8f220d725accb5917be34fc0b38e1a97bf05940b18d2a924726dc4918bde97db3104613816517d92f2e0648bca904b18344124cdfa7e63bba052c0c901492f3608f8bcc936f04e44db46418bea337a119c6410465245615389148367134c0d948e58be62392413c827234d0cde0658336974b1a045d24c8f823e323a67dc1d11d310b9e28b82e6920f1694483442b874a10aa67cc60f245516a630585a886d71a8c1b54b97972e337267ac049008636222f1c5d90bc60fca0c5c18b03f1156e6cf855a99d7092467c47558eaa13ba674c3830b192d36028802f10f60cd42244117822e2d32672d4c11569338e845908f08a9338609281191cad336e7898ed50c563c2a669ccd3019a032c7c34cd39daa033c7854cd183420d02667cd211db9333606680bf1b1d332e6f08e0d0c563812662cf7d1f9a18ac7e04cb7829613ba65ac21b043e338a15ac68f0dd242d422c418da77e0ad40c6823a995f0bf418d4cad9bee37ac1608dcc9957047c6f54ca98d821c42483c1a1120d328e26a8af898fb01449d9836919f5307e2f685f30c112d365a68b468a9b4d2c2a680ab004a15fa2a7c19f0a9d2856670816319b5263e50a8f1284c7098c04843b99f760ee4685498d983e3b520bec98d02f9088e4c7822298e30f949dd83ec98d70d040cf850098b71a0430293fc988f297c26a8a4a931f263c6ed82c11b892f5ea378bd6931b032c656447f931a11fa555caab188e059465b4c479a82058c6964c2d83aa3d62614cea51afa05a47364c25a706057a5f7d2ad07d92f7648b84d512ad2e9e9a782b5031a09aa5cac13f23752d666a68e2b02d23a32583cb0702ca058c6914b079a8a05a47104aab9c5a353c0b48e8e85ef0bdc7c14a1b8c161b2250acca31b31268e10788a4933f022405545cd8b9a3bc2264c6770cea13224cdc6890d161a1c555498f84460b1c1618f1a916301144cf455b8ab6369c78d81dd1edd225e09a82ec90bf01ec95f4837a0ce30c45e98bf2906b07d44c542f785ee3602413ccbb228d20660f389948483173c2f082408fc708b411a85e88f13173c2f0823e8b9b3b343158ee88b6b174c905451b8b9a51f2280c87b0a01045e2be85751685025e65581168007000c194809700060c8c9f145018d021e2401743dba782344a1a0c681259d025e381809684db21fc1f6409784da000c099851b04de0c8c19592b123720e441b8807b25860f6c2da88270c46025c0aa81510a02434c1a0912926863394134434183560d047c0885f131e1822280c07b04de427405c802503460d0400240978656) (q (ReplayFast.packedGroup 6 0x8ec413815717822f745f885290c1212fc09c852d0e22000c4f58ac31405209e20584df180e17842e7823b104e102a603c39526bd29b6205852d0a5214ac1cc8a6d276e07c463a4c019b7a1c425fcd287234d2f762968007067e14a4295930d17f2327408b8b4495fb2f7489284d7122514b65dc8afd0a5a14bc2948155228206a463a4bd1800e14a465f8bd112ca315a296c52d15fa2eda5fcc007189a14cc64e4bf782a6132257ec6cf081514b65dc840b0a5a0e54294852f188606a43c4870b26f10d66003803906b22fe4a87908117ed14b620586cb000e0cfc62c8c3d0d9e00e4294852b0a5e14b4331855b27222bf462181a9034e38c40f282170f1230ec053802f01ce20dca878bf917ee301c9c68c009887102c3678c7497e3086c10f8bbe904f4a1c4134119823e04645f84c3989ba13ba5fcc11f024a2fe2615cc2b18724c843044c2f809a012c5eb4bc78482001c2948c4292ab001c2948bc7189a255464e4bbd86b230bc0638bbc9b9b11c40884c658a5e07ba61ec359187a033c6174c4998ca48740ec8c48988730ac61a8bbd12ca310a632d21d18c9231631388c498ab019c0308414981b175c2e78c549817019c0328a6c82373034618811b1815303608c81251819372e211917b1ad934d66228d3483b7078c0ea81db1e31351e0928d4698ab118c62a4dc990f611126e3c51b047216d484281a69b8b28c451484831459351e08d81291c5d34d686d84ee8de71bcc7674c559a663152692cd351a4a351c0b48e229a4b05940b18d249a97352c7724dc39db60b4c7624be99b0a2fa477d433980f20ce269cce1502ce34e26dfcee71cb6058c7504dbd8dfa0cb26ddcd731cb605a47504d9fa3ee0e4c2184d9d893a04da6bbcd9f1b3a35dc76f4db98a3616d41f64bff86da2ffa6d9c68526121ac256ac68b15a936c67c68e5b05a63d4a6d7c681088d36ae502827714c9094630a8250985b078c616444188f60f942204d278d3a126c6934cab9b5604946554dab9dc204846df4da389ea53e26d0c67908f52b563438ad49aff3d4c7b882491ae5022e20584470cc2022a44acd7f1f8d200623b8051112917362e68ccf058620021bdc37b1b423fbc1bf8fe286f70e041bd4bcd9da61aac76b49ff979a27fc6d14da9808a39026cfc1271b3d369e7d98f8d0d563ee26d1cedf024204946de437b86f60e0c7f34da186fa0e147f24d9b806a00e47014d978942127c03e4d95808e010c6ae4d8f983a37241608de49b1b07c40d14a718aea15f45384d83870241b2249c38109251f4e1fd87d29b03120c2594d7f9f8213e47774d79907a4cac41685bb21f5328620c8ca09acb120c8f64d458aea0aba696c04b00a234b225cc4190971350e29186132a2933963478ce49a4f19fc3694ce58d2233922dec2990b79089e2f9827703fa089a2cdd1a5229507060e0859b27ad33963428aae861733945c242f5854a0c2a179c2f305e90b468a582d1089d1fce3f9862c9a37187c9eb4cb7869a111a651c69b0cfa4c02149c4ab09520a4a1dcc3b91f85327e43f856086772bf4418833a85030a0477c4c8f80fe47e2450c8a1099507be0f781a2845708ac27c8004986f193c5d04bef9b0239c40b48ea8969b14a434080f88a9b1a042a64a179d4e39bc0b48d7e8e47285c103935c8b43031c0ef87228b3f16842cf807c8e47087c23787228bb7174c2ed8650958b360c75581691ce525ce1c98972953f031c0608cc8824704740918da4916f411c7554281916e0a02363c2951cbd0a061408e168d771b1c35d867a934717542ee8650931f30dc118802524a522de0b18e728a8b05940b18d268983036c3f188ec880f327c68d420daad2056c260820d0a8a101c45b498d841654ea45bcf1102c2382c7f981271f9243348e893831b2a02fc0ba82c30eae3ea439e873904323a0231acd831ce6059c77c45b78db20c4c14691d1065a08e42da851b142e4d6a203c545098216dc0b0820d219a47449c18147086241140a188a7133e4fd4038810f080e0fac4c683e51062366c6a187110c5616444c745b782c2130405490cd23a2467c95a8431098205840a38143041a16dc4d1871107d619fc5a683e51062067c7a345b784161b6439286030f3218d40cf840d116d13060ad85450b6e130410686471f921cbc7e48ca3027240622dbc4c10b6e1c4463783b48b6f308c9ff829b1b2e19943408d8d00b6069c03d91f683af077c0eb44c1953e083627785b70eaa151410688a70c8e13048618e6509874a1c0b0420d841a1b5c260854509864e6c6b28209114a1c2c10088a71af22b149288b0d203e29ba562c5f5287d153e302854e898313043aa46db8c8a0cb2260c161098213ba31ac6190536366c1a1870b0c6a2fba323c311225d130626085b79b161c42260ccb71b2e1a0421884c3098218642db86d7015235949cd83e50dfd130626084ee878f0a9c1e344c1879e0f5426084c30dae32dc04481390a8a268c1da8d9708624ad420682010d020cfc82286472736104432485650db62b14861831b1b1d2b1616d8d49158a40642fa90a90d911b6e1ea83cf196e19242b283d721861b6c18d8eb7058e36da36dc649042e323c18d933905b647fc6a494570db642a46a281d725f61b226cfc11d1b3d2fbe02d8bee9b3f04a47114d9d824a046472945458a8a056a323c6470536) (ReplayFast.packedGroup 6 0x15d42b88b109653430c0ad49d586220c344ea42258bfa19cc98b8224964f01348b04b25a332508a591c71902250b461688a6a96430fcc63d83e895bb063c84c4a95890634aa546c4a5165a29ee38382f493c31a1494e44a585ea12943878b28894b2a5434882f5121e17bc860884f109a212c403871d10fa527c8108add099e278453d8b2525fe233c5958417094a0ed253dc20b02fe18343028a7b151a056c05386050416050c2808c6b033e15bc97e4a8d864208fa53dd00b1fbe050c0a385008a3f137c28f4a47861a21bc0d888392051195e2698be685eb2a5432b8a47165a1c0c595868b05be0a9417a8add061a06c43c282d5035a17dc4f085fd28bd0bd6591870316560b7c87a8b210e0a134c594949f107e1fb417a914b164d291e54a8b2314f61a4456e90f5178e434a32bca95148e2a345968a7b1ff61a449c78add1096278438e8bc904161b6448788a7029651a426792d50566527c32b895516512f265918b2d148e4e3c4f08bc906420c8c1058b2109de4a2ca6e81390bd6465411f94a5270626da5e4d00b21e62f1e09c928b16412a3654a8a4716461c1459485ef25f62b7418a870316560b7c9f78b2705ea20fc810949f13c2134c8798b208fcb134c3f24a7b90fa2a523fdd0af0ff529e634e867f084219d23e2c7db0e3e1f1483a84fd02c6437a53ac419151929ce810831124d519ce2fe86de8cc31984339844494e329c4a628a790afa29ea538ca7514e229ca5e1c4511f3d2f060f493d0977f17ec2fa8b44977b082c8ca815328f12ee63018676838710b40e18434976f17f42fd89e28e57148c39543db86da0f6a57dc36d207621241f585d300e20242408c31321a647447ef8143028e347c4084ad58ade49345a74a6d8d16496a32ec6970cb9287e2b785752a9927ae210943486170c2c57d403f8c4e00fa000c0011a69276600094328983000426046bb80021aea359c0010d651f8e00087e292f300046a84965800234fa4aac0011a992436000933a91db00046aa48d7800234f2131c00104c522de0008c5a88230004208419b8002066a450c00119711f4600087d08487000412148778002276241bc00111d911ce0008472877b00041de43e780020f9a413c00129651e560008794903b0004a8f480b80024f923ccc0010f311f4e00090d08f9300047ba479f800243ba3c4c001273503e600080f88eef00049ce473780024e9238cc00125b51bae00092a681230004048467b8002207222ec00108b919de00090628bd300042f44675800219ea338c5ef29cd19ae2fe85fb13dd198e3c391268cbb148c32e90c48c9b0cc41ae45e18c3653d22efcd6b1abe0b4c69445558d5e155435845d783a6076478b41a58c06082c0d2452b8dda48d4932852a8b9f0e7c2f7949f11f2485c420459b8b3614b2168d49f107e1fb4305857505a22c622adc60d294e2f92296c6870a5914be50f86c8880f101c6e0452d8c16522a295c68f14b514a645b8ef8899313443e943c7861a0f1a258c8a121ad10d66918c2688170a9446b43dba35e50921acc0e3186d0c963428ad4838318840e042e789aa4354845839f0caa44d425842e1872210d212bc6970f3d02ce02180b284831a2c17041d78be2202a0d2c6d91219056669b8c46823719bc63e40f781ee25e208cc12503ad00e62fe86ea801f0ddc3e4400797be1c62000cbb90002003c2968c0b00ca178429485cf0a5e05541958323047e0694003400f8002137c2968c0b00a232cc026832500c6018403280670bc219dc29485cf0a5e102c26e800f18aa0b9c314803902a60f6c11f9013034a0c7c08d89ea807330bc000400fa2320002003c0070a52329c5e48c4f12ca3212000c00f06560002007c0010bc2173c0ac81550003003c08c800100724a341208bd1192d00e629685d70bbe1934a649340801f0004294852f24e60c9c63a4001800e00e42f085290b9e14ac12b823f177a209c3c48bc112aa2fc4304927106fe003c39b85330c522efc5fa828b023e1ddc000936c84af14ac26f8007067e19ac33a86710a52198c5db855b14da209c12b906b042e01ec0a980a710ee132420580e718ee32cc61d88370c520d6461a8bf3058630c241bccb3081614b4003833f0e224d7c0018c3d06b220da5dbd37114db054c29585d70bc2173c11d8a6d0ca2037405592870046102c8918bd694db17842e7823b0232175c2ef8a6d26f20e2494383f294db17842e7823b02322fe2295c1190a5a2f0c295852f0a5217842e7823f22d629b463a452b8a5a14a42958bb703e216c41cc840a976f17842e7823b023214b45e18bf894db14b4294852b276e0e349ba4119823229b45db4ac380464fd2536c3270231286609a80128e6f14b4294852b0c12531439b8a1893d717842e7823f000e00e419f8529178231244aa8bf10c1242040248c508f1317842e7823b000e0cfc2948c2a823304642f085cf02aa056611f8827065231d208cc40b09be14b40ac8c0d0232209c3c480a717ed209e294852f035104662058cbb09be14b40ac8c0d18220c942e785d714da194469986291966001c01c85e10a5208ec4138157178e2f0425f811912aa2fc4382908109de073c209849d00f9209e0a983d717ad056620584df0a5a30040ac8c650f12029c0a987490991056629684df08161c44600813502b229b42f085290b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c5ce89208277002419b800909ce0f2c1ea880f003e1b9c388813b15fa1a14928900f0b7617f42fd891310da43e45dc88e886ab012c0268922866f145c2868b2685532bf40a588e909ae23ea0d1c01f0346302c80d89368347135460584a4803f0024025804d003e1434289851d0346344a135c051009a2f0a0d1c3371266068c26a896e8347406c00fc3370012261c00f81a318aa24cc69684d1074e25ba0d1c051003e012c72e8971066e0aa44d589870012013c62a89330c9e18e432481a31a5a09ac4ce83a7116a25bc30987d712a62c9c5d68481275e155c4c9903708723da200fc01f05531c2c15441a380a2013c32494b0803f0cdc4d5898700120fd400f804b009a0194154864f126645e426b88411072210c3dd90c70e3e13fc27d816f0906254c273896f22760e7c506890b096a026c4c68b0702ca068c430888c866f1c1c38282a8864b25ac20c894a85f704248ba88c885533154004422b83fa350a09dc96b125e435485786ed0d06247a058c65508321bb486a82f4801304ec691804b009a08ac19282fb01621bf43818201055225ac276894b125e0fec00484c885530144025875c8163348c09d832505521c4419b80b10096013425f854715560c8c61442a982760c94388822b05f60aa4306880f06aa212ca4386e91276129492c893686ab2bf438e949e866f203c2774325845604ec382870b13560804028804b29da24bc1d38af112d50bee2148703134a25dc0588093120206cc26e8966845704ec691822b0d4e1c4427584ed15fa0beca4f88430e3e0c9448b895722ea24ea192cb51064a24846b28a7a864b0fec2d494cb127d0bee493896722ea250a115c13b1a4608ac19287050d4e0d5419b835705f50cde0308051066e02c4031806502a20bb419643558e0a02c4267832500c60184028804f003e012c03280670536191432594b105f6100c09c84bf06aa45dca7681a310720e6ca9590c7096a257c4b7885312c5100e0308051066d0c96027804b29050bee19282fa86af1c1414d80b106ae0144025804d1b7205545e74357803a006c3c7435592662fd4489422b827608ac69143258d0a1bb4425871d064a53044669179117d0c9647d917911d10bee48588b511c2223415685fd185508ae18f832106461c14115804b00a2013c462831a8457014400f804b089608ac3418617064908ae11580b1099e0d5c80b91bf0bd617ec20182fb00020d5424086b105be22fa201c06100a21bfc1834357809601341ab88e0845702c42678051009e007c0258065027212fc17e8c750c321fc45de83250ca2068c2b78403130e19ac11593288807403c8758bb7202d0d5e16f8d2486ab0144026866f1b410cde37f830485531374058413b9a4613941aa870d215e21343f6884f100e1fe434685510a1e14242788051009e0104025804d00ca019c09d86290bde16cc27084e30d5e52ac8a5857527d6351c3568273066e231415483771132216439a801685531fb434685752296184494e82b7089d04ee69184e506aa42bc09d84e109c624dc86a890e8277348c27283550c2204ec4b084e10e1e259a09dcd2309c204ec1cd8051009653b4493413b9a4613941aa870d215e212c84f884d0a1e13c4497891310ae0104025804d08324cd409c8b59027a04ec555835708061ef491682a90e2d0d5638687071a460d54271895286ab348c272870f135626942ba86870bde182c42e80650aa2019c2d9850f0a1213c4020804b0ad20b6c18f83272792166c9858fdd1df611fc0e9835511a7122489345698ad20b7c4704569809601346a544e58e1e1c3469184e516a215a427084e312de254c8ba89328ad3348c46986850ad1234e21484e10d5f25ac173892e8ad3348c028804f09c2187c2b4856f24ca21343f686af25d6271c46482e7117d13964cb899909ca138c4ce893f0d0a4d4c426912111a6042492d4bc39786395a63ad0ad09dd302e24b8b2696b30144025804d16b11aee35d91e88d2b4ad48f58c0b086116e634a85b898d71a1498893528bc73b8c72b81631d3d004e9268399215a07ac351861f28421084a5d812f00fa004c1f580b50de1004e21094bb025e493424d86a30c3e50841cc90ad03d601f420980132496178c340846898cb28dc590ca3922ea28d23ecd181073e07f43ec4b1196221b22418c8311641316e16f8f6a8faf120c8c084d10fae431c3e187e128724a0262cc7c5108530ae1878c2a8f17184c3c54c57908a0d7a2b5c36d0ad5314634b8c4f89a632823c5c695036a1e2a626d2e5233a12ca624d29b0d65311e301828f2972061411d4c43840e1e7a61ec839218e40fc1794c3b9de600260048e6c91ff189c47f4c3783be078c3174c359cea05a46c24c319d9e358c0b28e9a88831084220492b92562f4a617ce9d1ca205a46b54bc79cce058c7774469978e11a49004c2ba1fa1b7a613c5c52669304630c9360981b09940c291b08fab049c3ea4c0b88ea301e34083e4980308e428d85b50e450b8e2c482e32615157e933855e97f320dc300928897ef4e0c1e68789250d21ae0fb886a97872f0c7d34bf58d0a483a5f9cfa7058638225f8c4f91f4d031606280bd1aa52f7e159814323292f760fe827719f11fce30785750fe652325ebce7d1f420b4c7b34bd1821229b25e4c4a70946220a5e3c71922452cb641b81569623) (ReplayFast.packedGroup 6 0x15c0ba416b97f61494291835d0133322c162833527da312a005c00b013205ac2268c33191a324427c8381019a3244619811f0f9505ae0058c3302d62f8c08980f102ca30820b5c16b178a021c3a58c8282d7002c089809b0a7d02660058c33064e31cc646811f0a4e149409783910132326c0fa883504d62f8c06d8043178a00cc03f816b021e039c0088bfa82d7118c64a4099825e033408f85270a4a078c1c180df189607b4030898b01b62f8c5e2804300664b2403f855d01321c4a06fc2c517f5002e1938c7301be32441c8800b02d61d7464d8c2d03da317462592010b9700dc29185210e9e15744c487b481bf037c095832718e6323408f85270a460e043e88d5700c231740e781f503da011c64d8c4b0b1a00dc3fe88050fbe017c3b285cb018606e45e28be3048a4e023e8c381025614942918393070e326c645858d0ffa1e449fb835c8f7b0e3c071803a8f3307d4135479799220cbe2928521065d163629185210d56078c1c2858c8f1f149429083448ef70d84645475d83ce05aa2aec4671916012408f874f06f215723a7c5250a4611342338c8b06f20d7239ac541005a4fb2201c12f0a4a14841a285810bf20dc41bf8c8d1916326c28c80e11bba119c20192b0823f1cd4619811f17f51cd61948c7302422fea390cc891b6d1c5e72d83211c911c26903877b11ed0e8ea628bb087430e841d18712896f03b407584b6802300449c246f189c652fa376cb2324024ad2358c427056619d2357ccc50cd7332c1618c088c7308540a3830489a3134400f46178e0e185c31c94fd15dd18e638284d70c2e18e41fd94fd062e1c0c57a91790b5220fc41c88430d924484863871f0efa13fc2758aed073e12d40b18a6d150d18e630b94fd15e5185e30b8703089a2dfc31c46178e0a1c1c8ba8b7f15f22bfc241917909ae185a31ccaf522ea2c0230bd4d3108514be2978a390c2e2dfc522452f8a5e12bc63246178c2e18e451d852f146e120c6958a248c93134c37046398a5e28dc80d8b208c3b187436a86a309da0db4009884905722bea297c649147618e452085ef0c2e10843358a3909a61b74420883f10721fe43f68ffd26a62914276852f0de2286a297c6a109da1bc4297466b946a192451d86170c72290426b83fb0b5224c2324c6490c72290480d8a3905ce28d2324c7071489191626f90aa8c7318e43878a3a8c7318e43828a448c7318e451c8649147a191486a8a348c93185c31c8a39089a54a441f88390fda3ff48578a3f0ade4bac5124645a89e2e3a31cc63929222e3a30bca430e1a290c3818a451476185c52095470c73212c38e91791469185e3858a428c27120c7fa45ed8c3e541a200c8d920164a6c9ad8151080116ee5f98fc68b6713bc23894ec8097012c771426381ae098a2d3c419249a2a322cfd1210e9d166e27180128ad31a14882401386da004a28acd011daa031c67645138bba175406b8090891304bc2444243825e090a288c5050a261454288851e8ac30d34017455789a635e2004c0091791152e00488ba8a8f002440841a580120692098c009026109b6004826c8a3b00246e445178012365a149c009052514060048c9e89cb00242cf44b1801212c2106c0090419138600488d6899700242b044c9801214020cdc009033512f6004854a897700243e84179801205e2252c009187d1226004881288ff002482c400b8012002a207c0090e11100e00485a687970024456435780121e621aac009114d0cde00488a4864b002445142fb8012227a17ac009097509ae00490e484c3002444941a38012223a0b5c009111104ee004888480fb00244414065801221fa031c00910f500be004802e80c3002403e405180121c82027cdc31c4d01366978f8680972fc47d040419fb613e47ea401f89e241d425a839f05e9006e2f98bdc8013002400d401d8e1a10a2004c00900a2012c189804f04c24102004c01f03461a3c030800900c6019400e84190082013484584bd0972213441c85c512f6145c286870d10460adc176826a809b010400e80610012103c0d1801f1156249c26a8864803b0074020c06102fe0024025804d0a1a26da00ec3250bde00241fa801f0c1a068c347908b109e201c31894e703c221443a8806109e20104025804d003652b444e891310b609ec3868d9312d60bec2448385224e05aa00dc00900c205fc00e801b0096013409d814d0a1a248a192c0610012103c80d8966834701840bf800900960134289850d0346344a027c009009e012c189821107aa09c209dd01b00c1019e37394870ff50186004813b00c2019c3858414855317b4aa1413b8276007c00482a9064a462426e84230796132c0a58a4711e10c9600f813b0552252c342893b0dce00241fa893709a6473490784ff027205bc27783548553007c1548201064a255c57e91e6864b007c373813b231213743aa813902961e5c47d42a985520c9426e8336864b0aa400f868f02760c948e9896a866f04ec00f86e723121d540a58a4712090aa600f868f09060d5c19b801f0dce04ec8c484dd0eaa0aa493281b110950cde00f800907ea0cda1abc483003e1a3c00483f515fa0cde27d90150fc104ee09d8c0b0276462419b801f06ae3fec4664357866e255c86a8916866f0144026813b08ee120400483f5009e42b457e84fb2062007c00483f5215e)) (q (ReplayFast.packedGroup 6 0x120c3e24361861e04fc82586570fb6210c3c9435da09620e4863865686b34ad42228431180e15921a2d25f02ad024630c80908667114c2dc432f8c36311a075c68101d5038603d80e0864b00b42f642e18bca144a15cc6d90d61098e2f78bbe83d7004c98c41cfa49a42b40f5836d0026187c1f98265038a1a8c4248071272506e621e82e0832b0c6468e418581821362098c8270e4501ae032806a825f12a42558060823f051c01740f386220c344de40ef86222712075c34f09ca51ea06ed55501b903a618889ba81c737946ea82d31b490386340834f27f244a206fc66717a9037618182b3236502666c78752810b0f64131405f9eba39c41698f9880bb4e0c0ab404588e6199c32f846d03d246646e686bb0052501201ac22d046a1cda019d11d0ffd008631482b880230e3c06e8c1117f24d82005c4210d29001e0198bfb0016324402f80f31866001c5e2814f006a3082003c00b19222fec019805f000e303c07480df008a047c29385250a460864008873b00fe1e445f183d30ef5002e01980eb010a322c0108bc5000e303c5fd80e901be00cc0058c87008a149c292852300fe1c6c38a87690f5e0d8404c835b01e6042464d805d186606ec09980e112e63172042c325006500860038c0f17f603a40058c8700660e3c08f8bb501ba02149af8c1117f2180c07e80210e76326c3c8809919160f94071952a810b00cc28c808481330de404c40218066002c64380dd17f62ed40108c4b058a31cc09a840e81c7037419a8d6107a20f24208883680bf00cc003805f181d02160798c3280bf11441ac403381be00cc6198c95010a03bc64984bf025e32442818c8301c6323429285230dfa13bc1f1844d19160dd41b087b700bd03be077803325bd03be04280e3011e32340198c33019a001c607804501a22fec05c8c83192a099412e83e318ba319c64581d306ea3662071c0331866001c0718c0e810b00cc6198007181e058c6104033800e303c022811f0a4e14940988c2101de02145e2803301021c4c39d929717f502165fd812f192204c46108035089a32540058c8702aa0e4423f850b10be1c0c3aa4035800e303c022811f0a4e03bc01a8525002202145f180fd0e761e442918c9507c61dea098c131025e32440058c870872324c0038c0f17f603a40998391191a011408f85270a4603242af80fd17c61cec06993370eca018412281cf03721ca462e838312e6326a097c12f18660c8c6414131829e2f12097cc8d07022fec64a8035000e303c0b3805f17c61edc09783e3191504be292852308a20d72005c00b0f2e002c2928521068a04bc6468185186604cc0708bfb06fe0dcc64d8c8b02622b5c2318c72830b04bc0798c8c825f002c29285210b0104ae402876a81e7001c607816701d706545f140e382ce2f8a04cc5250a460d6a02fc007181e011408f816302ce30845f18c830922319c065805f03a607840ec8c5d19363034625400b8f361d140038c0f04322fea003cbfb0016555461080eb000e321c08f852324de113404c87af1a16322c2338c91256e0cba04cc00b000e321c3d1832f08063242005cc3317f6001c643852301c632441be878f192a1e843cd87910e8a4ec49658c2101ce430c636844d0c9a322a003c007191a02640058c3309f23244071c7491929002e095926f236603cc005812f1935002e937844d0256002c6338007191a1494291852103c20e0c315858b0ffa1e4464a835d1b9a322a04cc007191a002c63385230a420264095926f236603cc07187e7025e326c0f083830c56162a097c02917f62ed409740e3813246cc079802924de04ac5fd8bb501c6326c097c12f18e61504231412f885a1aea071c7cd013249bc2268bfb006a002c6338007191a033c08f81e1070615742478c908133002c633811f186602643ad88f68133001c64685250f660264900844d08ce4f7c6454099800e323464883810fce1efc04c8bfb0016319c0678bb501c6113494a94a5263e31cc204858d058a18a464d8c4b0d660032071cc9117f64d24610409997f600d40058c67000e3234067811f2aaa466c9ca90c3186631cc648844d09f2077c1c0853f0f9e1f343ef833321c60b142c68c8b008e312c64d8c5d030a4ae2003c00719222ed421e8468800f0e3c0058c67023e038c619809901be2fec097812d18e6001c1accc8b064b0f3c64a400783be032c0248377000e438c22687410776044a0cac3d7192905ae26f8160800f14942918377000d04be03090a301ba055a06fc03517f502660e7807700e6038c619838f0016319c2938525214604340888c210046039c2268bfb013200d463984a510e6326c62e8385008e037c4818be3010a1c4a071c38f0016319c08f85270a4a04ac3af955501c2073c610926f2366113401180e717f600d404c8c73094a21cc64d8c5d070a011c06f8be30182021441440df8a4e0f4c0ca8c8a81332fec04c8c9b03e2118a04ccbfb184216343ff873d0f49002e005838f02d631cc04c8c330ebe07b406f8c4a8133002c04c816f1652137c1ac4099801605ac639838f01c6324404c84f106b1038e071812f09120c946ab81cf03da326c62e85cb189505ae0f987bc813311340b5853f070a026464d453f823e123a04ccbfb06ee0262231c2c5189505ae226811f0f9e1f1c88f87df0f221d642c68c9b02d6) (ReplayFast.packedGroup 6 0xb9c86a89cb215e513c4e4450b836626f426990c71ffa43ac91a813921a626b226cc9cf09b2272c28189c309a6479c38589cc8a07273c26e83a727b2052c52389bc89b3273ca43884b0e3a527c26b89be894b134c344848318b2527a24cc49916fe270a24cc9c122ea26fa1ecc3d9139e0b9c4df43d9935a1c1c38189c5139a0f6424c831513791266269949f10864f8c1b989c08923124424c8cfd043633ca24cc221043e3c7a248cf311ee208746824489828e465223fc93d15d5106e2ff822a8823139ca1544038bf62d4a1ecc4d32a7e20e4a4f43cb8ee242b21d7c1fd0eda0ebc113438f8f5635021adc0571db506563f8836903290cc650189db018a27da170c3930da10b263068b9a84bb1fb43bf92eb27a60aaa08dc11b0ac90966215802e846b0c4c1644231854a1a2c084841914da1e1484f8c27104108b6201815e83eb018c1e541e7892e002a0e3c6170a5d066686384192abe171439640c5855a03120c0c1b10f0a29b2062c4192086557c20c85c68187183caa440bb8c4a421a02bcd6b02ce394201ace9f1ade0594771400f818607d412e80bb04b2003c0538ed5018202e46a9400f988207d412e822d046a1e5478382311d7600d476381e704b2085c0078f1305c21f8c062838f1e020cc42fc805700aa1ea43d087610f2206641ad81810aa2071a1c7c38f06824eea170c0351d8e079c12e8259001e02ec1708f01071e187c96981c685c331040fa825d045a08d43ca8f0704b200d476381e704623aec10b800f1e260154299861f038e06040cc87630f3617e212cc1f504ba3bbc6e082e11daa08c412c42e184ba370477781f5040e31040608d530e6e08dc12cc2c71d7507d60fa8d5301823b5401a8ec704ba0b840f388d104b24114044852883eb07d412e42e184ba193c76a80c11aa631045fb40c58a6214cc6c88f00806b00d46a980c1018a3b5201ac25d270600d412e808718820b848228737046e3a42170c25d040e4a1a01acc410176097401a83d9010e06b405582e1040e0c7c13442e1a706097201ac087006a4fd212ec515018b0c8477c400f8186031400785530a29003e06180c50aa63b540608d53001e4a1a062c00f018a3b5428a80c1250e354a0fac0872089031600780c31e3a1c340fa8ced018a097477c41f58186003c78e8c41241a1ee431081f50a7a25e2007c00f018a354c67680c11daa08c40facebb08fe3bba007c1f50a2a4e0c0fa8515018602ec620800f1dc60f641e684111d760b04777400f83ee0e5c01d8e331b82279c787820718820f4c39b8f0708361a9c00741f59882030c0fa820705c107d62a981f50e6e1c3420d40c38912030c1468cd28187030c78580c9250e33b2244cf0b019233b49c180c288ff0b1c6e040c3999a3c2c0618d52809b013476a446d8402422c37786911575119e7568ea50c563a6a231ca0f04022714a6089d688a71764a57443d8a5e343c537440f88a62b3c21e840f157d114e22987051595114e2298acf0006114c5678703159a118c55f862908ce28bc18b846d22fa1df43508ac90b562aa42ba861288cf119c236c453159e1bf43818acd0bde118c55f93e309d62aa455a86890906134c62c86dc88cf114c56785ef08ce4f8c18a92fb1515119e2298acf0e062b342318abf0c522aa4241863f15160c543be8ac90b5615d47fa446388a61c1c567443d887a2ad454d917521aa2aa485791d71591114e21e8ab505ce2a6a21ec40f20362afa207c40f151610f42a58ab4887b2bc454d440f953645e441c8ffd036621bc91a9547156a0c3c5178acb0dae0e9c3c486088813138c1b6859b28b211dc96b851e88031b641e680d70fa60242109c5e7042a084c2654045825a01121f9d2f50a690f4641f884d20190f267ef8dc6871b34ec74d438984ce4aa4134436f840e08fc2e88c00863b3cd479582c71f2104c66ef8dd70492346201ec239262a0f2421e803d02620c741918400863b4c5411c86b50d820c749ad832d05fa055a18ec6d9049a19d2098c161041600f4a3c8c810b6a146c11c86d9064604c4805933707dd00f698a8239007a0c7421e838906de0bf419183f3071a430c34e83d087e70c7421e836f06460e241e493150472118c1c6824d08050dbe11c8fdf06de23621c4c23904164b54183836f9b8e07c4a11431d887a082c229836f063a508c1919012863b08e498a820b06de4d6c18e901286df114c21e86d9081e508c53c843d0a36114c11c9315081e41ac9eb820b28460c1ca3c85b508ce16dca3283f307120dbc204841488cf1c3421e403da6b600f2231c1f10db23122229d315047207c41cb820b28f216bc21e83c90b6a1b6494d901308a605e46ee44538e1a1acc12681cf04190e3619682fd087a1c341e4820b28f216d498a82390db2114c0f886b3049a083423b838d207616ba229c43d0b6e08e498a906b0b6a146c9eb92e707de10f42da851b233e01d403983e91b8e00b49dc847906dd114655e82df172510f61059479087a0f240bf8710887b082ca3c83c9231e0582207c20b262a08e49ad831f20250f2628d831507911026039802d1b8d100eaaa816087a3058436c867f0cea10cc36943c9a8a6236202fc49d093201f2027c04f19fe13dc02f404180823be21ddc1272225057672f815c86f33bd47374377999233740b38ce686eb13dc24a43738d12))) (q (q (ReplayFast.packedGroup 6 0x37140c38aa0856b1bd437b8fda83f719bc07641c38006013c3828404809f1bd433783150606404c10a85e70bba3f7c34f91d1039a1a8490d80ed0d3219b432f8705009e05440fd832d0542269c25681c283f719bc18a865f0cda1a8434c869f2026179c38285dd0766070e4188446809f3f7c0a1802f009e0ecc194876f115252d420a404f9fbe013c8bd851c809f0cb46a7804e830f17fc3ec40ed862a236205fc66f287a1a84546866f062a0c0c0a5869f017e1a643508707154e08045b28a5516ae06d426a8b190e0a2d9a05fc69f0d321a84341866f062a236438280bf06da27e44fa89f701da50f44d840ed8aea17bca4687f3036a1fe458c883309e61ab205fc699062a1a7c350866f017e2abc5b891d12026296ca8481b50dea3d7a05fc705062a1a7c350866f017e2dbc8e890130606295c0fd81390296183c0768b5a817f1c1418a86a10cde02fc0c38a29155a183c13b85750606424c0a584d31549061e38280bf062a1a7c350866f20260c0c0fd95090272052c0c38a5916ba06d426981b981263d720c3c6a10c16504c52980ed89a6173c54640bf8cde50f2059c83f05be512a033c17702f603ac2728cd100c1003e054953a80172a142528aeb0d22003c57180b300162b8428d8adf074e1b5c30685f50846019c364861f29222a34a438869057e213426791210fda13149ec83b102722ba448d8d8b021243b424a869b0cfe120416b81ad03aa05cc27b8171085e19ec0dc82b5058215b422b83cf066e061c7a04067894a2bac348800f15c602cc0058ae10a362b7c1d3860d0c5215442b880bf151a019c15f884f099e201c9ec82a902720dd205fc44d2056133c0e1400b894a2bac059860d001e2b8c34880bf0d9215c4076844d09c6125c0e184cf0015070e8ef914310824e8ca9640bf816618a400780ed249a42b405f83970e1a46d2076ca8d091a129457580b3001e2b8c3488419290e233c42640bf83861022059c51915d22b9c209824501da1294575800f15c617d434888e31ff65374426885124a22b7c3e187ed0ea2133c1d3902b27b22a3409c8483107a0424817882f0b0616140b68459017e1e1c0594413894a2bac28c8ae915ce003c57185f50d2214bc85c884d10961fb438e91df099e1c3c57094dd15be40ac6c08a8c801f003c5748519001e2ba42528aeb0d22104c3868ae10a3613a456f451b89a6232a274c4e90ab22a32274c3a70dae1b242528aeb0c1a17bc314891b00ce21a442683112242274435f90c50a5d123680d8ade8827003c57484130e1a2b82209c00f15d215ac546861f094a2bac30685ef10d22ebc1888adf13a21b5c1d386bf1341003e2528aeb0d220b7c0078ae70c1a1ba458a884d143e44841a7cbd11519003e00780ed8e1e2b82007c00f13a24084188883f0efe1fb415592eb0966063c2b784830d8a2a3450f8ae6801f003c57384e9109a1fb497584b3143e120c546400f85be1a0430c86051236129457588e7053613a4426877f22421fb497584b30ade120c1c2848d0a9240dc6688343151a063c1a78413289e0b3403086c920a205dc913840b0af603b4297872929720f5c0b9800e89d312947fd8aea894b12943838ae0894b1c0c57484e9151a2dfc56f8705094a2b9a274c4e90e062ba228cc70b15cd13a6274870515cd13a638385ef0c5213a456f8ae109a61b7442094fd0ff214bc30e86c9291a2a12274c3a709ba13a2289c4db0da5077658f8b1d03ba2a4a25bc17124c512c66228c5e88ff084c18243ff9f0a3aac7cd85a11a190d8659e84d316650d061b08341169645d45c44361967a45d45be434184c610a41a08b45166653142ab434188521a248bc84d710724ca486394c523022e0a178c4d306c107a63cc897304cd07762f7862903ba133c12684df09ba527c5758b0d1606210441f847f073e1eec3f683bf09664dbc19f84811b5e2c4a0eec1dd15d607a441f82f083d30b7c15281e90efe1fb416692eb26de063c2b78341162507760ee8481096620b438e8aeb05e345e48528b0d20362c0a0eecaeb05e225ec3c081dc85e31a2c16f82c725ee2c4c3408d6d088a47ac581841715ee0bc447c8a8f16190776218833f0bde1a2c484897b0556210441f8839129e07743dd87ed218e15f42598b130d0235b4581839f09aa1e7425b83ff2755119e1cc813500c10eb630b8ae687573444614862b186a119a184cbc71d45031e063912a827704ec84b84b106120eac1d6850b856600ba26dc3290d9e1c3438186c30dae0bac40e841109b5140e43e8aee89f336d46fa84f91be5136e26e820c885f1b5c217881483d329cc4ef40f59dce13e47d840878a520a040ab9383010e03440558207051a0e2419681e9263e466401480f503d60722237c1e9112d02f65b7857d16d501fe03f80bd08de027a26cc1df03b23cb218ec31d19591266672908a86db0f644e2836d2036270a1b6c36d09aa26fa1b6c4d90a0612641b689ce89b30f644e289bf09b2272c24c89cf09b60b9c4e1436d86da2702281c84b0e3a1364a4f89ca86db1364a4389ca83871bc4856836d09c6070a26cc3d90e1e271224cc3d90e0e27121ecc4d90932142c28189cb20560f644e1450b8a16140c4e5450b89ba270c26c849907b31a84276917d07b1140e38284d989b2140c4e144d989a6273c285883923be182426c89c1137e) (ReplayFast.packedGroup 6 0x1ec224868117b605ec195926f01f608260af80c10daa2284053850104120e246848098818310142bb9383039622c42ef8d1101c630bc060892a856f0c344e9422b9eda37841618f7c82fb136c1de952e80d301a41eb817c83eb08ac5aa85fb09aa1b9441c90c722ce07d4057422b83a21c420facb550bf613543728841150607d496a81a528b2288c1158bb083eb04e40a58be1172507463878429007e2c7c0e8863f1505074656d803f163e1c3c214835f1082201c3f7830d231e07d45118b55047e0adc5d58429176216ac1d181d0856f00fc58f870f08520d7c41c830d2036475c5c98a75015d08fe14682070c0a533411f819f034204720fac03f16162c7a08ec4df0152029c0fa403f8e1e463c0bf815b0286051c08e831323a23f7c3338679007e288c810883f071e13245d5403f823a474433383131fbe1c3c8c7817f02b6051c146803f065a11bc28e411d823a1c3c8c7817f085217bc1aa8b931506007c3078b5509aa527c8ba8841015e201c83f8644823b04742828355172645d45aa42ad8bce528a12cc4dd1b15094620c839f0e55093e2a78258846f2fac2a28d38843b08743c64227870a0df4320417989ba131a070c60517be137c8c18cd101c20d340bc802f028e502a10ed4e309aa27f20f3c40d2a49078e2d1834b18c1031e10e80c683a71e1c66341bb8c1e0eba0c8c201087a118c5448a13158d05d630f89a082cf306c8bc40cf8bde1a1c2ba860b26a6207c2b18ce305922c54635884d03a613cc06782e5056e113c6c1415d8cb219548024131832e1eac3bf9249203a484416781e306fe2f4a066c623009e11f200fc01f099e0d5437d820102fe05840988aa1149e007c26783550df608043838b5502fe0a9459a93831542430442687c32242080413d82790c1e24b4494815b0272033408e869102121ae490484190776116a066c1e7019904c600f84cf06aa1bec00f8131099e2494100413182ba051c02c801f099e0d540988abb04021c1c5c990c1109a448442788070ff21fbc152827314ca2f7c9c1817502ce18140cf93a082cf448455d8691054a133c5c288cf25f2059c20b8b8b0ce215bc30f86f106b2142406641759576133c2648063005e2e1497c8b8b02ce19c42b7861f0de20da41ac826d0a0e03320b3c5f10c560edc29a415d803e133c46a82008263135400f40d98c521c4200fc059293e20e4863854b01b22a8459a91e116aa1c1c18a8201201604e49f1801e81b30164a4f88390a96431c41f912117be0364027831501da402c7ef82a30272051c017812b211a4f8c19280af1716431455d412b86ea28c206cc0d91462478454140d980b218a4139949f108220e47fe854b10861c7c86388070f7617bc5ef820b0db2183c13c827b025613c40bf94d50272463c0ae844d09c600f49c18d132336448c655831d0a3e08dc95183f50f2a35d4098862d283233d416180d91f490576057849920ea2e4a095c5ef040211b446083fb172626a431684ff09f6459c1c284b6823b138c05740cd815e430c08490ed049234c202cc01b137201646d5863f13ba033451182e713d90336383831506da080426982a5293e4f8c62880ae80b3006c4dc854b0c7e277200dc01b00b209dc5418595146103263e0884a81434e0c0ae40839d6e38ec0b38d5880b30c4400d82170c52032405087110a1a1424287831f064213c47bb8f791ed6016476680cd025205d43ac911f092611340898e4902122b6c0418a30819318a43888f71134e0cac0648e5f010e36fc271811081933b9c6b9897d02ca428c75040a186423df2041c1fd0c1e09dc2f99021267a2104112929d0eea201c0c881930d1a093c472863119d204ac0dd403383fa183c13b85f320424cf44209333044a1db43ba88070ca61a340c9822704a2239431883af08d600cc674401b80360ab42f992fa8037047400d93e30105006e1568a91204221043118775283a1b2434f801a8107047402782ad03fa183c13b8707040217cc8108311267a21044218225000e1db43ba8807006e064c1d7880d044e23943188083019202841c187310f6233a4057869328b6507446e8abb0e4e134c24287c4855b047451882ad0a5e0dd602787070402516c9f18a65056b02bc2698697293e0a9462742ad94620aa618781ff20fa441c422897a823b0c5419086fd023a28c4585852e823b09dc1888f7c815f04745bb80af15ea21f455741d18c6e0aa41db8fca823b2dfc0858b5f015e2bd455782ad061a480a085c707040102be15a837516ee0c5405789f9201643cc546813916be45e483b84d0815f0ad41ba8b770e0a408441c90c7155e10a400183151292251490d80af14b6434c87a813916be134c00f40afa042210440387750eda0c442f781fd0c1e09dc401933d013a2394399941d1f66396c31881d1015e04740854375856a3394a6d8a8c856b0ad4100870716ee43d45af83750e1e10a21bac2e716550ad652d82010e0e2ddca568b5f056a27e454685fb09aa0b9c21492e903490ad61008707271e2dda0fdc71d0c91070e7258d2919ba2e5c03f4187a336546c8cc40bf8e8e0f22027c707009e02fc34f86a10cde0c542a591d12026486ca848187038645d45bd90bb14bd070e52590bb1675061e55991751531013e02781fb07b2070c05f869f0d321a8433782b509062b4c2a591d11576)) (q (ReplayFast.packedGroup 6 0x48e456c407d84ce114c4ca8a7880a7014c5bf807c80a7014c045871080fb022c0298b7d00fa2d7421484051b0203c44164053a0361c1c5c8808b00fa2d7402984048117022c2a5808c815b052c0bc408b8e06022c80d808c8117022c5848b1d080a3fec425871d22f21462045c405011a01f40bc813901160c34902408b8116100c883884525c90236046870d16f90236918840510723ff47fd8703172101f62ac807d080a023453191d10cce02b45c880c1246503c638e92308183125c26f91ea815b01f42ac808d23e2298a046c07d0ab20234ab18b90811b15642028421166602345c4810709ae1bc45be408d8ab210147fc8b7d21722134890840b003901f62ac8aff061a1564046870716fa01f441c903f29fa2ae2046c55915fe15645c8808b90fa101203ed1571665017e1c4836e80af04e40bc405388522f44890884d0265010608480310bee02b40d6816d0b3e485201dc1530861009e8c3814c80130c84029863b0012009c01d832b0db6017c020829b053e0d9440486691659014e013870b067100ee013870b06720c84387863b06561b6c99c802700820024382805f05360a5414f842102ae056c9c184dd27ea20dc046808b0cd216cc1c38474804f0104004805f08420a6c14e829f06420cac029803b0db618ec325815727ea263c013808b0d8a0d42029c04106420a541958d0702ad0106004832b06420a7c14e86c7008201f4004805f08420cac190829f053a0a54363804117fe030430c81390e0a0a6c385807906e203ac206836503ce45443f894ed13e61bfc40488b10fd2139c3e4839b0cde457c4cf90130672072c1c98cc102c205346bb84cf01ce096c27c872900a6076c02b4041842603c430c80f90076139c2388040818300243638619053a0a7c190832b021e139c06080f108e2084c01d8041a6721b6c13689f30081084e03c90a28183002408784e300be0c84382829b052a1c2c14f821300f210341b286ff101219bc80983390181084e004832b00fb01f41938d9c821f00243638321053a0a7c19581e70c6a03e630c80f100764ce436d83ef1136314c03280419fbe1382004c04100120c84195870b053a225c36d8295053e03e4258809081f34804195870b053a225c190835b01f20b0c4be40418e0a043c0208321065601f4193921b026d010610984dd09be13bc327832106560a6c02086471f6d043e03c832b053609240878ac30689092614a83210656092402ec05d0c69096e0f2912d13aa2ff4308941e8493084c26e84df09dd084e14d829f06562242104d08d20ea2a320f2c3110f59073e0df8cde83833a5475a81631c7106fe94f82c3080d05f624584d30dba4ca4421838322e1031e0ec80c68253390c1248d2881c704940948f0e80bb329402e909d01aa0cb4043808f270600f406b807100e63f7c3b380e31ce60bb4367870d0d6e0104400899081c707bc4b6405d810e397c8cf832d00e601c40be82ec80931d9c02e40258c52463a011c04700463d7c01180471bb20c7c7ab82c31e9d008e0c4802504ca008a012c0491fa20624012931f24de044c0148c17065900961ee83d3207641440128029268a038a012c3dd07a640ec0c491b32332043403b81cb04b60cb2011c1bf0172009401183a9039a073c08941bf80e601c40e28029021906f626083f0833b4fd40ab41918ae61b720c5c497141104ceaa39265085103e619587208183118c100829501d606448a88d4905be525a05ec6fb040100ae015817f01824ac40bd870b254900ae060817f25620c8c1958329005605440aa84dd13061b2c35783ff1f6d00ae060813302f6018405e802b03ca0c8c19480e39f36380416282c31e6d00b61618cca805700ac0bf80c1256202f433f83230d6a1b2c652802d197a2f6a016c675084a038a015c02b266e3092015c323018205ec099806102fe4ac401680bd065619fc0e0833b086a189c1f4802b084e179c224826920f255aa016c17b0266030403083230656009401680b9037a083c9e8402d82fe05ec06092b10266018405e867f005a06fc19d83ea805b03040bf92b1005a02f435a86cb01c70e741f540bd82fe04cc06092b113060ca405e87550d6a19ec365867f084611242a5832b02f60184217956b066e06740c540c1817a05fc254871107160e541cc80bd02fe0cac2ed80c127b613bc69040c182f604cc075832b07320e544d1839100f602f4191832902de04e40a781512a762f6c0d5901309220db43a9912d092a0ada05ec0c10e0a02f2060c17f0e064ac205ec0030daa0c8c0bf832900f60e641c8838b095246e421480bd02a2266c0608681167e05fc240834116ce2dbc5ae84d3059d03065ed8bd9247e372c07c80c10426404a060c405184607242bf80e3183a36c205ec00323720e2c1c8839906e201ec36a832302f60cac19480bd0cca19b4219842710ee057c2a682090c4a030205ec329064605fc1c88003095210a48dc838b07320b2426784dd0876098c05e903722524d2c2f5926f133610148288db10dba0cc441f830f0f862c245798c0315fd02f605e82c884c7013c15c847e817b05fc00191b9095210a426e84cf0902266c1318341059e02f499442cf8852098c1a08b6d26510b261948323000646e41c5839906e201ec195815f0592189493780c08593000c8dc832906460e441c5839906e2) (q (ReplayFast.packedGroup 6 0x1c0c7ef8299052e041c28b8ae50aa60074027939114de29442a083fb0009041e90d812f026e19bc33386d30f32037a05fc70d0e161c0c31c8fdf0db21adc36786cd0d86136c19382eb0652207408382a30cf2036c087820d0236402c0a980be823700740f780b3174a181a087c36708f5041e36c901305f62432066c19714ed02ce0598a6f145a16544da40b3840a307c0598a671366294c306831110d102ce06684d311960afc05940cd946603a452e8c5112f502ce3488a288163551c425871d0a960564a4f404f8a9600740ac804f05ce4784515404f803a47845134019816215bc00c8703062a0334027801d28b64f8c095870702b202cc082ca5f14aa45d452540b3a93e20fc3f6883d25d628a2058c315009e516c00c8707019a056418a86391fbe018c0588143005e1c1c00c810f27c600740018703019a04146e283750166120c16840b394ae02cca4f41059fba29c43408cb6816302c418a8639060a179c2ea900b0c461c0c36c81bd02ad02c618a8fdf0c720074001862300321c1c0bd909d01620c1418185d50bce199c06d80df17420fb4805820507c902c600c831502f642743118fdf0c720074001870702860544017843109920d245d08c7080330c5400e85ad287a199c33c801902a2000c2224019a87a0c5431c80db056619e410883010c4a1c0c36c80b107be0f8c1f3833d01da03c408286070bee0a3400c832c820b18e41a680da81db14ec17040b1862a18e4a1e862504220c5413880b11032036c15986791fbe1c0c03284bb06d203c40ca833d0a76483206dc2b10a15034e0a7836e819b034c18a86390656007400180cd02c2056c86680db01da267a066c31501a604140a180d3062a0c9c195801d00063f7c01780cd01da037c1a481a3026e4f8c90d40cd862a034c7ef802f020a054c19382451cbe0cac00e800313fe30543818707134e0a849298d4f021a31a46608cd5019a1a0421f91fb06f60d6c0ed90e30e82340c39040cd848a034c1508315020a3f7c031801d0006013c36c8675088e0bfc1a685790df20332082c32b20160672069c315020a09147ef801d01a609dc027811b06060c141598215005e041c19281cc820f00740698277020a046c18a824502f6427406e810706da0ca41c685df02d204a208dc315048a05ec84e81071fbe1c1c0a58151021e073410e82f6821f050c7ef8147005e013c1924107862a03b4805815100064332082c315020a041c02787010bba061c1964107820a1b6419684730cce466c1814105820a2f3c0698707048a013c381814702863f7c196802f064a007419c94b523262fa431584151875041638182450e9a427207cc6c108d1034e18a80d301f2515c618919b065903e60698245009e1b649c180f90de6051c0a1919f0c46478c1f183df00ea01cc7ef83c9005e132c031834d0af20bfc33a843f02c103e69f18111022601c44f840d3848a03e4069909c81f31c1c00e800301ba34440a3814302a23f7c8668431005e404c1a483350bba377413640f18cde046a075c1f31781030e2f880c28177083c19740b1863202ea049c07901d502360fb84668117049c6d14053824a1c2200ec105016203c407c8053095e007438880931f92040c277401d81621c3421484f101e20074046883f0fda1dfc02981071752101404589c716a6233c15284b30596413420f82272261041e058801d01e2137c029868116a641348f98b74820b0074078805309aa2d4a078c0530e0e047c07880f98162007402980f9011a2c7441c813f218e40fc08284d505e5041600e8b5281f304140058107021e20e486380b100a6135430b904d22ba2bcc20b84ed03d603e2087c0b100a61b8c26a800a820b014c257810f09aa041208fc4d5095e0d82087c053027e02c4084cc3d0dc1041e2fd84a481630c3400e8053016213545a980b100a6135425781058e0e0d82058c0b101e20eb405880f101f20414383861d15e503e629786c901f204160299175001503e6202805315e610843818429273e2c3c005868116e61fd42dc84ed06a6202a078c0532ac603c48698139097617ac36e8839218e0822078c3152ac6486c7ef80f10efa4a8404983e306d203e45f740f19fbe014c0789175020903c652c80f116dd04165268b4b01e310142a881b5039a06e2058c01d163a02c45d180f1003a014c1888a21041610145a982a5214a2dcc92c88390f0a1fd4863908d0272434c18392d51502516456881b522b20b542b782db138e126ca1140f1803a014c5ba917516a502c600e817f09be014c5a9839f214a20e4863903509690076078801d020e02c4078849702fe04246bb8053080a3fec425871d109a1fb4890877f09e2113434886a7054a408425992eb14da271ca6c8935070a123c08287cf0f8e44c43b082cd19f600dc0c18bbb0bea233c1d08615083a4fc40ae410981e210140588ffb109a448426f80ff020629b4214410781e2137c0bf81072336056a083c0f1016205fc24b84e30c8a11dc18f83d30c6903e60a1811e81e310140298ffb21aa2cf402984051ff643540d9800b012610140298ffb21aa212c38e95290d224a2c09c8b450d02134c428871f0162056c0b784fd090247aa058c40501e21a440298ffb016243548e98b3c81e310140298ffb109a43548908a8d17a20072046c05311be2d4a045c4290d0a) (ReplayFast.packedGroup 6 0x4ad42188809066a1e9a070c3ab057d034e0488019001e1b64070818b023a1b3c16880d3065a0c4c17e938301f200f417a82c8823b03840c5811d01a70c8c0699336823b024400c800f01c2062c0c3831305fa1d9c9c1803d023a104425f820c823b1b6408e418781220064070818b011e003c10588d9065a19bc33c80db05d2061c08783c902a608320c5c28d1cbd03e635a82d10ce90386048801901c2052c17e831f0646003c36c818b01f20b4416481ce8317024400c80e106420c8c17e818b02a6003c36c8a790419062e0a58019001e1b6401e811d94f213ba070c00f1fbe03840a3805c81c30384048801911b20acc33c866f1fbe003c0a3814b005e045c08786cf093e128425e411789de18d2070c091003223641598fdf046a003c36c90c3021a03e459291b1019e051c0a5802f18ea10ac1a68248819f430c7ef90690c720acc1b3802e812306cc007403b83d6057415683cd05e5007e21391f6801f02cc105801f053a00240ca8bdf0db2003c0cb829b034a07cc1d2803b2a060a62007c01f0256003a01fc31f060d003e5ef91230db2082c00f800f032a00fc048829d044e00240cb81a503360a3c0a7889700c2367400081ce807f065425d401f8a96006400f803f019e2af42288117293e1cbc070882b0f0604745e88b60823b006455e91d709c62e342a393ef14cd038600c8abd25d64dbc2b780e1170d045e00c8abd107e44843f692eb229615bc5c68bd12ab5033e06781390032007c01f811d0316527c41f88390fda431c83a8116823b429426a8839218e423208bcaa3151a0b7c975914b15a9033e00c94d501b100fe00c803f01b1007e067801f11b243cc8058667054604e408b86fb040205fc06080af09323394426811d22422aec59a9255217e068a08ec419282212e208bd1e11a2e2aea00fc0190bde0c4c00f80d9004a0c8ca56811d03462cd455086912182338c426856f01c22d1c08b85a7119d068ea56860d0bde135455d8691054a43048e48ce3109e21342b787ef100e44840708631170a0edc2b888cf0a722e2c20b82c10de24954057411da93e47840ad8839157604e426640cf819e0c4c9a9884d22424bfc06788d90546068c146840f00be0b7c49c40cf863208c49a9884b0e3a527c267835522f2429442687ed2242213c40392ff13c2006419080d9063a4bac46188c7081e033c0708315262a2adc2c982b102390c762b785870b120384530895d081e256406182a504822f4483684b2863308c49a9884b0e3a527c267835522f24bfc5ef8fdf0c720c642648b78863318e45ef8fdf11b2199c9a9884b0e3a527c26780c1022605fc2de80b90c6a142428e4231a6a6212c38e949f099e0d540c540e18d024b44070418b863a062c16f823125fe0c64207431d83162c542be856f0c1a133c18e840f218236cc42682310902448433391eb069d0c765ef8681063253bc96884890ac10c660c584cf0bde0ac4342860d06320b7c45c8a97117a146caa38a99253a213c07080cf100e15bc54e862f0b2609cc08e9314863319e4340860d219636ca0c5c4cf0032082c39785ef15461a2c16f818b169208fc302831514a20ac430793ef01c22d3c2b7859326160474a16418b80322a8c16f868b0bde2cdc39784cf0a4215f442a83f308320cfc118818b151908c600c85ef099e23648ca813906321cbc59b8321062a2a8c5a4868b05be08c42be92f7151a0fcc0c78497067e00ec11c4319899e4994426912113c24bfc3428315123a2cc448c840f019e146c5e88b431672475c546431591b20c842448bdf0c0a4e840cf84c8824304846708ee2861f54cc0ad4125961a2b1c5858a0e824304940908dc0860f330c6b7430186ba2f9217dc33f19ad0bde2b782f68347181425d40f1834603c2164c45d09dd07b6017836307d610d405c40ed812605b416480612a5607b408f405f840e017a00cc6290031007631480ec8013002400e41dd8c52077217bc6c50039019e033801c801f003c00e42f38bc20072170c62905c10bb6200801c8123024400e409381260072175c6290c3902ee05d801c85a318a465442cfa1b200720d2c1a500390006000801c859b18a4a0a42c989ca007215fc9a300390aee225801c854318a46c4429f92ca007214ed53b00390a6e4aa801c853335f400e429791da007214ac6db00390a3e699801c84d3348400e42678c522e82131c6291421096e31489a6849318a49ab423d8b1e0072113c72500390856314823c842718a458d4205a89e00720fbd443003907ce1ab801c83d71e2400e41e786860072006c6290019076e3149378839718a48c941bd8b3200720dcc597003906ce385801c835b190c00e41a38c7a00720cec61b0039065e30c801c832b180c00e416d8c0200720b4c62908290576147801c82b31c1400e41338c5216aa095c70f003904a63148606823f194400e411b8196119205fc67f23d502ce3828018809f18e47ef86d90e061c2c00e870d017e013c0bb854b0cfe018c40e805d20160c0c18282a30cde036c2ea81070165017633f8151020600ac28e404f8a960cb4386870b003a1c0c7ef804f11b2494c7ef86390606050c01790130baa236436c867f14f213bc15d80b2809f0cb4386870b0e0618e436c86670cde19e406d804f134e207408384ef00b9041e24d810e809f199c196870d0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x2c402580eb0dce137c26792d5001200fc36c8311135e0db401a8691202e0f4427781970bd61fdca2c8979023e282c4f440b181d601a40ad404b816203acaa3884d0fda012c412870d001e0c444f6836d26de1822058c0eb2a8e212c38e949f099e2094058805d064201a401f86d90dce02f433f8311043a040c27786ed041a00f43679383037d02c62a580ea809703ac2a5868101d61b64373804b2a8e213c42588070e3a02fc27780bd0d3a126c53c82b9056200fc02e80b10642038c2b788e501820874a4f40c180ca181433b93a1262a0f842a180a7099502fe025954710961c74426912101d604ec810836d0e1a27b45e884e31519012e2f780eb2a8e212c38e804b0e1a003c01a86de8097012caa3884b0e3a02f4a4f80eb0dce133c810821d00d20174106820b0c0a241c1909115025d02f62f7860d017a03aa025d54710961c7434085ef0c1a03ac06080f1009602f600786dd017a15a410e404b8db229e44a3849b056620748d9812d017e0084267804b10360b0c2ad40f181d6527c81084cf13ca040c00740eb948e002a071c31f0da503760d48d8d02da047a06dc69b0a25033e6bf8dc48113011c6d4404d8012012c02681df01c60a2203fc31f0c6900fe189805c806b017418f807f00ba0c4c9c18069037e00fc06782c3011200d2067c06900ba0c4c9c181bf1b8205946d68089a14601c44cf407f80ba0c7c03483210626055c03f8767007e304c0448de11bda323c1608dd92546373a044c2c3058e3db47968c8f25463d3a03fc06900ba0c7c044807f039d02266e082c31dc501fe034815700ba0c4c8cf807328ca0c7c090818902c214441908515016601fc06c8197011225a46348c130ace088c26c828b179644dc3bc85bb0e7e10e46818e0281134a8c0d5822b0a6205b408f897f1826087c1b68bd7068e3d8473b82d31f3901fe02e831300d2055ca32831f02c20bf419080b30db206cc335824d0d6501a6191805d80d2004406e86391fbe0172034c01101c2037403486390296050c7ef832d005e034c35b919b0d9e07bc03f89831f6e3cf41638e0080ff0984087406981c23f7c03f80090022037405986390296050c017806909de098434e808904b6041a044c0e101a60372034c07f00d2002406e8635272a096c06788d880ff01a40708fdf002247441488679056618e406d82110c4e019413881c92572098c19e40699fbe002406e818b042a035472f92530976174c06e808f23a2036c1598679048a3f7c00886a700d2151c8618e731ebe3cf40c181b703da3e6a034c0dd0296038405984ef011204a2008c0e10166004406c80088023051c07580dd0022023c7ef832d0e9a467c10893d123a2067425d9345056603c2008c0eb0576051c00780e101ba02cc36c8fdf065a07bc8cd80830c6a515c4be803703b2086c1b686390296050c08b8197005e0dac1b3842b04da0044829806906ee070c5f4828b00fe04043bc92af1af5051e075800f01ba0ca47ef8639028600bc0a3802b02aa043436c846108be065c13683a508560a7c17f86ea82ab4cdc10893d1268602620a3cfdf0c7203740a1802f02a2052c194955501c202cc08684ef04c24ad4087410d834a3eda075c0b301b2038606e810d01d618e40a1817f02563f7c01780e1065a1c34286919b028e1d348cf41479876515c3158be9028e0e9430f85be828f0ce40e5413b8e1a003a091c08312fa0b041ad410d89be03740bf810d0c6a4e54386851f001e051c822822c821b0374047870d01d61d3405c40eb81d603860bf870d001e0c9c7ef81ef0131037606e84df11aa037684b900b01661b64869863906060c1406d82b30bba043458b80dd158a038409d84ef08560d9c136801102bd0386805810d0656055418183050baa425c333863901b60a5419a93c7128212441b6825f21a62c5c06e8d11153e2b140bb817b0cde0c9421583cf211200ac61480e119aa175c50b838110d6048c8c690810bbe06146754295860a179c8698639021a2c5c06e8ac5060619e406d833d0cde02cc21c847b1871043618285dd0baa0c0c15990d320161b640ab9383179e0434038883683df07bc929832c84b7466c851825b065903ae386800f09be3f7c108817f098603aa0f6c051115207b2075c0eb06590226044821101564fd494380731fbe256a131c627057623fc13183ec825316dc7ef90d30286051c017842b06ce12ec8e8866f04221b6414c8161087204a44048009059e011414a4299869a10aa0e4c02f284e0722124c4db065903ae075895a80ff076403f410b95322a9c8268ab28083042c020801909e20924a7e84ed0a5e0bac3648a910d42108400189eb08f20d4c15280ff0f15092614e80410bde53f4124428f827e0a62020c7070402010426980af0bde006436e91751072431c83a813f001501062f7801916020104124d2fb14c9010600c8b0104920a3c09c80af00822aea147c01916020c343838201166a0fec37d82490bde18cc0b783170bee0a3419692cd1b7d092600c8249051e2774085829d827e0a6e2698299861a0c02147c24900320a3c3838201056a2a42147c5ef027e07fc1e34249940a006458082a9157508d654192fb163d06e60de81b900c105760ae94b884630ca414042279f6e0a0419481a59f360b0c70041a3835a0bb20cdc1590032061e1868af8823b) (ReplayFast.packedGroup 6 0x1b540888113218601e403b8029010e055c0ad83170dee4e0c0ed81c51646336434082cd281d00ae31187070006007401880190daa1a84a7e802b0092018c851807900e202040b49346810313840108e6280c7007438194fd003200c4001870705d6055c0ad9011099e0104210943506a60d940ed8895001617c480188410ff214b4364801514d500ae9428cdf08f20c24216952e803b020437e808100061c0c275804100620ca400e8da6800b18ac002401d803a00ac04a80b701020f8c04180030e060cac09982e125b21404031843101be054407d401d8056025405b808107be0f8c1eb808300621c0c276800309d60104311832902f605dc0bf86d50d7e002c9438fb107f6369c04f820f0bd200747d6409f8d02018c22389731b62042a04ac08100560f8c1eb80310e06000c27580410c460ca436a938313b2369c00e8fad001500ae041808100621c0c37a84ed09d60ca40bf802a81070204276926e81030c8c7db803196fe00c4381804080631c1c0418095003202ac18685ef0062134c36e88411072210c3dd8807218e1c7c1b984d3003217bc10b88ef11d6002c10483fb038e2e74a88808109fe183c061809f02ce1cc42c487d4806300640188aec8157002c1868aef22ea2be2041c08309e253f400c800b07f6135c38180410b520baca0f4083a9fa1c0c186808300321c1c5444083803214bc020870705be4fbc041409580321c0c0f28019012a017c01880aa812b00645bf89d5012a02ae3838646812b002c00c90a51072431c420880709e2351489d861701070bac36440318062210c38f800b09ae0feca65405f86220ada018d179001500ae015800d1f6605ec6dd81511f6a13cc21882671f6100ae19584ef0c4600640158c2300bd00ae19584ef0c460064006802b1f6600c4323402b865613bc020862300323114015805f8062191c6dd4031803248a40058105006245d431f8af880570cac0bd8177001a05440a793ff086200ac45b8239034e01ec1a8402b801a191c6d381e912e636c40674025801a13bc37e86230e06010400c8bcf184600944be802b03360064005810522ea00c631f8aee8057003427786fd0c461c0c0208019179e308c012813906f2120c0159441005b135c005402b8032133c00585ef22f220e4863820914a64bec576402592fa2f3c1bc80190062191c0f78483056e009401584f501065104110815306ed00ae5e783790056515c04a9045196900ae193855306b61aac77d4025805a30ea006c003004e003428484ee801b00ac006805f063e073c015800d00064e9c5f6815b0486009202fc635274e14a2006d2010056000c006832101aa0a048cf82930522036401281610946129c67b400d8056000c00681350d9e0c7c06c80250502128c047816127060344439805f0155003600680d718f10036006822a805b0fec005400d80560484001800d18123b8c72b86cb01b237b4278811a801b00ac001802d01b213c40068eef05863702016c6cb005a3312006c02b000623dc3ab873d001a399c10c8df8801b0b0c0ef80231c0a332c63186cb1c060364006816b1b9e4e0c10d82450231009e06d86cb0006406c0bc81450dae036c33f8423095202b40758293004e1af40288675016a03c2013c0db01d60a4c015824901b603ac1498003203605e40a481450dae108c05680e5074e009c1ea83d7174e03e2072c0eb01b60a4c001901b02f2051421184a9095602b436b802b020e099407c93bf03f204bc67b80e4820f03ac06d82930006406c0bc8145084602b436b80f901e3189c5d340eb81b6406c001802b015a03ac18d82490056000c80d80ad063605e49008e5f12fa0d6c161872081d7136c06dc0032036036205fd1bd162102ce80d8b00812345e441c903f1082201c3dd83fb09ae17bc911907d240a170c2e494e902ce02441e140b188321a5c8d0916681230784a2a404b8cfa036a005c09101621c1c095800b2036012c2f782a7061a2e5459b40b1812202c400580b3017e17bc41d91bc817f012c5a08b370e5e0a3a059c1b3009602fc2678b5501662cdc0058aa3030240ac6ad40bf80962d540598b3700162a8c26e830d05be3ed418f8f908167012c5a084d3001604fc1868108816302440058b7f016202cc0ac8a8d0e06010434482a706be066441c40b3801602c409f8159053618fca7e8a4a81632dfc00580b102b218fca7e8a4881632dfc597800b151a05643818041152e120c2f78c4c812300fc048804b016601745a0812b0166012c5a08321154602c409d89ef04ee1c345aa831f0622316a048c04b012202cc2a58b36812302c4048804b016627bc00784d3017e527c0d940bf8166012c551805d054a003c36c8c5110822a343fc80bf195e29e205fc00f0d3a02cc0258aa300ba465496a866728b2126c5a78a0b01c502c602580b314a1024602580b315464084420883f10861db43bf91210e3e02445aa902110821dd402582a518a206cc54683cb283a2d3a048c4d303fa17f4345817d06220a9415582df14da554453981930b39012e02580eb0122012c095804b036603ac01f80b11496279410080bd8c2a15a2058c0eb0162052c09c803f017a1f94524938f13c502c6075806902ae03ac2a580b0817b03ac01f92351ff6289a058c04b0162133c05e81b30dc220e47fe80eb007e48d49328a4e817b)) (q (ReplayFast.packedGroup 6 0x772066c0030199037e00181f481b7000c0e840d98006114206bc00301d10356001820c81a7000c48a40d180060932067c0032259032e0018886818b000c4ef40c180061a9205ec003146502e6001831a816f000c53e40b5800622ca058c003115d02b60018af68157000c52e409f8006254204cc003129902560018a828127000c58f408f80062e4a041c00309dd02060018ab080f3000c549407780062c0a03ac003121101ce0018a6680db000c5c6406b80062af2033c0031445019600189ba80c7000c5034061800627ea02dc0031439015e001888a8083000c5894033800629da017c003170d00460058057040200bc852883f10721dfc7fe92650006010402b800f040200445638a0f006601b2020c00b000600bc0208b0d2a9e2a2202bc1b30006010402d80571619016e001805d007e1b6401780110a42015c5638a6f001600c4353867f054a02c45b489110d3a29e407182b1236251645cf87eb108e06d416082c51ba5015e029802f805e010457c8057001e06cc001802f00822be402b8069001e2acc5c091e1099e040c006820c80af000c005802f1702010457c803f14be185400889fd03fa08a2020c003005e010402b887d1701015e001801100ae17d4017872f061a1b9441c903f218e2f9a02bc87d00830104017806280a70b9c005404180062b1a017c0530ab200bc177830d03660804523804080a7000c06c804b8ab2009a017c4dd2056000c017854b161a080400892ff00a600bc02591890003000c26e820d032a00242a58001040e0c6c1d9832c80a7000c2a58aef15122c340b780570929012e001854b15122c3400885f50c8e4e62017c54b0366000c5448b0d002200bc26e86a72182213c3f788db067e359c488800c805f000c54482a5161a1a44008853123c243048e484cf109a0b0433f912105ae495407f8aef0d3a126c2204011800600bc10080111a922e6401f800f14d202f4304404581260182008c003005e08040228ac700222c34186804b042e002c2fd94a100a30a9416f868b0efe448415582cb05ae1d0c16a404b808a004400181248023000c0228011007e003c2a58a6f141e00cc5c080d90016237c420841b040a2e7a022c2010d0a011418682a7204901160088201008a012c0058a890d02400c41f87ed04ba4bac50f816c809708043428681007e4a740b6800b0bf6400c999883f0c2a0974516404580220c44022800f0a960db44fe954f001501160058a892a9e156457c401180060804018801112ea0114323830d00ce2a24577800b05be45d457c84dd041a1204259882b0f064952022c01112ea00c40b68681040201140258a8904ba20fc801800a80971a14812404580220804020c00316d22b1c34b8b0d018a2f445c087852046015c9024011800600c40048201007e003c2a584ef002201a402080071efa3bbc0658045130a26045638b6914de283c5c082a504ae09d424388d2808b00247be852b10960c7c38e8f930ce6014a020c0030a9613bc00780348067000ca42403180060362017c0410066241c30281b30cfa00c436c820b17be01a402e832104764c540cf80a9014e00bc0f1805100c2034c8ca866f008a00345918136808b241c33e8517049e150c071403183660114025856b00b640ac267803080b7016c43e8063861a110c559405b80160b9c57c404b808a012c2818aa6809706cc022868f00964a740138186809745d40054045800600cc56382a5008a2da434b804b1702106402d80c51619016e0018ac7007e29bc0ba865d173d012e00186d7006606cc1d386bf14de18fc2a58b0c808b01140198605036651740018b0d28ee000c2f78015188629ba022c003006618140d985ef1702012c005839f008a2c3418680150dca29bc420921f0f7648ec9c840458d4e244434e867d0db22f7c53c82b100ba019419080e3210a016c98a80c10a82029c0354033800606cc2f780450066283c1888063007e29bc003860f03fa51745c0804b24262104038d5150015018e0018033141e06cc58692f1220e315a025c0030e5d00ce0198063036500ce00181b30d4e2b1c1b680ef009600fc0198a2c8097000c0d98ac70c1a00e45444045800606cc0228ac706da2a9c347804a808b06cc022806380c621f44eb91e1099e0d5410e40638b2a06ca025c3112539011600181b3141e2da41528311008a1644005806300e20034025407180062c340058b6914fe2e02031c0030a96001c0588b80808b000c5b48697054a283c0d98b9f008a2c3401f8a6f283a06d43b991210fee48dc19982d8808b000c0d98b9f141e000c0ff860b054a2da42f7800b04a2009c5c04041881e06cc0018b9923c221f42678b0506aa2de2018c5ef23c242c45604027804e0962015c19d02b90096a8c9262803b063c17b400585be001200cc4d72a6a45e2002c68b036a409a001c1590e0e1c0c001801d0062006436a8623000a13b437e84eb00820094022802b1ae5011677381651d421ce4270832d1b4e08cc04c402baa62055c9c1942f003a1b5414685f7008a0cb2012c0251b7e0f5c1f1952f01ce396c7d88fb31f5e37c407a8381196100160188005062e3eda002c01d006200ac66f8309011e1c0c00c86d501724e0c72f946500ea01cc7be9189296a1d349ff8c23029a1bdc5a682a1034e0d440058005077100ae0158703003a) (q (ReplayFast.packedGroup 6 0x251c1f180030d3a126c01e8809002600fc01b80cf004a00bc6938031064208dc07b8c2314f2179431394d0807b000c009803f006e033c012801b002200bc693856f0bde0c3c9c884cf00160cfc37183fb10821eec40383bf0b8218b2018c003002600fc01b80cf004a006c008802f1a4e15bc2f7832d12fa09cc18784cf00161b8c8488436805f000c24d869d05d20c7c3668327006200bc926807c8063251c8cd8086805f0f8c404919b285d0096012803f002600dc067817f00220ca40bd8177000619fc693849b084215bc223833f04d619042d2860900820bc4a40802e804b00fc0098037019e05fc1918003004e020c7db40158bde00dc3648015016d004e02185590062006c008949f10861c7c41c90c71082201c3dd8047002617bc01b80030d4e002c1fd88c1007a014c307863f018618c403a807704f22e74012817109fd014e297913b00e500f600d801100160fec018949f10861c7c41c90c710821eec02385ef048a00f4a8882bd09fe026c09c816f02ad00f601b803d00ed01462b780e2808f006c008800b07f600fc0218031002600dc00186a7293e210441f883910861eec89090c70e3e2304a2e8047016a02f403984fb09fe0a948469259024e54640b9816324c60b7416b40478036004400583fb00ba000c34e80310bde183c0b3856f09f6120433f80e28087006c0088031002617bc01b80030d4e026404f949f1082210c403871f008602b401f80ab0016183c06183fb02ce18c427d84ff03c2049c1c292628087004c01b80810036004401885ef061a0054048800a8027004c018c02d0061004e22685ef006e000c00d8011004e1b7441c90c71ffa004c122803f00164604074803d861a024403540138bde113400d86dd10723ff48638003004e004c5ef8083022601a402e8321063e00f49c181ce8027113400d80110006009c2f780370016460400980e88073004c03b40378062002c26b88812a8d00c6001801f8e1a004200dc70d0005005e0018ca30ad60032009d2fb00e5000e0188003002600fc00582e7002e00dc05940178006004c00b8031001600fc00d949f047e183400f9353109e2134955912114da103a00dd4451071005e01880030026005c9a9884b0e3a25ec01f8042802f004c01f80030c1a005c01c81e512f620e47fe90c11521005e009803f006e2772009c01700a2212c38e949f099e004c018832101c205fc80d830f0062406c0bf80170026000c028884b0e3a25eca4f84cf014209cc2f7884f100e115419080e1064e0d6c31a850909c60de4355801b00ae02bc058836d05f22772021c08b0015005e001803100a2212c38e897b002e0c342974017801e52b400582e7204226ca009c0030c1a17bc0188051109e21344258775100e1fb438e897b00b21a1400b8013001e002c17380470ce218c40518043017d011e2f7800300a2213c403884b0e3a25ec02c80470c1a005c009800b05ce003c3ba80310146010c02940478c1a30dc2c48b148087011c02182550406406c47a40a38006002c173800f00620c3480d88f280a7000c028884b0e3a005c009800b07f20fd442788070186003c4bd80590d0a21343f6803102fe13c433180a30c56014a051c0030d0a17bc018817f19c63b3c18f856f0b99005e06480508027000c028884b0e3a25eca4f8059109a1fb442788070bde00c400992fb10ce218c00b856f26d203ca045c2e72036275200bc08b04f209ec342817f09e202fca738b1518d60b94160838101461c9c75e87312686029400b938319dd02fe2c380b9017d022e342860d02fe13c4671863105c615bc1fa81d31d9e0c7c0754053962a0b6c05c832c8027000c028884b0e3a25ec02c884d0fda448401884f1295a0db4009805304f61a1443a887126d22f4453682df0b0e04042aa401380060144425871d12f6016442787f906da523401894ad01c21a1442687ed100e1dd430685ef02fe13c467182530c620c7c2b7858900a621c450081d31d962f3428480130019016600180511096408c42787750c1a00c40bf801b011602c402c80cb295a014c50240cb81722774767927720f502c6001800f01de002c173805681170db4007830d1521015e1868b0080a3551c001c003007e039401bc03102fe14442f790352379000e01880db0062000ca5680e10642003c0bf8037016202d405e80d700ca01cc16f897b000e20fc288831f248e1fb47b58ed91f22106497584b304fa09fc0454037864217bc018817f09e2183c02881fd04ee4084188831f044a33c47668841107e3dac01b81930eea201c3f686a904a6074c318405189e20db40318051214a002a028c2a505be1a2c02b80cb108220fc40391210fda2f4481392eb096609040d7858720da030c005400381ca17bc17780030bde4bec18692e5036202f441f882d16160142077d01b006103ae66d8ccf0a122f3205fc58902fe13c413d862b0cc63bcc2868ef880a34dbc028407b80be120c0f2401f8016007c26b801080db06541038f030055007e80d812b099e03fc87393ff01d6003400585f1184604e40bf816b28da2d8c3308c6f076a10c400f8b4d1b3e0cfc03d8339070e069c07791c7017e135403640ef81724e0c09140eb892e0472036c0ef00da036c34380ea81df551c8ad830a81d7036c06c83f3005d000e001823481d3000c10940e58006) (ReplayFast.packedGroup 5 0x2f4c68a401b800600440b892d50366003c034803f0012068c943804901ba285438b81c10112031a00cce4f009235a200bc00300ba0c7c0d9800f00d200fc00880bd00e602545b991790f0a20e486380d7057a0b7c53681631db100360058003002e065400a81b3002217ec006807722f220fc3bf803901b22b74a66400d8bf60044016800d219244ea006c003002200545b9882d0f0a005c01681b3012601e48bc884110721fbc3dd90c7001a014c00c924d000a1b2200cc0030366024c2b792ea801b000c0ca8009033a487ca66809b0152063c506800d07ea0104a7981e6802f002c00a801109ae006c00e91791072431c8bf841f0cb601e45b9882d0032000c00881b3012645e441f801701890066008817307fa006200ec0111f1644ea00dc06b00ee488c031401780061dfc03a80cf02620aac975801d008100560018011036600b400585fb22f220e47fe8ffb15e2494455d400d8006002c34081a1008a1274006833f069a4fb41e083f505e5004e001828700aa0a0a006c44701a210c2001c013004e0054006860f0036004426981911082201c001860904ee53a40054003802e004c01b800d004e005400d8011267a134c0c888410ff2008400186d906da0a9497c8c5100b6018430f83db14f1005e006933d00610036001801f006e004c0108065002a033401980b50006009c33f84d3032214dc037856f0ae214bc05b804f0d36038c926800c802b009c0108013006e000c00a803d01ae02f4027870d054a00440fd897b102e314418f80ab002e002c693856f005d00f601e827703fa183c00180270e1a00440eb800a807b0054001867d004e004c01b836d054a1c3402e801109a6527c4208c51100e0184005869d093615ac028802e802b004c01b80cf0042005406280790a5e00f43648043108225ea021c775283900f601380030b22002c46f88410f761db404e818f007a007a00ac027002a13540054015806e17bc01080d30026033c00186e5108220e43dd903f008e010c00a870d000616440098011007a4d0c68d4047a2920192021c60b0a46009c2f781ff00e100f6001802710f20bec005402f804217bc01b8167055e183c05b40278006009c025802e80630084009803700ca18fc062402f804217bc01b8038804f009c0038021002600dc2a5807300c609dc4bd88410376002a013c013006e152c012c31100c500860178025007e004c01b80cf0bde000c005801b0022135c3718839218e40fc0188021022200f409c82bd004e01dc9788062807b0c241eb82368063006c008803f002600dc067802f001a00940018895004e020a017c5590006126c34e803d1012)))) (q (q (ReplayFast.packedGroup 4 0x21401d877719a607c439a856d1b36003401481a7253203b438c8115002f08ac2f181df050a0fdc1178efc801b000c00480070646334c06881b3001e065418f8011031a07cc33a9503087616c41b8804c800f000c00380050366003419483b301aa005626e8082801b001400380830fba000c004832d02a200347cc8fb5058637fa006c02d0021001e086800300ba001c0ca800503660ca498f807f04620ecca5a919f01aa054c90f400780060024003832d000a49bc11380030012001c196800502de04e47db805f019e12540794007800600140d980090652001c006826f10be04d40468a19028209a2006c003000a06cc0088fb700f63f6a003d31f0c6900162ac800303660054006803f001e001404780670622037a002c003001a0054008800b22f220e4863883f2242005c0d9800f007e001c01282bd02724b54a2c831106da001402d40078006003402e831f002a0044005917910861c7c41f87ed224221043b680170bf6135c0d9800f0012001c035806301b207f425992eb054a29b45d98f6b2aa2122c6b840078006001c00891791072431c42087bb032e17ec034803f001249640be83c522fe0af420f8139027a4b54a2c81cd00323b3476182470496545200cc13900ba0c7c034803f002205cc0b281630032006c6ae8d9503aa) (ReplayFast.packedGroup 3 0xc0088007036600240ca800f0172002ca66921f0136003405d802b00da069c828868103ee08f41fa833f005a0f043dd884122ed00360018195000e06cc00780b9243e02a410394cd048a0c8c00582170022001418f800904ca008c3cf800d0cd20304042803b0eee06e40de8cd303ee1cd408a81a71832366c6119201002d003600180070366003c05c8195040e487c053879f299a06741228217000a0c7c1918009001a54c40a681531846025c11580e701aa004c42f8779034e1cfc45b80fd1809003662f8003000e0c8c0ad8011004606540d9800f0172487c0548265040e53340ce82450016085c18f800903d6)) (q (ReplayFast.packedGroup 2 0x1c19188951dde480494393f28013000c00880050012001c191800f19a6003418f816102ae1374861800b00263e4c7be8fc11bf2399c0ef83f70b39004e0028011006a033c4ea88fd00bd003e00181ad001a0014003831f0646003c0ab90c3039e021463f8c9905863012007c003052e4a1c6c38bec801b) (q (ReplayFast.packedGroup 1 0x2400a800303660014003832301aa09bc004808300022242004c003002200140d9800d001200d406781e501e62a5402f40098012003c0068011000a) (ReplayFast.packedGroup 0 0x1812b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31474 : (runProg 6 (evenMask 217) (s31474,get4 s31474 0) p31474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h31 h47 h62 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u26 Z2953 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s31474 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1036 53),Z5167,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2050,(R Z6146 u74 74),Z2050,Z2050⟩,⟨(R u117 Z2780 117),(R (R (R Z7142 u31 31) u47 47) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4174,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),Z5309,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7287 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4408,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1495 u94 94),Z5563,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6826 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3263,(R Z7465 u47 47),Z3263,Z3263⟩⟩,⟨⟨Z811,Z4669,Z811,Z811⟩,⟨(R u4 Z1836 4),Z5822,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,(R Z7005 u31 31),Z2679,Z2679⟩,⟨Z3570,(R Z7654 u31 31),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,Z5189,Z1093,Z1093⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6253 u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2845 117),Z7190,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4228,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1231,(R (R Z5451 u91 91) u102 102),Z1231,Z1231⟩,⟨Z2278,(R (R Z6589 u31 31) u47 47),Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R (R Z7353 u31 31) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4496 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5672 u102 102),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6904,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R Z7509 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z903,Z4712,Z903,Z903⟩,⟨(R u53 Z1888 53),Z5847,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2705,(R Z7042 u74 74),Z2705,Z2705⟩,⟨Z3632,(R Z7720 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R Z1127 u94 94),Z5231,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2183 106),(R Z6340 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2898,(R Z7217 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z340 4),(R Z4334 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1299 26),(R Z5489 u91 91),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2334,Z6716,Z2334,Z2334⟩,⟨(R u128 Z3090 128),Z7412,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z624 u14 14),Z4606,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1724,(R Z5692 u102 102),Z1724,Z1724⟩,⟨Z2601,Z6926,Z2601,Z2601⟩,⟨Z3417,Z7540,Z3417,Z3417⟩⟩,⟨⟨Z950,(R Z5093 u91 91),Z950,Z950⟩,⟨Z1946,Z5982,Z1946,Z1946⟩,⟨(R u53 Z2728 53),(R (R Z7079 u47 47) u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3718,(R (R Z7756 u47 47) u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4130 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,Z5286,Z1167,Z1167⟩,⟨Z2221,Z6426,Z2221,Z2221⟩,⟨(R u121 Z2931 121),(R Z7251 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4368 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1404,(R Z5525 u102 102),Z1404,Z1404⟩,⟨(R u103 Z2429 103),(R Z6769 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z7440,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z4630,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R Z1791 u39 39),Z5795,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2649,(R Z6972 u94 94),Z2649,Z2649⟩,⟨Z3495,(R Z7609 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z989 4),(R Z5129 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2020 103),Z6058,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2748 117),(R (R Z7115 u47 47) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3758,Z7801,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1056 117),Z5172,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2055 u39 39),Z6170,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2806,(R (R Z7164 u47 47) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z206 65),Z4186,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R Z5424 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2252,(R Z6538 u94 94),Z2252,Z2252⟩,⟨(R u57 Z3002 57),(R Z7297 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4419,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1499,Z5568,Z1499,Z1499⟩,⟨(R u128 Z2486 128),(R (R Z6845 u47 47) u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3307 128),Z7472,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z5828,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2684,Z7018,Z2684,Z2684⟩,⟨Z3577,(R Z7679 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R Z5213 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2121 121),Z6286,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z7194,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z268 78),Z4238,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5475 u91 91),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u106 Z2282 106),Z6602,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3061,(R Z7366 u31 31),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z566 4),(R Z4501 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5676 u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6908 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨(R Z915 u90 90),Z4727,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5859,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2710,(R (R Z7050 u47 47) u74 74),Z2710,Z2710⟩,⟨Z3639,(R Z7727 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5250 u102 102),Z1135,Z1135⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6358,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u128 Z2902 128),(R Z7228 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4340 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5494 u91 91),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2345,(R Z6722 u31 31),Z2345,Z2345⟩,⟨Z3094,Z7421,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z634 78),Z4611,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1740 106),(R Z5697 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2608,(R Z6936 u94 94),Z2608,Z2608⟩,⟨Z3427,Z7576,Z3427,Z3427⟩⟩,⟨⟨(R Z967 u91 91),(R Z5097 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2004 103),(R Z5994 u31 31),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2735 53),(R (R Z7086 u31 31) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R (R Z7763 u47 47) u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4142 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,Z5292,Z1177,Z1177⟩,⟨Z2225,(R Z6454 u94 94),Z2225,Z2225⟩,⟨(R u121 Z2935 121),(R Z7255 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4376 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1438 96),(R Z5529 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2439,Z6785,Z2439,Z2439⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7447 u94 94),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4638,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1803 103),Z5801,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2662,(R Z6982 u94 94),Z2662,Z2662⟩,⟨Z3505,(R Z7627 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5133 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2024 103),Z6082,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2752 117),(R Z7123 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R Z7815 u47 47),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z5178,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2065 103),Z6206,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2817 53),Z7176,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4198,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R Z5428 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2266 u42 42),(R Z6549 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3012 57),Z7303,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4482 u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z5574,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R u128 Z2492 128),(R Z6885 u74 74),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7483 u47 47),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u26 Z869 26),Z4690,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u68 Z1859 68),Z5834,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,Z7025,Z2694,Z2694⟩,⟨Z3591,(R Z7693 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z1114,(R Z5219 u91 91),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6306,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z7198,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z295 15),Z4250,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1279 121),(R Z5480 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6634,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7399,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4510 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R Z5681 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6914 u47 47),Z2560,Z2560⟩,⟨Z3375,(R (R Z7522 u31 31) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z924,Z5064,Z924,Z924⟩,⟨Z1929,Z5867,Z1929,Z1929⟩,⟨Z2716,(R Z7070 u74 74),Z2716,Z2716⟩,⟨Z3645,(R (R Z7735 u31 31) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5257 u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨Z2908,(R Z7239 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z361 68),(R Z4350 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1343,(R Z5499 u91 91),Z1343,Z1343⟩,⟨Z2350,(R Z6734 u74 74),Z2350,Z2350⟩,⟨Z3098,Z7428,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z682 78),Z4619,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1761 u102 102),(R Z5702 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,Z6942,Z2613,Z2613⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩,⟨⟨(R u4 Z973 4),(R Z5103 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2009 103),(R Z6018 u47 47),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2739 117),(R Z7093 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,(R (R Z7779 u31 31) u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4157,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z5298,Z1181,Z1181⟩,⟨Z2233,Z6486,Z2233,Z2233⟩,⟨(R u121 Z2939 121),(R Z7261 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5554,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R Z7451 u94 94),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z765 15),Z4650,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1818,Z5808,Z1818,Z1818⟩,⟨Z2667,Z6990,Z2667,Z2667⟩,⟨Z3536,(R (R Z7643 u31 31) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z1012 68),Z5158,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2028 103),(R Z6102 u74 74),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2756 53),(R (R (R Z7128 u31 31) u74 74) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3783,(R Z7837 u47 47),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5183,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z6224 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7180,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z225,Z4220,Z225,Z225⟩,⟨(R u96 Z1222 96),(R (R Z5447 u91 91) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2270 106),(R (R Z6560 u47 47) u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3026 121),(R Z7333 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4489 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1594,Z5580,Z1594,Z1594⟩,⟨Z2498,(R Z6897 u74 74),Z2498,Z2498⟩,⟨Z3323,Z7499,Z3323,Z3323⟩⟩,⟨⟨Z887,Z4700,Z887,Z887⟩,⟨(R u68 Z1864 68),Z5842,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R Z7034 u47 47),Z2699,Z2699⟩,⟨Z3596,(R Z7701 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1123 u94 94),Z5227,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2173 106),Z6318,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z2893 128),(R Z7205 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4321 u91 91) u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1290 26),(R Z5484 u91 91),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6666,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3086,Z7403,Z3086,Z3086⟩⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5687 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R Z6922 u94 94),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3385,(R Z7529 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z940,Z5070,Z940,Z940⟩,⟨Z1937,(R Z5958 u74 74),Z1937,Z1937⟩,⟨(R u53 Z2722 53),(R Z7074 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R (R Z7739 u31 31) u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3938,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,Z5281,Z1160,Z1160⟩,⟨(R Z2214 u47 47),Z6394,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2926 57),Z7246,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4355 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1367 u31 31),(R Z5505 u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 Z2375 106),Z6753,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7434 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4625,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z1787 u39 39),Z5790,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,(R Z6950 u31 31),Z2639,Z2639⟩,⟨Z3471,(R Z7595 u94 94),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z982 4),Z5109,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2013 103),Z6042,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2743 117),(R (R Z7104 u47 47) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3738,(R Z7787 u31 31),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4166,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1189,Z5303,Z1189,Z1189⟩,⟨Z2238,Z6506,Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R Z7275 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4394,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5559,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2472,(R Z6809 u31 31),Z2472,Z2472⟩,⟨(R u128 Z3245 128),(R (R Z7458 u31 31) u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z797 78),Z4661,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1828 4),Z5817,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2673,(R Z6999 u94 94),Z2673,Z2673⟩,⟨Z3547,(R Z7647 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z1018,Z5162,Z1018,Z1018⟩,⟨Z2042,(R Z6126 u74 74),Z2042,Z2042⟩,⟨(R u53 Z2760 53),(R (R (R Z7134 u47 47) u74 74) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),Z5168,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2051 u39 39),(R Z6150 u74 74),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2783 117),(R (R Z7149 u47 47) u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4175,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1204 u32 32),Z5311,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2248,(R (R Z6533 u31 31) u94 94),Z2248,Z2248⟩,⟨Z2999,(R Z7290 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z500 15),Z4410,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1496 u94 94),Z5565,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2481,(R Z6836 u47 47),Z2481,Z2481⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7466,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4670,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5824,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R (R Z7006 u31 31) u47 47),Z2680,Z2680⟩,⟨Z3572,(R Z7656 u31 31),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5191,Z1095,Z1095⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6270,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7191,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z251,Z4230,Z251,Z251⟩,⟨Z1235,(R (R Z5453 u91 91) u102 102),Z1235,Z1235⟩,⟨(R u106 Z2279 106),(R (R Z6590 u31 31) u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3039 121),(R (R Z7359 u47 47) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4498 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5673 u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6905,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,Z7510,Z3351,Z3351⟩⟩,⟨⟨(R Z911 u90 90),Z4718,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u53 Z1891 53),Z5849,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2706,(R (R Z7043 u74 74) u94 94),Z2706,Z2706⟩,⟨Z3633,Z7721,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1128 u94 94),Z5232,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6342,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u128 Z2899 128),(R Z7218 u31 31),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4337 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1300 26),(R Z5490 u91 91),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2336,Z6717,Z2336,Z2336⟩,⟨(R u128 Z3091 128),(R Z7413 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4608,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1734 u42 42),(R Z5693 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,(R Z6929 u47 47),Z2602,Z2602⟩,⟨Z3418,(R Z7554 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z956,(R Z5094 u91 91),Z956,Z956⟩,⟨Z1948,Z5986,Z1948,Z1948⟩,⟨(R u53 Z2729 53),(R Z7080 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3719,(R Z7757 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4133,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1169,Z5288,Z1169,Z1169⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R Z7252 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4373 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u26 Z1409 26),(R Z5526 u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u103 Z2432 103),Z6779,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7441 u47 47),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4632,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1792 103),Z5796,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2658,(R Z6973 u31 31),Z2658,Z2658⟩,⟨Z3496,(R Z7615 u47 47),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z990 4),(R Z5130 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2021 103),(R Z6061 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2749 117),(R (R Z7118 u74 74) u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,Z7803,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),Z5174,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2061 103),Z6174,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2807 53),(R (R Z7167 u47 47) u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4187,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),(R Z5425 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2259,(R Z6541 u94 94),Z2259,Z2259⟩,⟨(R u57 Z3003 57),(R Z7298 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z4420,Z517,Z517⟩,⟨(R u26 Z1505 26),Z5569,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2487,(R Z6846 u94 94),Z2487,Z2487⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7476 u47 47),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4678,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),Z5829,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,Z7020,Z2689,Z2689⟩,⟨Z3579,(R Z7682 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5214 u91 91),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7195,Z2878,Z2878⟩⟩,⟨⟨(R Z277 u102 102),Z4240,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5476 u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u106 Z2284 106),Z6606,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3072,(R (R Z7367 u31 31) u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),(R Z4502 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5677 u102 102),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6910,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,Z7518,Z3357,Z3357⟩⟩,⟨⟨(R Z916 u90 90),Z4728,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u117 Z1914 117),Z5861,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2713,(R Z7053 u74 74),Z2713,Z2713⟩,⟨Z3641,(R Z7730 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1136,(R Z5251 u102 102),Z1136,Z1136⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6361 u94 94),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u128 Z2903 128),(R Z7229 u31 31),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4342 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5495 u91 91),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2346,Z6725,Z2346,Z2346⟩,⟨(R u128 Z3095 128),Z7423,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4612,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1741,(R Z5698 u102 102),Z1741,Z1741⟩,⟨Z2609,(R Z6937 u31 31),Z2609,Z2609⟩,⟨Z3441,(R Z7578 u94 94),Z3441,Z3441⟩⟩,⟨⟨(R Z968 u91 91),(R Z5098 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2005 103),Z6002,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7089 u74 74),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3727,(R Z7764 u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4143 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5293,Z1178,Z1178⟩,⟨Z2226,(R Z6456 u94 94),Z2226,Z2226⟩,⟨(R u121 Z2936 121),(R Z7257 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4385,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1439 96),(R Z5531 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u103 Z2441 103),Z6787,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7448 u94 94),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4640,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,⟨Z2663,(R Z6983 u31 31),Z2663,Z2663⟩,⟨Z3506,(R Z7633 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5134 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2025 103),(R Z6090 u47 47),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2753,(R Z7124 u74 74),Z2753,Z2753⟩,⟨Z3776,Z7819,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z5179,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2066 103),Z6210,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2819 53),Z7177,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4206 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),(R Z5430 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2267,(R Z6553 u94 94),Z2267,Z2267⟩,⟨(R u57 Z3013 57),(R Z7304 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4484 u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1581 96),Z5576,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2494 128),(R Z6886 u74 74),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3317,(R Z7486 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z875 26),Z4692,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1860 68),Z5836,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2696,(R Z7028 u47 47),Z2696,Z2696⟩,⟨Z3593,(R (R Z7694 u47 47) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1115,(R Z5221 u91 91),Z1115,Z1115⟩,⟨(R u106 Z2163 106),(R Z6309 u94 94),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2885 u64 64),(R Z7199 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),Z4251,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1280 121),(R Z5481 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6646,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u128 Z3083 128),Z7400,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4512 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1680,(R Z5683 u102 102),Z1680,Z1680⟩,⟨Z2576,Z6915,Z2576,Z2576⟩,⟨Z3376,(R Z7525 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z930,Z5065,Z930,Z930⟩,⟨Z1931,Z5870,Z1931,Z1931⟩,⟨Z2717,(R Z7071 u74 74),Z2717,Z2717⟩,⟨Z3647,(R (R Z7736 u31 31) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1154 u31 31),Z5277,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2204,Z6378,Z2204,Z2204⟩,⟨(R u57 Z2920 57),Z7243,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4352 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,(R Z5500 u91 91),Z1349,Z1349⟩,⟨(R u62 Z2351 62),(R Z6740 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3102,Z7429,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z687 78),Z4620,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1765,(R Z5704 u102 102),Z1765,Z1765⟩,⟨Z2623,(R Z6943 u47 47),Z2623,Z2623⟩,⟨Z3467,(R (R Z7588 u31 31) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z976 4),Z5106,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2010 103),Z6022,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2740 117),(R (R Z7097 u74 74) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7783 u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4158,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5299,Z1182,Z1182⟩,⟨Z2234,(R Z6493 u94 94),Z2234,Z2234⟩,⟨(R u121 Z2940 121),(R (R Z7262 u31 31) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4389,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5555,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2465,(R Z6797 u31 31),Z2465,Z2465⟩,⟨(R u128 Z3242 128),(R Z7455 u31 31),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4656,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1822 4),Z5811,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,(R (R Z6992 u31 31) u94 94),Z2668,Z2668⟩,⟨Z3539,(R Z7644 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z1013 68),Z5159,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2029 103),(R Z6110 u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2757 53),(R (R Z7131 u74 74) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3784,(R Z7843 u47 47),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,Z5184,Z1087,Z1087⟩,⟨(R u57 Z2097 57),Z6226,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2836 117),Z7181,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z228,Z4222,Z228,Z228⟩,⟨(R u96 Z1223 96),(R (R Z5448 u91 91) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2271 106),(R Z6561 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3027 121),(R Z7334 u31 31),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4490 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5581,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u128 Z2499 128),(R (R Z6898 u47 47) u74 74),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3325,Z7501,Z3325,Z3325⟩⟩,⟨⟨Z891,Z4706,Z891,Z891⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨Z2701,(R Z7037 u74 74),Z2701,Z2701⟩,⟨Z3613,(R (R Z7702 u31 31) u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1124 u94 94),Z5228,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2174 106),Z6322,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2894 128),(R Z7206 u31 31),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z334,(R (R Z4322 u91 91) u102 102),Z334,Z334⟩,⟨(R u26 Z1293 26),(R Z5485 u91 91),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2322,(R Z6678 u47 47),Z2322,Z2322⟩,⟨Z3087,(R Z7408 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z612 15),Z4596,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u65 Z1700 65),(R Z5688 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R Z6923 u31 31),Z2598,Z2598⟩,⟨Z3412,(R Z7533 u31 31),Z3412,Z3412⟩⟩,⟨⟨Z941,Z5072,Z941,Z941⟩,⟨Z1939,Z5962,Z1939,Z1939⟩,⟨(R u53 Z2724 53),(R Z7076 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R Z7746 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3942,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1161,Z5282,Z1161,Z1161⟩,⟨(R Z2215 u47 47),Z6406,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2928 57),(R (R Z7248 u31 31) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4358 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R Z5507 u91 91),Z1394,Z1394⟩,⟨(R u78 Z2378 78),(R Z6754 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u62 Z3178 62),(R Z7435 u31 31),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4626,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R Z1788 u39 39),Z5791,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,Z6957,Z2646,Z2646⟩,⟨Z3472,(R Z7599 u31 31),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z984 4),Z5111,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2014 103),Z6046,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2744 117),(R Z7107 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3739,(R (R Z7788 u31 31) u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4167,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1192,Z5304,Z1192,Z1192⟩,⟨Z2239,Z6510,Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z7279,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4396,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1484,Z5560,Z1484,Z1484⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6819 u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u128 Z3246 128),(R Z7459 u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4662,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1831 4),Z5818,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R Z7002 u31 31),Z2675,Z2675⟩,⟨Z3548,(R Z7648 u94 94),Z3548,Z3548⟩⟩,⟨⟨Z1023,Z5164,Z1023,Z1023⟩,⟨Z2044,(R (R Z6129 u74 74) u94 94),Z2044,Z2044⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z7135 u74 74) u94 94),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1039 53),Z5169,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2053 u39 39),(R (R Z6160 u47 47) u74 74),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2786 117),(R (R Z7160 u47 47) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4178,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1205,(R (R Z5419 u91 91) u102 102),Z1205,Z1205⟩,⟨Z2249,(R (R Z6534 u31 31) u94 94),Z2249,Z2249⟩,⟨(R u57 Z3000 57),Z7295,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4412,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1497 u94 94),Z5566,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u128 Z2483 128),(R (R Z6839 u31 31) u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7468,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4671,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z5825,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,(R Z7007 u31 31),Z2681,Z2681⟩,⟨Z3574,(R (R Z7657 u31 31) u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R Z5208 u91 91),Z1098,Z1098⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6274,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2847 117),(R Z7192 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4234,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5473 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u106 Z2280 106),(R (R Z6592 u31 31) u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3050 u91 91),(R Z7364 u31 31),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4499 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1649 96),(R Z5674 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6906,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7512 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z913,Z4720,Z913,Z913⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5851,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2707,(R (R Z7044 u31 31) u74 74),Z2707,Z2707⟩,⟨Z3635,Z7723,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,Z5234,Z1129,Z1129⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6350,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u128 Z2900 128),Z7220,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4338 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1302 26),(R Z5491 u91 91),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2342,Z6719,Z2342,Z2342⟩,⟨Z3092,(R Z7414 u31 31),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z632 78),Z4609,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1736 u42 42),(R Z5694 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2605,Z6934,Z2605,Z2605⟩,⟨Z3420,Z7567,Z3420,Z3420⟩⟩,⟨⟨(R Z964 u91 91),(R Z5095 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1949,(R Z5989 u94 94),Z1949,Z1949⟩,⟨(R u53 Z2731 53),(R Z7083 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3722,(R Z7759 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4134,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z5289,Z1172,Z1172⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R u121 Z2933 121),(R Z7253 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,(R Z4374 u102 102),Z384,Z384⟩,⟨(R u26 Z1410 26),(R Z5527 u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u103 Z2435 103),Z6781,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z7442,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R u15 Z707 15),Z4634,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1796 103),Z5797,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2660,Z6976,Z2660,Z2660⟩,⟨Z3498,Z7619,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z999 68),(R Z5131 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2022 103),Z6074,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2750 117),(R (R Z7119 u31 31) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3762,Z7806,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),Z5175,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2062 103),Z6190,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2808 53),(R (R Z7170 u47 47) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4188,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),(R Z5426 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2261,(R Z6545 u94 94),Z2261,Z2261⟩,⟨(R u57 Z3010 57),Z7300,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4478 u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z5571,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨(R u128 Z2488 128),(R (R Z6853 u31 31) u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7477,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4679,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z5831,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z7023,Z2690,Z2690⟩,⟨Z3585,(R (R Z7688 u31 31) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z5215 u91 91),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z7196,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,Z4242,Z281,Z281⟩,⟨(R u57 Z1248 57),(R Z5477 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2293,Z6622,Z2293,Z2293⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7368 u31 31),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4503 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5679 u102 102),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6911,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R Z7519 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z917,(R Z5058 u91 91),Z917,Z917⟩,⟨(R u117 Z1917 117),Z5863,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2714,(R (R Z7065 u47 47) u74 74),Z2714,Z2714⟩,⟨Z3642,(R (R Z7733 u31 31) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,(R Z5254 u102 102),Z1141,Z1141⟩,⟨Z2189,(R Z6362 u94 94),Z2189,Z2189⟩,⟨Z2904,(R Z7235 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z352 4),(R Z4344 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z5496 u91 91),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2347,Z6729,Z2347,Z2347⟩,⟨(R u128 Z3096 128),(R Z7424 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4617,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u106 Z1746 106),(R Z5699 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2610,Z6939,Z2610,Z2610⟩,⟨Z3462,(R Z7579 u31 31),Z3462,Z3462⟩⟩,⟨⟨(R Z969 u91 91),(R Z5099 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2007 103),Z6006,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2737 117),(R Z7091 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R (R Z7766 u47 47) u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4144 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,Z5295,Z1179,Z1179⟩,⟨Z2228,Z6470,Z2228,Z2228⟩,⟨(R u121 Z2937 121),(R Z7259 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4386,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5551,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u103 Z2444 103),(R Z6790 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z7449 u94 94),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4646,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u103 Z1808 103),Z5803,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2665,Z6988,Z2665,Z2665⟩,⟨Z3531,(R Z7640 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5135 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2026 103),(R Z6092 u47 47),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2754 53),(R (R Z7125 u47 47) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,(R Z7834 u47 47),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z5180,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2082 u102 102),Z6214,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2821 53),(R Z7178 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4208 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),(R (R Z5445 u91 91) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2268 u42 42),(R (R Z6557 u47 47) u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3014 57),(R Z7310 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R Z4486 u102 102),Z546,Z546⟩,⟨(R u96 Z1583 96),Z5577,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2496 128),(R (R Z6891 u74 74) u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3319,(R Z7491 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z879 26),Z4694,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1862 68),Z5838,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,(R Z7031 u47 47),Z2697,Z2697⟩,⟨Z3594,(R Z7695 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1118,(R Z5223 u102 102),Z1118,Z1118⟩,⟨(R u106 Z2164 106),(R Z6310 u94 94),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2890 128),Z7200,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u103 Z317 103),Z4252,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5482 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6654,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u128 Z3084 128),(R Z7401 u94 94),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4590,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5684 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u58 58),Z6920,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3380,(R Z7527 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z935,Z5066,Z935,Z935⟩,⟨Z1933,(R Z5914 u94 94),Z1933,Z1933⟩,⟨Z2718,(R (R Z7072 u74 74) u94 94),Z2718,Z2718⟩,⟨Z3649,(R (R Z7737 u31 31) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3907,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1155 u31 31),Z5278,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2210 u47 47),Z6382,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2921 57),Z7244,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4353 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1363 u31 31),(R Z5502 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u62 Z2356 62),(R (R Z6745 u47 47) u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7431 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4622,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1773,(R Z5706 u102 102),Z1773,Z1773⟩,⟨Z2634,Z6944,Z2634,Z2634⟩,⟨Z3469,(R Z7593 u94 94),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z978 4),Z5107,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2011 103),Z6034,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2741 117),(R (R Z7098 u31 31) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R (R Z7784 u31 31) u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4159,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1183,Z5300,Z1183,Z1183⟩,⟨Z2236,(R Z6494 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2942 121),(R Z7263 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5556,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2467,Z6800,Z2467,Z2467⟩,⟨(R u128 Z3243 128),(R Z7456 u31 31),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4658,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),Z5813,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R Z6997 u94 94),Z2671,Z2671⟩,⟨Z3540,(R Z7645 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1015 68),Z5160,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,(R Z6114 u74 74),Z2030,Z2030⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7132 u74 74) u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3786,(R Z7846 u47 47),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5186,Z1088,Z1088⟩,⟨(R u57 Z2100 57),Z6234,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2843 117),Z7182,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z244,Z4224,Z244,Z244⟩,⟨(R u96 Z1226 96),(R (R Z5449 u91 91) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2272 106),(R Z6562 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3028 121),(R Z7344 u31 31),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4491 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1638 96),Z5583,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2500 128),(R Z6899 u74 74),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3331,(R Z7502 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z894,Z4708,Z894,Z894⟩,⟨(R u53 Z1877 53),Z5844,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2703,(R Z7038 u74 74),Z2703,Z2703⟩,⟨Z3620,(R Z7709 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,Z5229,Z1125,Z1125⟩,⟨(R u106 Z2176 106),Z6326,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2896 128),(R Z7212 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4323 u91 91) u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1294 26),(R Z5487 u91 91),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,⟨Z3088,Z7409,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z614 15),Z4598,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1706,(R Z5689 u102 102),Z1706,Z1706⟩,⟨Z2599,Z6924,Z2599,Z2599⟩,⟨Z3413,(R (R Z7536 u31 31) u47 47),Z3413,Z3413⟩⟩,⟨⟨Z944,(R Z5088 u91 91),Z944,Z944⟩,⟨Z1942,Z5970,Z1942,Z1942⟩,⟨(R u53 Z2725 53),(R Z7077 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R Z7754 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3970,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1163,Z5284,Z1163,Z1163⟩,⟨Z2216,(R Z6409 u94 94),Z2216,Z2216⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7249 u94 94),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4359 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u26 Z1396 26),(R Z5523 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6755 u31 31),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7438,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4627,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1789,Z5792,Z1789,Z1789⟩,⟨Z2647,(R Z6961 u94 94),Z2647,Z2647⟩,⟨Z3491,(R Z7601 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z986 4),Z5112,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2016 103),Z6050,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2745 117),(R (R Z7108 u74 74) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3741,(R Z7789 u31 31),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4168,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1195,Z5306,Z1195,Z1195⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨(R u121 Z2974 121),(R Z7280 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4398,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6820 u31 31),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 Z3247 128),Z7461,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4663,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1833 4),Z5819,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z7003 u31 31),Z2677,Z2677⟩,⟨Z3550,(R (R Z7649 u47 47) u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u53 Z1027 53),Z5165,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2045,(R (R Z6130 u74 74) u94 94),Z2045,Z2045⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7139 u31 31) u74 74),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z5171,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2054 u39 39),(R Z6162 u74 74),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z7161 u74 74),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z202 65),Z4185,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1206 u32 32),(R Z5422 u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2250,(R Z6537 u94 94),Z2250,Z2250⟩,⟨(R u57 Z3001 57),Z7296,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4418,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1498 u94 94),Z5567,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,(R Z6842 u94 94),Z2485,Z2485⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7471 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4672,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5827,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,Z7014,Z2683,Z2683⟩,⟨Z3575,(R Z7675 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5210 u91 91) u102 102),Z1100,Z1100⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6284 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7193 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4236,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5474 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u106 Z2281 106),(R Z6594 u31 31),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3052,(R Z7365 u31 31),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),(R Z4500 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5675 u102 102),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R Z7513 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R Z914 u90 90),Z4726,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5854,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2709,(R Z7048 u74 74),Z2709,Z2709⟩,⟨Z3637,(R Z7724 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,(R Z5249 u102 102),Z1130,Z1130⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6354,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2901,(R Z7224 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z346 4),(R Z4339 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1305 26),(R Z5493 u91 91),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2344,(R Z6721 u94 94),Z2344,Z2344⟩,⟨Z3093,(R Z7420 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z633 78),Z4610,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1738 u42 42),(R Z5695 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2607,Z6935,Z2607,Z2607⟩,⟨Z3422,(R Z7568 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z966,(R Z5096 u91 91),Z966,Z966⟩,⟨Z1950,(R Z5990 u94 94),Z1950,Z1950⟩,⟨(R u53 Z2732 53),(R Z7084 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3725,(R (R Z7760 u47 47) u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4135,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z5291,Z1176,Z1176⟩,⟨Z2224,(R Z6453 u94 94),Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R (R Z7254 u47 47) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R Z4375 u102 102),Z387,Z387⟩,⟨(R Z1419 u32 32),(R Z5528 u102 102),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u103 Z2438 103),(R Z6784 u31 31),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3211,(R (R Z7444 u31 31) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z710 15),Z4636,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1802 103),Z5798,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2661,(R Z6979 u47 47),Z2661,Z2661⟩,⟨Z3503,(R Z7620 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5132 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2023 103),Z6078,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2751 117),(R Z7122 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,Z7810,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),Z5177,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2064 103),(R Z6193 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2810 53),Z7174,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4194 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1212,(R Z5427 u91 91),Z1212,Z1212⟩,⟨(R Z2264 u42 42),(R Z6546 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3011 57),Z7301,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4480 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u62 Z1509 62),Z5573,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u128 Z2490 128),(R Z6884 u74 74),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7480 u47 47),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z864,Z4682,Z864,Z864⟩,⟨(R u68 Z1857 68),Z5832,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,(R Z7024 u47 47),Z2693,Z2693⟩,⟨Z3589,(R Z7691 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5216 u91 91),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6302,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z7197,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4249,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1251 57),(R Z5478 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7385 u47 47),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4504 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1659,(R Z5680 u102 102),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6913,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7520,Z3373,Z3373⟩⟩,⟨⟨Z922,(R Z5061 u102 102),Z922,Z922⟩,⟨Z1928,Z5865,Z1928,Z1928⟩,⟨Z2715,(R Z7068 u74 74),Z2715,Z2715⟩,⟨Z3644,(R (R Z7734 u31 31) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5255 u102 102),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2191,(R Z6366 u31 31),Z2191,Z2191⟩,⟨(R u128 Z2905 128),(R Z7238 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z5498 u91 91),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2348,(R Z6733 u74 74),Z2348,Z2348⟩,⟨(R u128 Z3097 128),(R Z7425 u31 31),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4618,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1752 106),(R Z5701 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2611,Z6940,Z2611,Z2611⟩,⟨Z3463,(R Z7585 u47 47),Z3463,Z3463⟩⟩,⟨⟨Z970,(R Z5101 u91 91),Z970,Z970⟩,⟨(R u103 Z2008 103),Z6010,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2738 117),(R (R Z7092 u47 47) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3730,(R Z7770 u31 31),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4154,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5297,Z1180,Z1180⟩,⟨Z2232,(R Z6482 u47 47),Z2232,Z2232⟩,⟨(R u121 Z2938 121),(R Z7260 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4387,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5552,Z1447,Z1447⟩,⟨(R Z2450 u79 79),Z6791,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z7450 u47 47) u94 94),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨Z1815,Z5807,Z1815,Z1815⟩,⟨Z2666,(R Z6989 u47 47),Z2666,Z2666⟩,⟨Z3534,Z7641,Z3534,Z3534⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5137 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2027 103),Z6094,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7126 u74 74),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3780,Z7835,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5182,Z1076,Z1076⟩,⟨Z2083,(R Z6222 u47 47),Z2083,Z2083⟩,⟨(R u117 Z2833 117),(R Z7179 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4218,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R (R Z5446 u91 91) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2269 106),(R (R Z6558 u47 47) u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3015 57),(R Z7323 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4488 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1588 96),Z5578,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2497 128),(R (R Z6892 u31 31) u74 74),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3321,(R Z7492 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z882 26),Z4696,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1863 68),Z5840,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z7032,Z2698,Z2698⟩,⟨Z3595,(R Z7699 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1121,Z5226,Z1121,Z1121⟩,⟨(R u106 Z2167 106),(R Z6314 u31 31),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2891,Z7204,Z2891,Z2891⟩⟩,⟨⟨(R u103 Z323 103),(R Z4314 u91 91),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u26 Z1289 26),(R Z5483 u91 91),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2320 u61 61),(R Z6662 u47 47),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u128 Z3085 128),(R Z7402 u31 31),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z595 u74 74),Z4592,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u65 Z1692 65),(R Z5686 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u58 58),Z6921,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3382,(R (R Z7528 u47 47) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z938,Z5067,Z938,Z938⟩,⟨Z1935,Z5954,Z1935,Z1935⟩,⟨(R u53 Z2721 53),(R (R Z7073 u31 31) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,(R (R (R Z7738 u31 31) u47 47) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3926 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨(R Z2212 u47 47),(R Z6390 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2922 57),(R Z7245 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4354 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1364 u31 31),(R Z5503 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u62 Z2362 62),Z6749,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7432,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4624,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z1779,Z5789,Z1779,Z1779⟩,⟨Z2635,(R Z6949 u94 94),Z2635,Z2635⟩,⟨Z3470,(R (R Z7594 u47 47) u94 94),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z980 4),Z5108,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2012 103),Z6038,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2742 117),(R Z7103 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R Z7785 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4162,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1186,Z5302,Z1186,Z1186⟩,⟨Z2237,Z6502,Z2237,Z2237⟩,⟨(R u121 Z2943 121),(R Z7269 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4393,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),Z5558,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2469,(R Z6803 u47 47),Z2469,Z2469⟩,⟨(R u128 Z3244 128),(R Z7457 u31 31),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4660,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1827 4),Z5815,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2672,(R (R Z6998 u47 47) u94 94),Z2672,Z2672⟩,⟨Z3546,(R Z7646 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z1016 68),Z5161,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2041,(R Z6122 u74 74),Z2041,Z2041⟩,⟨(R u53 Z2759 53),(R (R Z7133 u74 74) u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,Z5187,Z1090,Z1090⟩,⟨(R u57 Z2102 57),Z6250,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7185 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4226,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z5450 u91 91) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2276,(R Z6570 u31 31),Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R Z7350 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4494 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5585,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2502,Z6903,Z2502,Z2502⟩,⟨Z3337,(R Z7503 u31 31),Z3337,Z3337⟩⟩,⟨⟨Z897,Z4710,Z897,Z897⟩,⟨(R u53 Z1879 53),Z5846,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2704,(R Z7039 u74 74),Z2704,Z2704⟩,⟨Z3625,(R Z7715 u47 47),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1126 u94 94),Z5230,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2179 106),Z6330,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2897,Z7213,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4324 u91 91) u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1296 26),(R Z5488 u91 91),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2325,(R Z6702 u47 47),Z2325,Z2325⟩,⟨(R u128 Z3089 128),Z7411,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4604,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1712,(R Z5690 u102 102),Z1712,Z1712⟩,⟨Z2600,Z6925,Z2600,Z2600⟩,⟨Z3415,(R Z7537 u31 31),Z3415,Z3415⟩⟩,⟨⟨Z947,(R (R Z5090 u91 91) u102 102),Z947,Z947⟩,⟨Z1945,Z5974,Z1945,Z1945⟩,⟨(R u53 Z2726 53),(R Z7078 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,(R Z7755 u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4122,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,Z5285,Z1165,Z1165⟩,⟨Z2220,Z6422,Z2220,Z2220⟩,⟨(R u121 Z2930 121),(R Z7250 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4366 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1398 26),(R Z5524 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6761 u47 47),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7439,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4628,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R Z1790 u39 39),Z5793,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2648,(R Z6962 u31 31),Z2648,Z2648⟩,⟨Z3493,(R (R Z7602 u31 31) u47 47),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z987 4),Z5114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2018 103),Z6054,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2747 117),(R Z7114 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R (R Z7791 u31 31) u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4170,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1198,Z5307,Z1198,Z1198⟩,⟨Z2241,(R Z6524 u47 47),Z2241,Z2241⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7284 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,Z4406,Z493,Z493⟩,⟨Z1490,Z5562,Z1490,Z1490⟩,⟨(R (R Z2478 u47 47) u64 64),Z6823,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3256,Z7462,Z3256,Z3256⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4664,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1834 4),Z5820,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,(R Z7004 u31 31),Z2678,Z2678⟩,⟨Z3566,(R Z7650 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u53 Z1032 53),Z5166,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2046,(R Z6138 u74 74),Z2046,Z2046⟩,⟨(R u53 Z2763 53),(R (R Z7141 u31 31) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31474 ok31474)
