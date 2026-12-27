import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s12070 : Store4 := (node (node (node (node (node (lf 548869) (lf 6778626117) (lf 3457381) (lf 1080977167783411764)) (node (lf 5436219409) (lf 1761367) (lf 102263507681338) (lf 9371981919621785370682)) (node (lf 10625756950164750401552) (lf 7584194637) (lf 8053686300) (lf 7010591491709087449108)) (node (lf 8781505959783715651726) (lf 3514795) (lf 1080977170870698062) (lf 114362497499206))) (node (node (lf 188423) (lf 7047159881) (lf 3359091) (lf 139646433263668)) (node (lf 3557007381) (lf 6510288921) (lf 10603642908) (lf 131949449314380)) (node (lf 127005338427555) (lf 16040911055) (lf 139646433230876) (lf 855766396733718550)) (node (lf 33538930286613) (lf 3277089) (lf 1144046257351671920) (lf 33538930286613))) (node (node (lf 1253521) (lf 1695823) (lf 3383707) (lf 1080990361923141686)) (node (lf 5972893719) (lf 1585320401457250336) (lf 1080959575597105180) (lf 131948912345184)) (node (lf 15637749925) (lf 811059) (lf 95668115603502) (lf 101166210285606)) (node (lf 12416516248) (lf 3473723) (lf 927837188803641390) (lf 12416516248))) (node (node (lf 79174300680324) (lf 132505178595473) (lf 113260301967438) (lf 963872581281824826)) (node (lf 1302675) (lf 66528037642343) (lf 139646432886812) (lf 14496325720)) (node (lf 11409850508) (lf 13872496543862660726840) (lf 131951999451190) (lf 104465953177656)) (node (lf 17114325167) (lf 3490133) (lf 131948911968308) (lf 17114325167)))) (node (node (node (lf 1138823) (lf 98530627489893313900199942) (lf 3408231) (lf 117654455762996)) (node (lf 14026940559) (lf 103367511432038939215151126) (lf 102263507845178) (lf 963883575726948428)) (node (lf 2885984291) (lf 8523751535) (lf 1080977167783411740) (lf 1044916484390223892)) (node (lf 1450159) (lf 3162383) (lf 1080981568917209174) (lf 14496284760))) (node (node (lf 1237127) (lf 14027399365) (lf 3539315) (lf 139646433427508)) (node (lf 10000416900) (lf 14564376728) (lf 117658348077084) (lf 963883578008715342)) (node (lf 1035923583082487942) (lf 16040714415) (lf 139646433263644) (lf 10737909792)) (node (lf 11363446580124630417428) (lf 3260721) (lf 95664222928942) (lf 11363446580124630417428))) (node (node (lf 1646745) (lf 52232104501263) (lf 3506559) (lf 927843783054819386)) (node (lf 3825475609) (lf 13134568226422340206660) (lf 5100699676) (lf 1144040757645852768)) (node (lf 3959808043) (lf 8121147479) (lf 10603823156) (lf 101166881374256)) (node (lf 12819325099) (lf 3162439) (lf 963865985822670894) (lf 12819325099))) (node (node (lf 96217938927759) (lf 131955422724240) (lf 963865986829303854) (lf 963872582892437562)) (node (lf 18143888187405) (lf 132506789404873) (lf 102261024309276) (lf 9395732492)) (node (lf 34637770711055) (lf 14093884496544902529118) (lf 927843788423544890) (lf 972891874627551292)) (node (lf 12819308705) (lf 3424599) (lf 102261024309300) (lf 12819308705)))) (node (node (node (lf 7158066364012550996100) (lf 127007486173379) (lf 3506539) (lf 6711672884)) (node (lf 11879587985) (lf 118761685827734) (lf 139646903238752) (lf 1144031961552699468)) (node (lf 1351717) (lf 7449927727) (lf 117654455762972) (lf 114359142055956)) (node (lf 16174686377) (lf 3162391) (lf 139648580960352) (lf 16174686377))) (node (node (lf 598057) (lf 15638077641) (lf 3424633) (lf 8053686326)) (node (lf 10256777027746147745798) (lf 69825498701903) (lf 131951999451164) (lf 8855473096552094679118)) (node (lf 3825541157) (lf 13577312605488510795824) (lf 131949449314332) (lf 96768029491236)) (node (lf 31339772698647) (lf 3522869) (lf 7600896323561772761134) (lf 31339772698647))) (node (node (lf 2885804043) (lf 130855844044942) (lf 9060139036) (lf 1080966172667117626)) (node (lf 10805780631) (lf 131407277777063) (lf 102258474139676) (lf 1080990362460094566)) (node (lf 1532075) (lf 8523800631) (lf 10604183604) (lf 108863462883376)) (node (lf 34638576148527) (lf 3490125) (lf 1144009971320225838) (lf 34638576148527))) (node (node (lf 1187857) (lf 5973368901) (lf 8926298164) (lf 1080966172667281466)) (node (lf 10805829783) (lf 893003) (lf 102262634922012) (lf 108861181181966)) (node (lf 97318524510351) (lf 115457101795695841518534718) (lf 1035930179480633402) (lf 770108)) (node (lf 12752191648) (lf 3375457) (lf 117653516156980) (lf 12752191648)))) (node (node (node (lf 1220741) (lf 5436416071) (lf 3441009) (lf 139646433230900)) (node (lf 10134659219) (lf 8120901719) (lf 126452763656294) (lf 139646433230924)) (node (lf 1368103) (lf 17114734831) (lf 6711672860) (lf 91269531746326)) (node (lf 3959873587) (lf 3293463) (lf 139648580960356) (lf 3959873587))) (node (node (lf 1646727) (lf 12249124497688531386436) (lf 3187075) (lf 6711672886)) (node (lf 7895918115861830975622) (lf 53332689952801) (lf 837765192095219740) (lf 8855473100950141190230)) (node (lf 11879653543) (lf 132507124760752) (lf 95668115259438) (lf 11006345252)) (node (lf 1515577) (lf 3309881) (lf 927837185985052718) (lf 1515577))) (node (node (lf 1171595) (lf 62127843434573) (lf 8926461980) (lf 8486430117691059191866)) (node (lf 14563877013) (lf 130857387475110) (lf 6711328796) (lf 972858890016981012)) (node (lf 11879669925) (lf 66527500640313) (lf 113260301500470) (lf 127555160834096)) (node (lf 12819325103) (lf 3375445) (lf 1144009971320422446) (lf 12819325103))) (node (node (lf 3288473613) (lf 186922882973764) (lf 8926462004) (lf 1080966172667314234)) (node (lf 12819095703) (lf 109412288176133264657432618) (lf 6443073564) (lf 87970862596116)) (node (lf 131403519221903) (lf 17114710206) (lf 10604019788) (lf 12751454270)) (node (lf 1597507) (lf 3514795) (lf 8053686324) (lf 1597507))))) (node (node (node (node (lf 548875) (lf 109964384813188) (lf 3506533) (lf 113257751363636)) (node (lf 9731956877) (lf 52232775720983) (lf 1035930177802911802) (lf 1080966173204283450)) (node (lf 10805829785) (lf 7315693645) (lf 139646433067036) (lf 101165002326036)) (node (lf 8781505959783715618958) (lf 3383707) (lf 113260301844558) (lf 13288325190))) (node (node (lf 319495) (lf 13490512069) (lf 3391859) (lf 1080990361923141684)) (node (lf 83417800140907063963435012) (lf 103972048137830297584074776) (lf 102265185058844) (lf 1144046255204073548)) (node (lf 783718705347707014) (lf 16040911023) (lf 126450683117596) (lf 10066821142)) (node (lf 31339638464533) (lf 3309861) (lf 139648580960376) (lf 31339638464533))) (node (node (lf 1384593) (lf 52232238784583) (lf 3408255) (lf 126451891093558)) (node (lf 2214797333) (lf 827491) (lf 95665565057052) (lf 8053882976)) (node (lf 12416589993) (lf 13651140118577370775602) (lf 95668115800110) (lf 855775192826740774)) (node (lf 1531963) (lf 3506491) (lf 963865984212058158) (lf 1531963))) (node (node (lf 1171471) (lf 131955422773448) (lf 95666437521454) (lf 963872581550260282)) (node (lf 1302667) (lf 62129454243881) (lf 102259682131996) (lf 81373255860236)) (node (lf 11812503692) (lf 1040507) (lf 10604183606) (lf 12751192124)) (node (lf 17114325151) (lf 3539285) (lf 139646432886836) (lf 17114325151)))) (node (node (node (lf 1335431) (lf 98531217821735768226848774) (lf 3424615) (lf 1080981565829988404)) (node (lf 10805715085) (lf 119311441649815) (lf 1144031962157006934) (lf 113257751363660)) (node (lf 11208532131) (lf 7584211023) (lf 113257751363612) (lf 9932603412)) (node (lf 16174686383) (lf 3244303) (lf 10604019808) (lf 127557845188696))) (node (node (lf 1368199) (lf 14564270277) (lf 3252619) (lf 102261024309302)) (node (lf 10201768068) (lf 14564262040) (lf 10603986972) (lf 9371909873022863589454)) (node (lf 1384489) (lf 1974385) (lf 1080990361923141660) (lf 114359947362336)) (node (lf 11363464594523139899412) (lf 3375413) (lf 1080959575597154350) (lf 11363464594523139899412))) (node (node (lf 1646761) (lf 100949364644900102929465358) (lf 3539327) (lf 963872580610654266)) (node (lf 5972959257) (lf 13134568226422340206628) (lf 6442876956) (lf 131949449314400)) (node (lf 3959775243) (lf 8121147447) (lf 10603986996) (lf 11811651632)) (node (lf 12752216234) (lf 3260743) (lf 95664223289390) (lf 12752216234))) (node (node (lf 113811198828687) (lf 712787) (lf 8925921332) (lf 9371909862027747311674)) (node (lf 33537319477269) (lf 132506789404841) (lf 102261292744732) (lf 104463000387596)) (node (lf 91277957943850287122169894) (lf 14093884496544902529086) (lf 963872585442574394) (lf 13959299132)) (node (lf 12819243169) (lf 3178841) (lf 1035930175722176564) (lf 12819243169)))) (node (node (node (lf 172037) (lf 127008023109831) (lf 3285391) (lf 126450683084852)) (node (lf 14027071633) (lf 14430027926) (lf 8926462052) (lf 126450683084876)) (node (lf 55528894275619) (lf 8523735119) (lf 1080981565829988380) (lf 118757188632596)) (node (lf 1974449) (lf 3211543) (lf 126454441230436) (lf 1974449))) (node (node (lf 79791760605869320014184452) (lf 15638143177) (lf 3449251) (lf 139646433067062)) (node (lf 10256777044238889312262) (lf 69825364418639) (lf 10604183580) (lf 1080977168320561230)) (node (lf 3825606697) (lf 132507191877809) (lf 1144046255204073500) (lf 7010591500505180471332)) (node (lf 34638307581975) (lf 3408183) (lf 837765194645454894) (lf 34638307581975))) (node (node (lf 9597722763) (lf 130855776862350) (lf 102263641554972) (lf 1144016568389828666)) (node (lf 14563877015) (lf 128108608413863) (lf 5100716060) (lf 9372026979807314968678)) (node (lf 11745452195) (lf 7986798679) (lf 139648580960308) (lf 114361021104176)) (node (lf 69823216705591) (lf 3359055) (lf 8855473078959908634670) (lf 69823216705591))) (node (node (lf 2214731791) (lf 5973368853) (lf 131948911951877) (lf 102262635233338)) (node (lf 10805829775) (lf 909411) (lf 1144016568389681180) (lf 114358739402766)) (node (lf 105015240155303) (lf 2089198) (lf 1080966175754420282) (lf 15570108476)) (node (lf 12752126112) (lf 3408225) (lf 6443073588) (lf 12752126112)))) (node (node (node (lf 1351813) (lf 5973286983) (lf 3457393) (lf 126450683117620)) (node (lf 1220755) (lf 66526963769431) (lf 139646903238776) (lf 8053882956)) (node (lf 56628540203047) (lf 16175194319) (lf 126450683084828) (lf 96767089967126)) (node (lf 31339638579237) (lf 3178785) (lf 1080990365010231398) (lf 31339638579237))) (node (node (lf 1253509) (lf 12248998395249496195084) (lf 3219847) (lf 131948912312374)) (node (lf 1677910037) (lf 53332287299617) (lf 95662612267036) (lf 9371981935014948159574)) (node (lf 12416524455) (lf 132506722107568) (lf 837765198806204462) (lf 118758262374436)) (node (lf 66524279136309) (lf 3359035) (lf 963865983540887598) (lf 66524279136309))) (node (node (lf 11476787339) (lf 62128917192783) (lf 9060679708) (lf 8855364999165921312826)) (node (lf 12416458905) (lf 1908841) (lf 126450682740764) (lf 118753900298300)) (node (lf 11879620749) (lf 1693419988264484952) (lf 117658348077110) (lf 855785088431390776)) (node (lf 12819325087) (lf 3391829) (lf 113254932594740) (lf 12819325087))) (node (node (lf 5435957261) (lf 186922882973716) (lf 139646903238708) (lf 1144016568390025274)) (node (lf 12819095695) (lf 1958059) (lf 6711509020) (lf 7010501419716539875348)) (node (lf 7010555477762724118670) (lf 17114710206) (lf 131951999451212) (lf 127556100358206)) (node (lf 4765294659) (lf 3375461) (lf 139646433067060) (lf 4765294659))))) (node (node (node (node (lf 286739) (lf 13423386756) (lf 3539301) (lf 1144027563506122804)) (node (lf 10805715087) (lf 52232641372183) (lf 1035930177937129530) (lf 9372026955618059157562)) (node (lf 10805829777) (lf 1957999) (lf 113256140750876) (lf 855765297222090772)) (node (lf 1450033) (lf 3227913) (lf 1144027565653999694) (lf 118761215164496))) (node (node (lf 581639) (lf 14027399367) (lf 3424627) (lf 1144040757645852724)) (node (lf 83572884127876) (lf 14564376776) (lf 10603823132) (lf 139646433427532)) (node (lf 8486285992611741450374) (lf 17114718415) (lf 131948912345116) (lf 104463671476246)) (node (lf 33538661720085) (lf 3227943) (lf 95662612316206) (lf 33538661720085))) (node (node (lf 1646737) (lf 44535523106831) (lf 3441023) (lf 131949449314358)) (node (lf 3825410069) (lf 843875) (lf 3624304668) (lf 139646433263712)) (node (lf 15637881001) (lf 8523817079) (lf 1144009973467955246) (lf 11140562982)) (node (lf 94905178124558541550665770) (lf 3522875) (lf 8486466139891008454702) (lf 94905178124558541550665770))) (node (node (lf 9961448974183116652550) (lf 114912791167120) (lf 95666571755566) (lf 8486466146488078221370)) (node (lf 1532063) (lf 66528037642341) (lf 927843783054671900) (lf 87970325725196)) (node (lf 1433647) (lf 1007675) (lf 139648580960310) (lf 13153894460)) (node (lf 140200551768223) (lf 3359063) (lf 927843783054671924) (lf 140200551768223)))) (node (node (node (lf 1335435) (lf 127008023060679) (lf 3457383) (lf 117655797940276)) (node (lf 11879456909) (lf 14497276102) (lf 8053850117) (lf 1144027563506122828)) (node (lf 11476967587) (lf 7584210991) (lf 1144027563506122780) (lf 7231979442191768993812)) (node (lf 132503030849705) (lf 3260687) (lf 131951999451232) (lf 132503030849705))) (node (node (lf 1630343) (lf 15638012101) (lf 3375481) (lf 1035930175722176566)) (node (lf 1237015) (lf 53332690001999) (lf 10604019740) (lf 113257751511118)) (node (lf 3288670247) (lf 13577312605488510992464) (lf 126451891093532) (lf 118757993938976)) (node (lf 34638441930791) (lf 3391797) (lf 95663954509870) (lf 34638441930791))) (node (node (lf 7379454317793767374980) (lf 114912858267791) (lf 10604306460) (lf 102261024456762)) (node (lf 5973155865) (lf 13134568224772871192612) (lf 8053489692) (lf 1144046255204073568)) (node (lf 1433771) (lf 8523800679) (lf 126454441230388) (lf 104465416306736)) (node (lf 33539064504349) (lf 3375437) (lf 1035923578652721198) (lf 33539064504349))) (node (node (lf 6420178585566483398790) (lf 680003) (lf 102263507337268) (lf 102261293056058)) (node (lf 33537319477261) (lf 128108541313192) (lf 1035930175722176540) (lf 96766553096206)) (node (lf 91277957943850287122169870) (lf 14093884496544902398014) (lf 102265185370170) (lf 118753564753980)) (node (lf 12416589985) (lf 3277145) (lf 1080966172666970164) (lf 12416589985)))) (node (node (node (lf 303109) (lf 1646665) (lf 3375473) (lf 131948912312372)) (node (lf 14027202705) (lf 1777753) (lf 1080990363332509798) (lf 131948912312396)) (node (lf 10773132748219717271556) (lf 8523735087) (lf 117655797940252) (lf 9932881940)) (node (lf 3691421747) (lf 3227927) (lf 131951999451236) (lf 3691421747))) (node (node (lf 1187975) (lf 5302231115) (lf 3473785) (lf 963883575726948406)) (node (lf 118208171548823) (lf 53332690018385) (lf 139648580960284) (lf 9372026966613175435342)) (node (lf 7046897705) (lf 132507124957392) (lf 139646433427484) (lf 101166076067876)) (node (lf 93696104730989123407855654) (lf 3424567) (lf 8486340039101441851438) (lf 93696104730989123407855654))) (node (node (lf 1155211) (lf 1712209) (lf 8926298140) (lf 7896134307331279798330)) (node (lf 10805780629) (lf 130857454854342) (lf 113254932594716) (lf 1144040757646000230)) (node (lf 12550791339) (lf 7986798647) (lf 102265185058870) (lf 118759067680816)) (node (lf 69823216705583) (lf 3457359) (lf 1035923579860729902) (lf 69823216705583))) (node (node (lf 5435957263) (lf 5570600981) (lf 131950321729588) (lf 1144016568389992506)) (node (lf 12819112095) (lf 909355) (lf 113254932774940) (lf 9530228750)) (node (lf 131403519221927) (lf 17114710206) (lf 102265185566778) (lf 108864402407486)) (node (lf 104465954111648) (lf 3473761) (lf 6711509044) (lf 104465954111648)))) (node (node (node (lf 1613957) (lf 5436416069) (lf 3482023) (lf 131948912345140)) (node (lf 1237139) (lf 6510288969) (lf 95668115193884) (lf 1080990361923141708)) (node (lf 88858040197222780681601030) (lf 16175194287) (lf 131948912312348) (lf 828744798835245078)) (node (lf 31339638579221) (lf 3211553) (lf 126454441377894) (lf 31339638579221))) (node (node (lf 1384581) (lf 12249124496039062568972) (lf 3416479) (lf 8053850166)) (node (lf 2214797335) (lf 1585320401457315920) (lf 95663954444316) (lf 9372026971011221946454)) (node (lf 15637749927) (lf 974947) (lf 95668115439662) (lf 96768163708966)) (node (lf 11511025036863824265240) (lf 3391803) (lf 95663954690094) (lf 11511025036863824265240))) (node (node (lf 1155085) (lf 62128917192781) (lf 139646903238684) (lf 927843785873408058)) (node (lf 14563942553) (lf 62129454243941) (lf 131948911968284) (lf 972881979761164350)) (node (lf 11812552868) (lf 1693419988264484920) (lf 10603986998) (lf 12348522552)) (node (lf 17114325179) (lf 3424597) (lf 117653515976756) (lf 17114325179))) (node (node (lf 3288604689) (lf 186922480205844) (lf 102263507648570) (lf 8855473085556978401338)) (node (lf 1297054836503805968) (lf 1949866) (lf 126450682920988) (lf 90169885884436)) (node (lf 8781505959783715651750) (lf 3162371) (lf 139648580960332) (lf 114362363281476)) (node (lf 13356277955) (lf 3391845) (lf 113256140750900) (lf 13356277955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 56630687948871) (lf 3359079) (lf 117654187327540)) (node (lf 11879456911) (lf 103367511432038939215151174) (lf 1080966174076698682) (lf 1144016568390189114)) (node (lf 88521290481808) (lf 7584211047) (lf 113256409186332) (lf 972858889278554132)) (node (lf 1369121227842846736) (lf 3260681) (lf 117658348191830) (lf 13959413840))) (node (node (lf 1171591) (lf 14564270279) (lf 3506547) (lf 1144046255204073524)) (node (lf 83572884127876) (lf 119311374549144) (lf 113260301500444) (lf 8855401038958056620110)) (node (lf 1035920284480454790) (lf 17114718383) (lf 8053882908) (lf 96767761055776)) (node (lf 11363464596172608782356) (lf 3457327) (lf 95663954493486) (lf 11363464596172608782356))) (node (node (lf 1384601) (lf 52232238784527) (lf 3473791) (lf 139646433427510)) (node (lf 5972893717) (lf 57731139018789) (lf 102258474123292) (lf 1080990361923141728)) (node (lf 1400875) (lf 8121147495) (lf 102265185058868) (lf 104464745218086)) (node (lf 11585104751532957909034) (lf 3547567) (lf 8855401021365870575662) (lf 11585104751532957909034))) (node (node (lf 9961593089371192508422) (lf 131955422773392) (lf 837765197128482862) (lf 8855401027962940342330)) (node (lf 1532043) (lf 66527500738601) (lf 963872580610506780) (lf 96766418878476)) (node (lf 34637904994319) (lf 2089087) (lf 102265185206330) (lf 13288128572)) (node (lf 1144019321196232862) (lf 3408215) (lf 963872580610506804) (lf 1144019321196232862)))) (node (node (node (lf 1335443) (lf 118211393151171) (lf 3457387) (lf 1144031961552699444)) (node (lf 14026940557) (lf 14497276054) (lf 8053850119) (lf 1080981565829988428)) (node (lf 11476983971) (lf 8523735143) (lf 117654187327516) (lf 104463537258516)) (node (lf 16174686383) (lf 3195157) (lf 10604183648) (lf 16174686383))) (node (node (lf 335889) (lf 14564335817) (lf 3408249) (lf 6443073590)) (node (lf 10256632912558071889926) (lf 69825498701911) (lf 126454441230364) (lf 1144027563506303054)) (node (lf 3825541159) (lf 13577312605488510992432) (lf 1144040757645852700) (lf 10738188320)) (node (lf 34638441930775) (lf 3424565) (lf 1144009971319881774) (lf 34638441930775))) (node (node (lf 1006739467) (lf 114363102445710) (lf 95666437472284) (lf 1035930175722324026)) (node (lf 10268893333) (lf 108203214782563847118798886) (lf 139646432870428) (lf 139646433427552)) (node (lf 1400995) (lf 8523800663) (lf 131951999451188) (lf 107763951239216)) (node (lf 1564735) (lf 3457357) (lf 95665565466670) (lf 1564735))) (node (node (lf 7600770206283894702214) (lf 679955) (lf 8926265396) (lf 1035930175722487866)) (node (lf 33537050976269) (lf 131957033337000) (lf 1080966172666970140) (lf 9529950222)) (node (lf 97318524510375) (lf 14093884496544365527102) (lf 102265185402938) (lf 14496235580)) (node (lf 12752191664) (lf 3318163) (lf 1144016568389681204) (lf 12752191664)))) (node (node (node (lf 1155205) (lf 4899528773) (lf 3408241) (lf 8053850164)) (node (lf 1543675923) (lf 6510288983) (lf 1080990363466727526) (lf 8053850188)) (node (lf 92370051022980) (lf 16175194343) (lf 1144031961552699420) (lf 747680005542428694)) (node (lf 3959857203) (lf 3277079) (lf 10604183652) (lf 3959857203))) (node (node (lf 1384583) (lf 5167996939) (lf 3506553) (lf 117655797940278)) (node (lf 711652314142883974) (lf 53332690018337) (lf 95661135872028) (lf 1144027563506466894)) (node (lf 11342766245) (lf 132507124957360) (lf 95668115243054) (lf 855774093315112996)) (node (lf 93696104730989123407855638) (lf 3473719) (lf 8855274920576303972398) (lf 93696104730989123407855638))) (node (node (lf 11476770955) (lf 53331750412365) (lf 131950321729564) (lf 927843784262795322)) (node (lf 12416393365) (lf 130857454854310) (lf 117653515976732) (lf 1144046255204139120)) (node (lf 12550758563) (lf 7986667575) (lf 10603823158) (lf 11811930160)) (node (lf 69823216672815) (lf 3260753) (lf 1080959576134516782) (lf 69823216672815))) (node (node (lf 2214731789) (lf 5973254165) (lf 131948911951879) (lf 1035930175722520634)) (node (lf 10671546511) (lf 811051) (lf 117653516156956) (lf 82473304375316)) (node (lf 105015240155279) (lf 2089150) (lf 1144016570537721914) (lf 118760007204926)) (node (lf 12349472928) (lf 3490145) (lf 131948912148532) (lf 12349472928)))) (node (node (node (lf 122887) (lf 5973352521) (lf 3506545) (lf 8053882932)) (node (lf 1220629) (lf 8120967257) (lf 10603626524) (lf 126451891093580)) (node (lf 96218610196643) (lf 17114718439) (lf 8053850140) (lf 101165136543766)) (node (lf 33538930286629) (lf 3244321) (lf 131951999516784) (lf 33538930286629))) (node (node (lf 1646725) (lf 12249124497688531337228) (lf 3359103) (lf 139646433230902)) (node (lf 3825410071) (lf 1585320401457315872) (lf 95664222879772) (lf 1144031961552978006)) (node (lf 12416524453) (lf 974931) (lf 927837191353778222) (lf 828753594928267302)) (node (lf 11511308765289750265880) (lf 3440955) (lf 95665565302830) (lf 11511308765289750265880))) (node (node (lf 42333143965709) (lf 101553901350691461298454544) (lf 139647037456412) (lf 9371873833230728282170)) (node (lf 14564139161) (lf 66527500755045) (lf 8053506076) (lf 118753900347480)) (node (lf 11812552844) (lf 1693419988264353848) (lf 10604019766) (lf 7231979461982978293816)) (node (lf 12819226783) (lf 3473749) (lf 6442893364) (lf 12819226783))) (node (node (lf 5436088337) (lf 186922882859028) (lf 102263641866298) (lf 1035930176930496570)) (node (lf 10625756950164750401552) (lf 7584194661) (lf 131948912148508) (lf 96766955749396)) (node (lf 8781442908838841073806) (lf 3293443) (lf 113260301680718) (lf 118760409858116)) (node (lf 13289160899) (lf 3424613) (lf 113256409186356) (lf 13289160899))))))
set_option maxRecDepth 524288 in
private def p12070 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x720c8c191028a0cda298c5270a620b74296481b811e09922dcc309068a1e620abc1570395105612e825b0b710afe14f8345082a0afa40cc33305f914fe29f82b10a811ef6072849c85b3084c3f0810105260b643de813d001e048a407c80f0659205e13187868203084c14640338066040240ac2e506b5204e401835a875b0eb421742f58f320bd40e24273875e0ffc21281a704e60d7a408c35d101f0ffc20c480d86320dca405c7ef0f3120261168204900f06541bf480586120c0412e832c87070c241a282e507061e623fec7fd088d105e1fc8416822b0b9408a480387f210ba3f1c3850fc520063c687988fff0b7408a47fd88360cba20ac79706d10e0e20a832c86f30e0c363432784c609a404482528107014c04180608173034c14580b885770aec3c4411d812a09a2002c065000a04720f2c32703ca0de23fdc09d0f791fe63ab82b90ea504de09b81228fd30154030434181461fa4058433d867a0d043fbc7990f2a07123fac0570fe7023c03047f186fe10b23f7c3ff08891fb606c80aa8fd70a5c050827b84d609ea3f4c38f07251f9e18a83708d1f095c34747e586060b32167c345059d1f8e08882ca8fc30c8410982d48fbf0654212437583ba0dd20c0c14d03011f760a682fc859b080416647db87b6110a1f3c3db07cd033e14c8288816f033c05b479d8f3a0c421aac35502360c441dbc3b703690b5e16d82d68fb3012c02382aa8faf010c023810686eb0dd417d81ca8393072417e47d5855210da3e9c04104d11f4606880b68f9f05440e5419d87ba0ffc212827b033a0d7a18fc31f06e519060ec86408f9b0c0c14b826b040209e411c83cf07bd0f961f2842c80db016403647bf84c6095c3c347938302060c0a981268c8305540e5444185be10a61818428887f080414b826b04f110f6193837888730454219c27907c2100a218c3bd07f910ae14f835a8853080408a442785360d6a20ec32506e5104e14c835a80b7009c02d440783a610fa1fec3650f250e0601087be86db074432042c986c60e0208ac2c30591028e00980a28167005408a40b1804202c2057c0210165019601080ae803f007c032411d80460472104c0250411082e012820a859f0d8c1b642c5858a0b3a1edc43d07b50fe621e83fc86ff11041bf43e58882101a1ebc44107c90ea620983a8871b104c1c643cb88260f5a1e3c41307950e9621583a4872b10ac1ca43b1878e0ec21f0c3f907c10f461fc83d085f3107417c441b883a106a1ffc43308610ebe21983ae87bb10cc1ee43ef88660ffa1d1c3ef07450df621c837c868710a41a14421884e0d0a1bfc4210685001e1bf80068f970804181823d00ba058408882cc8f3f0c1c162879e8f4f0d8c3d341c586ca07120e3c365038d0dc61b1837085970b0c16542cd85860b323dec0290f791ece0a687b2824b04e409242d1826e0b421c3c02b070d12560a8815c814b006405241238056048a093c02b024d018600b80608153006405442038032125205cc029017101b6013806c80df009c03740a78032029a05bc029016d02ae00c80aa822f006c08b401d803a080a102c01d04090df61be800680b701b402d82fc852300b41484311858a0c441aa811b059d1f260c981628f8f1ce438581a30eb91e4e0a487928f8b0c5c19b43d5883a0f523e1c193066d1f0618b82d688030c740c78336870b10742004067803e019a019c42b070a00ca3dcc3eb072310e41c84423887a108c1a1443b8f720e521c7c43b071d04061cf81008f7f025c05847bd81a602da1dac43307691096219842506850eb621e83ac8f770e6c1c4c43907111ee6215839e8f6f0f6413d47b5811201323d9c18b063a06023d8c31f06e91ebe1b281d307010fa621983e8878b0f1c1e243b7876e103620e840c87a711041e9417582ea00ca1dcc3ef07711eb61848368881f0c7419c42f9881e0be23d5c06b04a10dbe1b1836e8f53011402481068f4f0c4c1b747a586320de21fbc31b0d610e061a8836c85530e041fb42a5854a0124154436b862a0d8c1a881d706d51e8e18d82fc8f430d8c1a6830f06d51e7e16e82ce8f3b102c22243cf883a0f3a20ac78d08291e6e184879986c60daa205c43308151b4e22283688c8305240cc81c686d30d8c1b443a7883a0e9a1c3c1230646049a168c02b02460c8c320417588260e1a092c02b05a205d409246d1803604dc0858116873b0e3c21d839c8d7301dc07e46b182a20bf206bc02b02760132052c09b01ae029234ec1e903da1d32320c1370056042c0934129805604e409443c988720f222e9c32703c20dd22cdc15102c2057402a808d00c1125604c80a888230f4417c838108210a1e1358297050d0e0e369859b092a0e0a24bc32904a5125632081cf03b6077c33e85d3062a052421f43f181c2038c00843bb88820eea1c1c59b0da6125c24a80e101c6039433e869d07060abc35c83f10ba6075418a81490c8210fe1b1819906a2071c3ca836a87e301ac1948253041e00440a982fc8707039433e869d06c61ac42e9806b06520944320825506a2074c1b6843f07060fc415e829f0da11ac60ea87788d3b1ac4131869d04ae0ac43c342678f2e0af2131c263008a099a160c25705810e2e1ca842b07151e5e3c683f08f2b110c1dec43d07791e4e0cb81c48f23095c15e478f83c60de23c6c441087d) (ReplayFast.packedGroup 6 0x169a012c363069611141ff8025054a02b423f826b05321b843ef40ad8a1e132c0dd8838804b0484179802505b6110c1de8445076a077c0e780ad036a0b441f441b5869604840e785b30bd20b5c0dd81950cde211c0da40ad87fe0ed41a584e9099606640dd835f036e0a54056828e85e70d9c09081e708020b6c1b1834b039e00943cc82f3085a11f423f8413033215b223fc60705a2198223ec85109d110b609081cf06961e6418987a1085a11f433782d10c2511f609081cf06961e64189856d02020b442fe442d8a3604042824025888e11141c283ff004a17cc2148610882f06ec0d3c0a1039a069a1fcc82f07f21102205c5bd0b8609ac0c982c3107a0b321ddc121039e1634138858a822b080408a4343888a1b8421241218f9e048217ac0db020d09ce0eb83428243048413983770c7d048617a812104e60ddc3628699106e0fec169836187760db42e842f584e60a241bb86cc85a307340c1427384e618e413982890c760c24090819b0b7207542d6862f107e0614168419b8336177a139c3610242060c0e681d303320a2416241838376074c0cc834506ca0bd40c1827287d30db42d343618242074c0cc828906450d76360869508821b1a191c61504e21842187c149062a101a169c18905a10b1628e851904e309c42dc4289832607cc0f780db0382064609f83a9032104861bb867505a60484144428d86521f72144c66f061e18ac0eb85b30ada1934119867105c20c041448419065a095412c87ab0cad0a26170834b08160ffc16281ad06b908ce0c7831d066e0ce41d9881304621b72090c62b0cea0b4c0eb85b30ada0d8c23e847f046619841358299051a19c414482b30cae1eac0358497044a084408e817b02420fc2144c26b10a611141f483ff05110a36191834b031e0cdc16d85e90cda06ec161842d06c108ce315867505a6075c2d983230ada08cc05a8657041a19341468671082e19b2169c67505a61c34338423380d608ca386c5b9088e0e1432688370cd90b4e33a82d30cde0b5c2d9818f063a100419c8231102602242b686dd80d609921d9c04300d21e4a16bc62b0bd206540dd834b076e19b2169c62b0bd206540dd836306960c5c16982a50cc209ac14c86dd08460ecc217811905ae0d82169c3170c5617a40dd856d016a193400e866d04021d7c05284e901421c32146c317031e100419c82d30f960992144c34b053220e40d782888467084c24b40b585260a3416a80b50465204e0bd813d0f25045617288130229040610981010ff60a4a08dc11b0589214e1a287ac90a30d94265850f032e104e135841280ab015404541f5837207d217cc23505f10cf630c81970a42073405086990326201c16685d107f610140a483bb076207140d381cf0679103e0c7840e909f02a40fa47b786921eda3fbc1d5062a05243fb47b784d60a641bf87b683370b9417f8345088e1114138838507fe0b2c0cd835c84e30b94161834506c6111c222838507fe09c421242cd86060b34214811105b60ea419b484d85f6057a400c3151001202612a824a8f9701a40bd42f9879e0e14161830305f21f2a102c809040a08a419a47df884a06643ef42f786c60bda1a1c3150f310bd61df82f485ef060c1a18425078a0bd622282f483070bdc0c1484b8ede1d9413b870a900f0c743ee47df8bd21f7c315442d885a0d2c403441386921fc4209484984560812208c411047110ce14f883705ca10cc1c2833f086a0d6a219c201086620da067c26b019d211e08c87c088f7028423d427186b609c408a42738696065413942c5860e0b841a382c4908b096411c427984f210861f0842090870ca417e483784020452209c349082520d6024804705dd105e18582e505fe080412c81150747105c19642d1829a20dc41a82d102b905ae1d3841b02d60cbc08c82d6800f0e8c00342f9828e0be2420c01b002e058a067c349019d20fe100883e8fbf0d2c3ef483f85fe0b9408a8417065d20f61bf83fa907714d428b883986920a641af483782be020c0bd483582be020c0c047ab86521eaa3f1c2e505fe1ff42dc8185088e1f8c0ae483383260ce2418c1990292110c1de81c68ffb0c2417f85b905ca1ff21dbc11b076e20be16f831090570b94012481190220cba413c2ff05ba209c415482d8fde16e2415c2dd06210cf60dc81ee804b06ec1a5835c8003009400040b7808202aa04cc099016d060e179833c8287050c0c147bd8282045a093c13d024d045617f8114870302ec1c0436d86ca0db225cc7bd09710b4608582d0846708cc15543b388460ecc0da482985f6094a3ffc08f0fd10ea617d815c87430ea41d0444b812609a209bc10b026d05c6044826480b705c4043805a847308d411c4183827e058a0bdc18305f605ea1dcc44b06dd0e7617f87fe843b08740fd82431051088e0ba83ed054507f6113804c824f0b4c093408b81160182051c0a3073a03f200ec1fd044600721ccc3b9073120a6142820886f7010402282aa80af015c17e422d845a0072192c169003d01b607d806c82f30c941bd417182e205e417e4001878e05d40008208904f0b2c1fcc3f9081103160d080c50145019605d809700c9058600d801702c1209606c82aa90470e5c058438385fe0e0a054c0d50155026e04d80a890430b841728522903f02f405844398606080421c481d8452)) (q (ReplayFast.packedGroup 6 0x25413241db8642076a133c0e50af909461a2825084c3001c31a4251905a2052119c1d70941089618983150b61083e1a288530fde2052106c29704f508161ed83f2836b080418181b483ff0ea419c41b584ae0b120c6c1d30c7905fe16e859c8147030c051417984ae08d43e6416f90a605b612e8266802300442b8411d8326057a008c66f0022199433f829b023a1a0415782a50f11047608e865902da0c6c3c7416d8c9e19f40088665052e18b433f8357022a19da08ec64f046a095c00886650f9a19da071c2af069e1eb2035c34506d1004633782990d020044158806b0cfe0d141b484490552193c12b80e1853e0af2008c62d0cb2047c340811d0b6a075c337864f01c60384035836b088e0e9c20d801102da19f412e84ed0bd6026c050871082db0c6c128833905fa018c0c2814702d90046276806b0ffe004413085eb0136028438780f502b1004612a864f0906121433e8301066206140af814f05f60044107815383fe08a4193411d8652077c3d582cd0466089408e83b304d1047e0f1817880d701ac33e8309061a1a040f285b480d70c1403585b5062a0dcc340406b860a120c24281e50d020c4c32c806b023e1eac0da81531032077c3c9411f83ca1a041898659090612140c6816f02fe047c0dac06b07e2083c24b416f83ca1a04189865900d6120c24281531052083c1f8410f8272043c0b78122800b0e541d2800483531d5437f82770e9d052e18e814d0316052c0af4121869e06d208dc303040902d60f187a4804b046c40680b5054a009414f8121023609ac10682bf0be206a4305420d853e0a9428984f7035309743c2841d04c5048605a8121004a0a9414f86e08243046c1a5819906ca108c2178025053e0d7c0dd8423085e10ac16d829f063e048418c87c28243048417082df0c39048630d82730c45046e090826b0235048611c80b5041a08e405a8007069606641b2842306fe10bc1d58121035209d211cc29f0159083615286e08237009414f80b5000e145c15f860e816b02d440680b50ba608341a5841d05320c7c012829f057e153c2a6811b0b4a10541808288841b02d440680b50ba60c7c012829f0696083411c825d060204541448522847312ec08d84fc841b130429584ff07f21492102c201047102d61648007004a0a7c15f855305920b04003834b004a0a7c15f85fb053e188410082d10c4a0c5c08080b5040a1814106877f04ae0aac3be804180820992168c2df0882200c21542c9800e0d2c28184cf0376009414f835f086a0e141e7852904020c0c22082390a5e1434080c32102010b0616082c90696001c012829f057e17ec08a8620859b01ac24b42c98582001c012829f057e189a162c235082108e612b82388583001c1a58025053e14cc28181150a510a2618382e105110afe1a581bb03520eb41af42b383c61ec208dc34b05c2046c1f2842a8533078c1bb4289901e10aa13ac621032a17ea139c2c30fe22052138c0970681084e0a481c48203076c08041e784b60cc20eec25d06020cc20c8c2b10581060e1d080fc800f001c0c880ad053e0acc0e9834b0332084c0c181dd0b7209c422283ff06be0d6c0dd82e10c12040430d41dd8a9e073425841838ede21240c14191800e0d9c0e18289100e079a0c1c2f70ede1d943f682750e15001e0c881d303320a640ee8007061216e41388407088a05241d785a9082e12fa003c1d30696001c0c181cd098220c4139400783a60d2c0cc83650b5617dc30e847308ee001c139429983220a62159c0ad053e0d2c0cc836505020abc13582a506861eba14cc0ad0427074c10981d303320a640c181cd0a1209c428342998c0209c42ff4191832203d41444191832607840fb819104f3042408b800d029e01840af4213853e0d2c18982b10f4e1dc415f8789088a11243f683ff05521c541af82bd01d606ec12b84c883c3064c0b183a902ba1fd4419417f865205fa0eec06b03be0624194818083b7084c05a417f80d605fa0e3c2b10f2106de158825b057906d618982b306e106a60cc841682b31c2c37c80ed0fd21b8a0a5c08302fd04260218041038102ce0ac82fc800f0b0c223844508860e1421283bd08521f94137826d038e0b9c08480b30296001a0cdc20d05a90656161820104f1048626781bb107502b60128121032a02b431f4195804a04840e783450c7218bc0ca863b0326201c16685ad10020fea0cac0250242073c0cd85b8815b078c2ae4025804a0d2c09081cf015a07740ec85210922174436286190376065405083b70d9206d43668699106e166c2028111076206a20dac3170d6102b60128121015a078c0ef86750d8a1a641b083fb106e0cf436640ad824202b40f381b50a82162c2b6831f06da0f041c2840d06ba20bc41b8692836b048440681e6815b009409081e10b21009605681b5004a04840ed83ba836b02b40128121039e065430a861102a21f8a056c0250242076c25580ad004a04840ed81d906c60d2c0e781b504e60b243d087990b9614fc2e6830505b2102a0dac025088a0ebc0da81bb014206a40888193092906d6223838508de18442f987e50222166a056c1950a9500960568199004a04840e781b505a20c8a0dac121039e0b12056c121039e009433885b9088a0ffc2f4882b0cd900961a5812105e6077c056802504e502b62d984bd05a2) (ReplayFast.packedGroup 6 0x68e0d18730837b1d2438d86ff037a1d32123c50d0a16139400384d481d303a437f40fd817a03f2058c2c3016105f60e88266827b04f40be41e384fa117a0c5c24703c6062a040c07501021bb2062c0c50e510bde07680eb0dc503a607486e685e712cc250802509450bc60d981b10ec10bbe3928719035a1c7a175c1a10ec10b8606f81c085a30cac17042cb86560b2c168825b09e90b86410853085bf1c743ad81b30e7d0aee16f805c82ff05fc2cb82e10b2505fe172817e85130a2415d402b8056013211fc2670b5d019e0338389047d04b63a0812d0e910ba60d081a50e65007e07e87bb003d048e09c8122837b02ec0d78019073206f2173c55703ae14f216fc15304ba096c34540038492000a10cc2190486000a123c18b048e090c37842dd826204cc39842d9845209a216bc49d03a21282092c79d06d5005e01380168167042c09280b285ab025c40f420d81c61f6c106416d852e038c157816c827b00ac09e804c85770aec3c342d184ba095c28442cb8a3a13e412c8504858f075c25c428985720adc3c2426783a61512126c1d503a21592122c1cd05a908de39b875b03461c120ddc1bb03f9087e07586e484231f5415e416b82d60dd4072859882d705ac1ba80e5096905ae1ba8267042202841ba816b0475085e12283a3073905ae100864102d604443f2840307a20f8408d827f047209ec2ec86470d6e04041fb86d5104e054a108c37501ca154a0f2c0490fa5023e04781e480d70ac403541fb83aa1f9a0e2c105020601320dfc7eb04d6108200bc0170421069e00b81c48337005c1f840d7802e035a0b5c0170b35013600b804c826f04dc3a2401b843e006a037c08900dd058610b81fa82bf0d1c1444155832e069a0a3c3011089000e05d8097050a000c411401b856a006a063c2eb0f89000e1c683c700ce000c104406f849a01ba057c1bf073202ba062c70b01d21ba2060c0eb018900fe06080b0807b05540be403b82c6057c08681168037031c14181770f720e0200cc1af00c9005e00c801708f20dd401f846c803300ec00d803d00320b6439c81a303821d7200cc03b003200f416b870a807f00942354017802e126c248803b003200fc155829f046e1c4a00bc19b08f205840a88489002e073422c4017858e066c0b0815109120754249801702a60bfc17d81471082061423c831505aa0ff41a683c102d612620cdc2d10596066c0c2884085970d1400b82c7090e11d416a81cd08ad066e1a282c70336120423882d5039a11520cdc03d002e00fc1778345058e0c5400c82ff05ca1ff4197881103aa106423683ef03360b2a16cc03b007a0b5e16c81c105ad0b6600c801b033e068437e42d78032006c39a81a50e050b560cb87f6802f005c00d87c8858f0b1c23182d505ae113a16ac2c708c6006416a870a85af0b1c0e6816102a2119a0cdc19f03350b56050844e85a305440b041c786120cba035c1c70f2e01aa166c2b100d50b1e0a68160858b0e1c0c08122858710ec07e419b83461c2204ac095058a13c411c84eb0f160b7c172801109de0c5c3e082d50da2007439d82c70efd025616284f109d613a415282c305be0b9400884ef0fc20c5c0cd8094858b0b6c27884eb015a0b0e13984e28583035408341fb83f60822043c38b00c901b6043806c857f135c00384e68547131400384c684fb114c22d800708a109c605d827084df0374083426d836611920c3c22f104905de11c82a280db05dc0364183819201f40c18186848b0b7c16e8152847f0e6c07e423d8c661a940128652847702b402e4063863a018a11bc47b08b9066e174819a842308bc3da41fd84720d7a0f1c6f304921e020c5c7870f06091437a406b862601aa031c18b0f660ce4031880883b7078c0ed8211046e03940fe4211842208de07285a084470d1c1684211842203942c680e50af6054c080834506f20b442ca421181ca1634158858083fb1624157858c83b7078c3428671055e199c2b982b10cb6076c008834d0ca2054c168867883c70ddc0f183750ae5079602b8060838b00b40fe41ab8ac6075c2a1415382a61a0c072859e831b028438a41538356054c36b805d0562063435941ab80ba1a840d587bf0d6506ae0a986d7031b0a342eb830f0c89054e14c859e82270ac42c1405f8422054a02ec2c30ce6017402f82bf0d9d017e1618673031a017628f82c107c20f441618673091e123434b8617032e073402e81c507820efc1c283af0142069c0d581310d860c0c1008113085209f413f822104d609b413780cd0546088c1f5805f06fa08dc11e405d858619cc0a485cf00ba201c365405d8d2e07943678309058619cc02e84070c7901761618673028e05242e781891086057c356825900b9079611d86cb047e07942e7830d058619cc1b2861707fa1074361869707820be4356423f8a3e0b0c33981cd0c2d08ee05a858e80bb0b041e8805d04760804361423b847e0bc411d42c1859a1b3c1618673031a0b3436782c50d961124160879a859b0a642c741e583ca163a162c2c5029a210c16282c9863a20cc2008231029a063c40d815e858b0b0c33985cf0c7a0f0c1b642c381ca163a160c3510c790afe0e7843d0b9e074431e427b84721b3c14b86be84ef15ac012855a836b0b0c0da42758692109a139c429070a10d414f842b067e10e204ac335066e))) (q (q (ReplayFast.packedGroup 6 0x1bfc00a87d90eaa033407a80f901f61c9c38d87570dda0a0c15b807300360b543a983910ffe0e6c07480fe80470ae43ab4015802a010c3f440158e92029401180150ead008e373872701da1d2a00ac749014a1c9c3738077027e1cc400a80430096011c06b873d004605143ac812b00661f643aa40338196088415b8032814b030c38d813f0e62010c025804701ae1cf434e874b0366003426281a5014a1bfa0b3c22f045206a20a0c1410eb1030e04e80f10fa102f605486fe813302f4061871b01321bfa00fc167003d021e0d98087064900a60148290816b02d4159837505e502d605a818d031d02d605a8299094102d605a85d302f102d60c78199016a07440128153099a0b44293831106aa209c204819f0861063e1ba8094816b0dd405a82f2831b14b401284da82f305e42614183829e13440ea84b6830308fc1268576800f001c27141798972009425b4155831a153a01ec1d9065200f20a3c235028e09641e683d30495001e26980070a01053e0e982c6803f01cc00f40ab8266060a01cc047015500d601c803504d104f62c1813d0ab1050e17781af01c104f62b480070b0904b6186812c82771d1c178872482430ce419d831705d904162b380070aad01a609e830503ae07542aa405782a615842d080070ae50036006806901b607040a18069001a07b406d81c1027e015c04540c5868a202c1af40578752015a034c0c500d20032062c00d014a031411d87ff051103860d98740811b1ffc062405f81c20b7c39081b10e850036046810502060034078828f00be0a4a046c09b011a031606282f70dca03bc37c408d824202343f4412183de03d40fb411f86f60a22071c1bd03461bfa070c2df035e06b438b408f86b2023a063c13b058902be1a28351015d02fe05f808e815f0d34321408f835e02ba034c7d905c1018e17486fb033e1c0202fc7d9034d01260a8884d05f9003611d8063016a0124006805f01ca19a202fc049001a017c35f86a9056201243068197039a017c3548313029e1724031840f080208c402f804100d10036072804900be00340c086aa801b0124152800d0562031a006c04900c60a94047800d04aa0384063c27b018e1dba070c2cd08920aa4070400d83c2064c19d83070f7a050400682ed008a0182063c16b0c1e07343354063853208ec031804900be1aa40a9825b0d7e0ac440b4063854a012402f80630d4e0c3c131878504ba1a22031c04900c6017c1528263053e1e12031c25b0d1d012603180490476038c2fc81790c3d018e11d80e3054a0a6c156878880930a6411d806301c6031c0248152818f08ec152806301c6017c063829b04c61e1412d8256818f08ec071832f0599018e0728063011f0c5c0c98833018e023c01d406384760a9407182ad023e00443f583df07b20f543c681550daa1a7c189834f05f2048411a85d5039e018a0aac297039a0d9436d831c823f08ec07182ad023d038e14c80e500be038c302860306461792071c05f04760a5c15280e30d1a1a2c0ce864881c7017c11d8297054a066c3f583d90f1a05541a4818f06c60abc07186e106d20c74112418f869209ac32f8365032e065435741558fd60f8c1d883d90f1a028435b865d06c60d3c15781fb032e05542e081bf0372077c0c7884f0db1066e152826303361ad414b81530cb606761b1833083370a9412e82970f09047e1a9811e80930ab412d8297009106061308654829f07540c08212823f081c08f404980921faa08fc7eb07ce0a1a02fc11f00bd038e14d8401081e0b6c12a821104e9017e086814f0476039414680e300be18342f380070bb9017e14680e503360d1402f8667048a171a02fc345054a0a340ce81cd048a16ec234820504ba0c043b4815f00be17120cec0e50c9610cc331419b851a039433485c9043e0912071c2a501c60b5c0cd819d064e17b20cec2af041e05bc2fa419b82a605b42fc40e3855e066c14d86df0eda073414d82af069e0d8c07185b704d60c540ce86d281c70a6c1a7836301c61114135819c833708340a9414f81ca08ec152827b0336053c35f848b0d7a1a44335825d060207340af876900be1aea0cdc5ef0c5200942f1414f8666073436d819b029e0d9418e86a483370d9418e8152829f09743b481e501560284383405f86420bf40a7805f03350cce34286530d0e0d2408a867a86631b8418e420d81420832197c32f0889068e0d18748865f0f743f5421f869e087a0acc06102b10c9e00385e08647001c2ed421f868a0d4431b415982b2087c062426184c21aa218ec19706390be60e682f8863b02843db43198ede1c8c1418770821b0c6c3e181e1021a1e8a10fc0ef043d0be60ea82f907f90c3e14f86a8861b04bc099873c821b04343de42d7853e0a5c306413d827a150a144c30d05120b5a186c2890e59016e199805a860f213441942d78e5e0ad4395411d82a2047215ec1a1014508ce16b84b9046612d210bc307042d019e0398066847f08fc29d4205853e0a5c2e4406b853e01aa024c205057901060248040860b168c2bb80250ac90bee17d8534827b14e4012853a80d3064c0ef806903be04f212bc6a304ae1ad217dc4f3004a138209ec14d08020c7409e42538636094a0c0c3c5077101a618e806903010be63ca81fa85870c4c0da427d85fe2042133c1af0e0505f60be81d70a75) (ReplayFast.packedGroup 6 0x7c2002c32b042d000e010800903d61f3c00780910582000c0f5818900d20154002400f801a00260f587cf0012138400781890305003e00484df09b206143fe819309b9002600480d503da07ac10180a7002e003c0094017828604ea004c1ed03d6005c00480c30285002600b800903d6043c00681cb004606240bc814f0031005e00180090206005c04881ed03d61d840d0801d027203c4392877900560034138402b85060a143bb81a70ee9008e0f587b1031204a200ec1ed03d6030c09d40138312048a004c01d002e02440f681eb020e09bc0688193106a004c004801505d6017a010c1eb06ed007606181eb03da00740c4802101c21c7a010c1230252055c3d8817d030100760c48017003a0684000401d835a06bc0f5801d02ae048c0618718803b151c0e88536803307442794017818607ac00b870e80131b4400440178dee07b413340138ec21ddc1ac877a801300540318236800b1bac077870e8003000400180050e51000e00080090dde01d43b58071000600740114009800201c4004805300c1002607980010dd201e43a5807b0ed61ea402d844a8003000c3b7823b000200ac3b54001800208ec001876f003a1dc415b80330e510006001876f04761dc415a876b01120adc394800106321c8c00e870b012e02ec0098021007e0e5c00b8175109608a4004401780060a743b740098256006406d80088007000c0008723003a1c2c00b822b044e1d9c01a8381050a1dc201ac7650ed600043918397078e08743b84017802e000c3b5872904760ae43b84003803a000c04680dd012600340834003845e0aac06e80df0e521ffc37480770eba0004391801d0e16025c05180fd0f8e000c1cd839100ca06c409b401d81520072015c2b50ee10076394877104760ae415b876b030e1dba000c00101861ca43b880350475000601b80010406212a000c001003a1d9a000c0c30e5200dc3b780cb0ee20adc140802b043605dc1f583c902c208243b281f9000220743b54001850200ac01b876f0436030c39480cb0ee20adc0bb83eb0792082c10481f902c21d941f683cb00fe000412f82e3045a1dca01bc0d301861ca43b8823b05721dac11782aa800b01dc00286e8805708ec01580c30e521dc401ac2b9056e1dac3b7822f01a60a9a015c0c30e521dc401a802b0edd00d6120877105161d9c12182490ed61bbc11781708067024c011c84b04520b64132801d04a500663ae813100461ce2002c07301061bba001c09f0eba03243e380a100061d8c00c8391073603f435c807d0dd2056c3a5400382ca03240018745036204bc002839f01fa01f4039874b00da1bba001c16502e602ac00140238eba04bc09981350e8a1d2c0598772803f02d400dc03506160c0401b8535047600cc293811b004608041e683cf07a2051c3c683f5083e01441b781b70322006c150801e806f08ec01a843300d614a201ac50b016a091c05a850d05960394320850704660e0a019c05d0562142a000c07f04860002018c14902f100be05a8517057e1452016c05d005a201434d402d85fe017418480af100a0cb40e386310d3e0aec0c281250f3e16fc08c803c805300a429d402784720312011c3630585002e07280b5096a08ec01184a70562002a011c023016a12d4005c00b02f20c5424f84b3068a0da422283ff03761282011c23b016a12d415784a9020212bc25284b3044612b2005c64105e500260268027005a0024127800b08c20034011400b801600260048034801700b4013818a8013002400580370326045c0ff87f30075008e01180b503c5008e072844c80370c2c0f34015899a00342a84003802a1c9c001801b0dfe02dc160401b802a1c9c00180c30e361d2c00d86e701de058c24f81a10e920bd434e81e900e20214376804f010e1cf408580c68037005402a8726802f03741554015802a1d4c00b80030035005600a87550fda1bfc01186e700ee005c0018099005e1bb402c806f0eae1d44018871b012e0a140584031800600543fd8754805f008c3738017002a1d540018099009e00bc38d809d01721d5c3a8824900cd00be01186e7002a1d543f686ff00ee005c0018099012e00bc14080b0805f013c11782a7008209040334023802e000c3ff87530037008c2554017802a1d543f686ff01d61d2a00ac02b0ead000e017801b0e4e08ec3fc801b0e4e00c438d80030dda005400b80d901be1bfc3a4809700661d3400c8393071e03043a54033800603ec3764031800603dc37640038036000c38d80f903e5000e3ab801b0e4e00bc3f686ff00e6025c01880df0556085411380030ea100c63a5800d00361c9c03982bd0e9100be3ab801b0e4e1d54015c2b70475006e00d8756805300340bc401b817a03cc37680290ea6020400d875501861c6c00a82190ea200b411381c4805303d43a680f30dda006c3aa80dd01861c6c00a8093045e00ac026873d02f605a4136401b81861c6c07986ed005200bc018801b01aa036c37f8749025a000c09a82dd0ea21d6408581268053030c38d828300661d2406d801b815203d43a680f30dda030c38d8283052a005437f801b0ea6024c0b3804d005600a439e817b02d211a2019c0f50e9a030c38d8239017d0056095801503721f643aa80cd007200cc3a6804701861c6c3ab828301c6023c0a04047806607d400a40338072)) (q (ReplayFast.packedGroup 4 0x10dc26e82cf019e06bc0fe401184ba0c040b6843302be1444080852280030044000816b05f50046006816b060a000605a801500220034000823b000a2034219856080230054000816b000a0c7c2e9801900520fe40084019804a001200ac0b5001a05ac0028021004a15ba000c16b0002194c05a800d0acd000600a80b5003207340004019801a152200ac16b047900160028015001a15d400a800d00ba05ac073801f0226009c0c9811d00321fcc08f87e8804f098c15d8786803f19040b58015001a06ac358810d0642054c057879b088e103420d817f005900560158005800a00040e68014800b070c05a85010a6a149c02e83030402007c086815304ba05b4002802f020214b200fc02702a6007c2804027804e00ae00584f0804f140428580b50a6a0c4c1b181e10da2149c0a5803103690086010855e80470abc14d816e8043003426c40138042064c010818500260d140dc823b0046149418481fd086a106c0ee84fa80470d1401383090045009e0008345047207f421a842f070a0f6c27f82010fca069413f402385ca09f2010c021037212540ae8095029a05e418a81d5004d008609f8278803b036c0e0800d0fad006602a8048802f001c2814013802a02d4267800b0545003e022804301260244090400982220782001c1ef0006) (q (ReplayFast.packedGroup 3 0x2e00080050386001c006809b0006002411c857904a2073c16982e68007001c04d800d01ce064c0018109003a0562001c00303ee072400787d70f520c6c1328120801300340ed8154800f001c00080050326004c0fb800b023a039c0454007801213fc003800900020d9c002801709a605440a787e309f5001e00480010c82001a005c001000e0026008810d00220014000800b012a00241648178801308ec1a2831503aa1e64223838500d6141c00487e48023000400280110476005400c4011800a00041b3801b002208ea00cc06b0a1100561a283670a4a088c139837905b61f8428982af087e0f641f0878d07ae) (ReplayFast.packedGroup 2 0x2003400340018012000c0028105000100260028001000602b4035800906ce015c086813c801300140008003015a0d141b3825d060208e4035815f027a04540b6800f04ed000e0028001000e003411d81c30136000c004800b00460c0412e834504720454035815f0b0e15fc007c1010b25)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12070 : (runProg 6 (evenMask 217) (s12070,get4 s12070 0) p12070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h77 h78 h86 h91 h96 h106 h109 h111 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u126 (R u96 (R u86 Z1541 86) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u122 := (R (R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126) u128 128)
  have u105 := (R u110 (R u109 (R u77 Z2328 77) 109) 110)
  have u101 := (R u110 (R u109 (R u77 Z2330 77) 109) 110)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s12070 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u42 Z1729 42),Z3780,(R Z5369 u90 90)⟩,⟨(R u4 Z353 4),Z2189,(R Z4398 u114 114),Z5580⟩,⟨(R Z784 u32 32),(R u53 Z2756 53),(R (R (R Z4846 u78 78) u102 102) u124 124),Z7119⟩,⟨Z1179,Z3337,(R Z5008 u15 15),(R (R Z7822 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u4 Z1838 4),Z3833,(R (R Z5407 u90 90) u114 114)⟩,⟨(R u42 Z459 42),(R u42 Z2255 42),(R (R (R Z4736 u15 15) u78 78) u91 91),(R (R Z5702 u102 102) u124 124)⟩,⟨Z956,(R u117 Z2844 117),(R (R Z4888 u78 78) u112 112),(R Z7248 u94 94)⟩,⟨Z1300,Z3472,(R Z5053 u15 15),Z1300⟩⟩,⟨⟨(R u68 Z168 68),Z1977,Z3881,(R Z5499 u91 91)⟩,⟨(R u4 Z555 4),(R (R Z2478 u46 46) u64 64),(R Z4780 u78 78),(R (R Z5839 u112 112) u114 114)⟩,⟨(R u68 Z1012 68),(R u57 Z2927 57),(R (R Z4930 u15 15) u112 112),(R (R Z7587 u64 64) u128 128)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3594,(R Z5265 u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z2066,(R Z4080 u15 15),(R Z5552 u112 112)⟩,⟨(R u109 (R u77 Z638 77) 109),Z2671,(R (R Z4812 u78 78) u91 91),(R (R Z6685 u64 64) u128 128)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z3076 u58 58),(R (R Z4962 u15 15) u91 91),(R (R Z7704 u64 64) u128 128)⟩,⟨(R u96 Z1588 96),Z3713,(R (R Z5323 u90 90) u91 91),(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1787,Z3786,(R (R Z5384 u90 90) u114 114)⟩,⟨(R u68 Z367 68),Z2212,(R Z4410 u124 124),(R Z5654 u102 102)⟩,⟨(R u1 Z817 1),(R u53 Z2808 53),(R Z4855 u78 78),(R Z7135 u94 94)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z3382,(R Z5025 u15 15),(R (R (R Z7847 u64 64) u111 111) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u68 Z1857 68),Z3841,(R (R Z5416 u90 90) u124 124)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z4742 u15 15) u78 78),(R Z5722 u124 124)⟩,⟨(R Z968 u91 91),(R u117 Z2848 117),(R (R Z4893 u78 78) u114 114),(R (R (R Z7452 u64 64) u94 94) u128 128)⟩,⟨(R Z1312 u58 58),Z3548,(R (R Z5202 u90 90) u114 114),(R Z1312 u58 58)⟩⟩,⟨⟨(R u68 Z172 68),Z1995,Z3885,(R Z5521 u102 102)⟩,⟨(R u4 Z563 4),(R Z2581 u58 58),(R (R (R Z4787 u78 78) u90 90) u102 102),(R Z5846 u112 112)⟩,⟨(R u53 Z1038 53),(R u57 Z3002 57),(R (R (R Z4940 u15 15) u90 90) u102 102),(R (R Z7642 u64 64) u128 128)⟩,⟨(R u77 Z1487 77),Z3642,(R Z5282 u124 124),(R u77 Z1487 77)⟩⟩,⟨⟨Z315,(R (R Z2082 u102 102) u112 112),Z4220,(R Z5556 u124 124)⟩,⟨Z663,Z2698,(R (R Z4819 u78 78) u112 112),(R (R (R Z6847 u64 64) u94 94) u128 128)⟩,⟨Z1146,(R Z3232 u64 64),(R Z4968 u15 15),(R Z7754 u94 94)⟩,⟨(R u96 Z1638 96),Z3719,(R (R Z5333 u90 90) u112 112),(R u96 Z1638 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1803,Z3808,(R (R (R Z5397 u90 90) u112 112) u114 114)⟩,⟨(R u68 Z377 68),(R (R Z2240 u111 111) u123 123),(R Z4670 u112 112),(R Z5679 u102 102)⟩,⟨Z864,(R u53 Z2819 53),(R (R Z4870 u78 78) u114 114),(R (R Z7162 u64 64) u128 128)⟩,⟨(R u86 Z1221 86),Z3422,(R (R Z5041 u15 15) u112 112),(R u86 Z1221 86)⟩⟩,⟨⟨(R u4 Z157 4),(R u68 Z1863 68),Z3860,(R (R (R Z5451 u91 91) u102 102) u124 124)⟩,⟨(R Z515 u15 15),Z2409,(R (R Z4747 u15 15) u78 78),Z5743⟩,⟨(R u4 Z984 4),(R Z2883 u64 64),(R (R Z4898 u78 78) u124 124),(R (R Z7511 u64 64) u128 128)⟩,⟨Z1349,Z3570,Z5224,Z1349⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z2027 u101 101) u111 111),(R (R Z3992 u78 78) u91 91),(R Z5528 u102 102)⟩,⟨(R u68 Z577 68),Z2646,(R (R Z4799 u78 78) u91 91),(R Z5863 u124 124)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u57 Z3012 57),(R (R (R Z4949 u15 15) u90 90) u124 124),(R (R Z7672 u64 64) u128 128)⟩,⟨Z1564,Z3677,(R Z5297 u112 112),Z1564⟩⟩,⟨⟨Z334,(R u42 Z2138 42),(R (R Z4290 u90 90) u114 114),(R Z5568 u112 112)⟩,⟨(R u77 Z732 77),(R u53 Z2724 53),(R (R Z4823 u78 78) u124 124),(R (R Z7021 u64 64) u128 128)⟩,⟨Z1158,Z3237,(R Z4974 u15 15),(R (R (R (R Z7767 u64 64) u94 94) u111 111) u128 128)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z3758,(R (R Z5354 u90 90) u102 102),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u4 Z1825 4),Z3828,(R (R Z5402 u90 90) u112 112)⟩,⟨(R u65 Z415 65),(R u42 Z2245 42),(R Z4698 u124 124),(R (R Z5692 u102 102) u112 112)⟩,⟨Z917,(R u117 Z2834 117),(R (R (R Z4883 u78 78) u112 112) u114 114),(R (R Z7226 u64 64) u128 128)⟩,⟨(R u57 Z1248 57),Z3428,(R (R Z5046 u15 15) u114 114),(R u57 Z1248 57)⟩⟩,⟨⟨(R u68 Z163 68),(R Z1945 u46 46),Z3866,(R (R (R Z5488 u91 91) u112 112) u114 114)⟩,⟨Z541,Z2463,(R Z4770 u78 78),Z5807⟩,⟨(R u68 Z1002 68),(R (R Z2909 u118 118) u128 128),(R (R Z4922 u15 15) u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128)⟩,⟨Z1394,Z3586,(R Z5247 u102 102),Z1394⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z2033,(R (R Z4038 u78 78) u124 124),Z5537⟩,⟨(R u68 Z587 68),(R (R Z2665 u113 113) u123 123),(R (R (R Z4807 u78 78) u91 91) u114 114),Z6149⟩,⟨(R u86 Z1103 86),Z3072,(R (R Z4955 u15 15) u91 91),(R (R Z7687 u64 64) u128 128)⟩,⟨(R u96 Z1581 96),Z3707,(R Z5311 u124 124),(R u96 Z1581 96)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z4302 u90 90) u124 124),(R Z5573 u114 114)⟩,⟨(R u77 Z743 77),(R u53 Z2736 53),(R (R (R Z4842 u78 78) u102 102) u112 112),(R (R Z7081 u64 64) u128 128)⟩,⟨Z1165,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z4996 u15 15) u102 102) u114 114),(R (R (R Z7795 u64 64) u111 111) u128 128)⟩,⟨Z1659,Z3763,(R (R (R Z5360 u90 90) u102 102) u124 124),Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1762 u106 106) u114 114),Z3782,(R (R Z5370 u90 90) u124 124)⟩,⟨(R u68 Z361 68),Z2196,Z4402,(R Z5581 u124 124)⟩,⟨(R u96 Z790 96),(R u53 Z2759 53),(R (R Z4848 u78 78) u102 102),(R (R Z7127 u64 64) u128 128)⟩,⟨Z1180,Z3341,(R (R Z5009 u15 15) u124 124),(R (R (R Z7831 u64 64) u111 111) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u68 Z1848 68),Z3835,(R Z5408 u90 90)⟩,⟨Z461,Z2267,(R (R Z4737 u15 15) u78 78),(R Z5704 u102 102)⟩,⟨(R Z964 u91 91),(R u117 Z2845 117),(R (R Z4889 u78 78) u114 114),(R (R (R Z7256 u64 64) u94 94) u128 128)⟩,⟨Z1302,Z3495,(R (R Z5055 u15 15) u124 124),Z1302⟩⟩,⟨⟨(R u68 Z169 68),Z1982,Z3882,(R (R Z5500 u91 91) u124 124)⟩,⟨(R u4 Z557 4),(R u57 (R u53 Z2512 53) 57),(R (R Z4781 u78 78) u124 124),(R (R (R Z5840 u112 112) u114 114) u124 124)⟩,⟨(R u68 Z1013 68),(R (R u57 Z2929 57) u58 58),(R (R Z4934 u15 15) u124 124),(R Z7588 u94 94)⟩,⟨Z1447,Z3595,(R Z5278 u112 112),Z1447⟩⟩,⟨⟨Z281,(R (R Z2077 u102 102) u112 112),(R Z4190 u90 90),(R Z5553 u114 114)⟩,⟨(R u109 (R u77 Z640 77) 109),Z2673,(R (R Z4814 u78 78) u102 102),(R (R Z6747 u64 64) u128 128)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4963 u15 15) u91 91) u124 124),(R (R (R Z7740 u64 64) u94 94) u128 128)⟩,⟨(R u96 Z1589 96),Z3715,(R (R Z5326 u90 90) u91 91),(R u96 Z1589 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1790,Z3787,(R Z5386 u90 90)⟩,⟨(R u68 Z371 68),Z2224,Z4620,(R (R Z5660 u102 102) u124 124)⟩,⟨(R u65 Z840 65),(R u53 Z2809 53),(R (R Z4856 u78 78) u124 124),(R (R (R Z7136 u64 64) u94 94) u128 128)⟩,⟨(R u86 Z1212 86),Z3385,(R (R (R Z5036 u15 15) u112 112) u114 114),(R (R Z7848 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u68 Z1859 68),Z3854,(R (R Z5424 u91 91) u112 112)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z4744 u15 15) u78 78) u112 112),Z5724⟩,⟨Z970,Z2859,(R Z4894 u78 78),(R (R Z7478 u64 64) u128 128)⟩,⟨(R Z1313 u58 58),Z3563,(R Z5204 u90 90),(R Z1313 u58 58)⟩⟩,⟨⟨(R u68 Z173 68),Z2001,Z3886,(R Z5523 u102 102)⟩,⟨(R u4 Z564 4),(R Z2582 u58 58),(R (R (R Z4792 u78 78) u90 90) u112 112),(R (R Z5847 u112 112) u124 124)⟩,⟨(R u53 Z1043 53),(R u57 Z3003 57),(R (R (R Z4945 u15 15) u90 90) u112 112),(R (R (R Z7651 u64 64) u94 94) u128 128)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3647,(R (R Z5292 u112 112) u114 114),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z327,(R u57 (R u42 Z2086 42) 57),(R (R Z4254 u90 90) u91 91),Z5558⟩,⟨Z664,Z2699,(R (R Z4820 u78 78) u114 114),(R (R Z6855 u64 64) u128 128)⟩,⟨Z1151,(R Z3233 u64 64),(R Z4970 u15 15),(R (R (R Z7758 u64 64) u94 94) u128 128)⟩,⟨(R u96 Z1640 96),Z3725,(R Z5335 u90 90),(R u96 Z1640 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1808,Z3823,(R (R Z5398 u90 90) u112 112)⟩,⟨(R u68 Z378 68),(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R Z4682 u114 114) u124 124),(R (R Z5688 u102 102) u112 112)⟩,⟨Z873,(R u53 Z2820 53),(R Z4872 u78 78),(R (R Z7166 u64 64) u128 128)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z3424,(R (R Z5042 u15 15) u114 114),(R u96 (R u86 Z1223 86) 96)⟩⟩,⟨⟨(R u4 Z158 4),(R u68 Z1864 68),Z3861,(R (R Z5453 u91 91) u102 102)⟩,⟨(R Z518 u15 15),Z2418,(R (R (R Z4748 u15 15) u78 78) u124 124),(R Z5747 u124 124)⟩,⟨(R u4 Z987 4),Z2895,(R Z4900 u78 78),Z7513⟩,⟨Z1358,Z3574,(R Z5228 u112 112),Z1358⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z2029 u101 101) u111 111),(R Z3996 u78 78),(R Z5531 u102 102)⟩,⟨(R u68 Z581 68),Z2649,(R (R (R Z4801 u78 78) u91 91) u102 102),Z5865⟩,⟨(R u117 Z1062 117),(R u57 Z3013 57),(R (R Z4951 u15 15) u90 90),(R (R Z7677 u64 64) u128 128)⟩,⟨Z1566,Z3680,Z5303,Z1566⟩⟩,⟨⟨(R u4 Z339 4),(R u42 Z2140 42),(R Z4297 u90 90),(R (R Z5569 u112 112) u124 124)⟩,⟨(R u77 Z733 77),(R u53 Z2726 53),(R Z4825 u78 78),(R (R Z7026 u64 64) u128 128)⟩,⟨Z1160,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z4975 u15 15),(R (R (R Z7768 u64 64) u94 94) u128 128)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3759,(R (R (R Z5356 u90 90) u102 102) u112 112),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u4 Z1827 4),Z3829,(R (R Z5403 u90 90) u114 114)⟩,⟨(R u77 (R u65 Z418 65) 77),Z2248,(R Z4726 u124 124),(R (R (R Z5695 u102 102) u114 114) u124 124)⟩,⟨Z935,(R u117 Z2835 117),(R (R Z4884 u78 78) u112 112),(R (R Z7237 u64 64) u128 128)⟩,⟨Z1290,Z3469,(R Z5047 u15 15),Z1290⟩⟩,⟨⟨(R u68 Z165 68),(R Z1946 u46 46),Z3868,(R (R Z5490 u91 91) u112 112)⟩,⟨(R u4 Z548 4),Z2472,(R (R Z4772 u78 78) u102 102),Z5810⟩,⟨(R u68 Z1004 68),(R (R Z2911 u118 118) u128 128),(R Z4923 u15 15),(R (R Z7560 u64 64) u128 128)⟩,⟨Z1398,Z3589,(R Z5249 u102 102),Z1398⟩⟩,⟨⟨(R u65 Z213 65),Z2038,(R (R Z4040 u78 78) u124 124),Z5538⟩,⟨(R u68 Z589 68),Z2666,(R (R Z4808 u78 78) u91 91),(R Z6549 u94 94)⟩,⟨(R u86 Z1114 86),(R (R Z3073 u58 58) u64 64),(R (R Z4957 u15 15) u91 91),(R Z7688 u94 94)⟩,⟨(R u96 Z1582 96),Z3708,(R (R Z5316 u90 90) u91 91),(R u96 Z1582 96)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z4310 u90 90),(R Z5576 u114 114)⟩,⟨(R u77 Z745 77),(R u117 Z2745 117),(R (R (R Z4843 u78 78) u102 102) u114 114),Z7086⟩,⟨Z1176,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z4998 u15 15) u102 102),(R (R Z7796 u64 64) u128 128)⟩,⟨(R u1 Z1663 1),Z3775,(R (R Z5362 u90 90) u102 102),(R u1 Z1663 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1764 u102 102) u106 106) u114 114),Z3783,(R Z5372 u90 90)⟩,⟨(R u68 Z365 68),Z2207,Z4404,Z5583⟩,⟨(R u96 Z792 96),Z2806,(R (R Z4852 u78 78) u112 112),(R Z7128 u94 94)⟩,⟨Z1182,Z3353,(R Z5011 u15 15),(R (R Z7836 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u68 Z1851 68),Z3837,(R Z5411 u90 90)⟩,⟨(R (R Z487 u78 78) u90 90),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z4739 u15 15) u78 78) u102 102),(R (R Z5706 u102 102) u124 124)⟩,⟨Z966,(R u117 Z2846 117),(R (R Z4890 u78 78) u114 114),(R (R Z7264 u64 64) u128 128)⟩,⟨Z1305,Z3501,(R (R Z5196 u90 90) u102 102),Z1305⟩⟩,⟨⟨(R u68 Z170 68),Z1984,Z3883,(R (R Z5503 u91 91) u124 124)⟩,⟨(R u4 Z560 4),(R u57 (R u53 Z2518 53) 57),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R Z5842 u112 112) u114 114)⟩,⟨(R u68 Z1016 68),(R u57 Z3000 57),(R Z4936 u15 15),(R (R (R Z7596 u64 64) u94 94) u128 128)⟩,⟨Z1469,Z3596,Z5280,Z1469⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z2078 u102 102) u112 112),(R Z4196 u91 91),Z5554⟩,⟨(R u109 (R u77 Z641 77) 109),Z2677,(R Z4815 u78 78),(R (R Z6792 u64 64) u128 128)⟩,⟨Z1129,(R u57 (R u53 Z3123 53) 57),(R (R Z4965 u15 15) u91 91),(R (R (R Z7747 u64 64) u94 94) u128 128)⟩,⟨Z1599,Z3716,(R Z5329 u90 90),Z1599⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1799,Z3789,(R (R Z5387 u90 90) u124 124)⟩,⟨(R u68 Z372 68),(R (R (R Z2236 u105 105) u111 111) u123 123),(R (R Z4661 u112 112) u124 124),(R Z5662 u102 102)⟩,⟨(R u65 Z843 65),(R u53 Z2810 53),(R Z4858 u78 78),Z7137⟩,⟨Z1215,Z3386,(R (R Z5038 u15 15) u112 112),Z1215⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u68 Z1860 68),Z3858,(R Z5426 u91 91)⟩,⟨Z493,Z2406,(R (R (R Z4745 u15 15) u78 78) u114 114),(R (R Z5735 u112 112) u124 124)⟩,⟨(R u4 Z976 4),(R Z2880 u64 64),(R (R Z4895 u78 78) u124 124),(R (R Z7482 u64 64) u128 128)⟩,⟨Z1346,Z3564,(R (R Z5215 u91 91) u112 112),Z1346⟩⟩,⟨⟨(R u68 Z174 68),Z2010,(R (R Z3976 u15 15) u78 78),(R (R Z5525 u102 102) u112 112)⟩,⟨(R u4 Z566 4),(R Z2585 u58 58),(R (R (R Z4796 u78 78) u90 90) u124 124),(R Z5849 u112 112)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u57 Z3010 57),(R (R Z4947 u15 15) u90 90),(R (R Z7659 u64 64) u128 128)⟩,⟨Z1506,Z3671,(R Z5293 u112 112),Z1506⟩⟩,⟨⟨Z328,(R u57 (R u42 Z2091 42) 57),(R Z4258 u90 90),(R (R Z5566 u112 112) u114 114)⟩,⟨Z666,(R (R Z2716 u114 114) u124 124),(R Z4821 u78 78),(R (R Z6981 u64 64) u128 128)⟩,⟨Z1153,(R Z3234 u64 64),(R (R Z4972 u15 15) u112 112),(R (R Z7760 u94 94) u111 111)⟩,⟨(R u96 Z1649 96),Z3729,(R Z5336 u90 90),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z1818,Z3826,(R (R Z5399 u90 90) u112 112)⟩,⟨(R u68 Z379 68),Z2242,Z4694,(R (R Z5689 u102 102) u112 112)⟩,⟨(R Z885 u22 22),(R u53 Z2821 53),(R (R Z4873 u78 78) u124 124),(R (R (R Z7171 u64 64) u111 111) u128 128)⟩,⟨(R u57 Z1239 57),Z3425,(R (R Z5043 u15 15) u114 114),(R u57 Z1239 57)⟩⟩,⟨⟨(R u68 Z160 68),(R u53 Z1874 53),Z3862,(R Z5455 u91 91)⟩,⟨Z526,Z2459,(R (R Z4750 u15 15) u78 78),Z5749⟩,⟨(R u4 Z990 4),(R (R Z2906 u118 118) u128 128),(R (R Z4902 u78 78) u124 124),(R (R Z7521 u64 64) u128 128)⟩,⟨Z1363,Z3575,Z5230,Z1363⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z2030,(R (R Z4026 u78 78) u114 114),Z5533⟩,⟨(R u68 Z583 68),(R (R Z2660 u113 113) u123 123),(R (R Z4802 u78 78) u91 91),(R Z5867 u124 124)⟩,⟨(R u117 Z1064 117),(R u57 Z3014 57),(R (R Z4952 u15 15) u91 91),(R (R Z7681 u64 64) u128 128)⟩,⟨Z1568,Z3684,(R Z5304 u124 124),Z1568⟩⟩,⟨⟨(R u4 Z341 4),(R u42 Z2145 42),(R Z4298 u90 90),(R Z5571 u112 112)⟩,⟨(R u77 Z734 77),(R u53 Z2729 53),(R (R Z4838 u78 78) u102 102),(R (R (R Z7035 u64 64) u111 111) u128 128)⟩,⟨Z1162,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4976 u15 15) u124 124),(R (R Z7781 u64 64) u128 128)⟩,⟨(R (R u96 Z1657 96) u128 128),Z3761,(R (R (R Z5357 u90 90) u102 102) u114 114),(R (R u96 Z1657 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u4 Z1831 4),Z3830,(R (R Z5404 u90 90) u114 114)⟩,⟨(R u77 (R u65 Z424 65) 77),(R u42 Z2253 42),(R (R Z4734 u15 15) u78 78),(R Z5698 u102 102)⟩,⟨Z938,(R u117 Z2836 117),(R (R Z4885 u78 78) u112 112),(R Z7238 u94 94)⟩,⟨Z1291,Z3470,(R (R Z5048 u15 15) u124 124),Z1291⟩⟩,⟨⟨(R u68 Z166 68),(R Z1949 u46 46),Z3875,(R (R (R Z5491 u91 91) u112 112) u124 124)⟩,⟨(R u4 Z551 4),(R (R Z2475 u46 46) u64 64),(R (R Z4777 u78 78) u112 112),Z5813⟩,⟨(R u68 Z1006 68),(R u57 Z2920 57),(R (R Z4925 u15 15) u102 102),(R (R Z7577 u64 64) u128 128)⟩,⟨(R Z1415 u32 32),Z3591,(R (R Z5251 u102 102) u112 112),(R Z1415 u32 32)⟩⟩,⟨⟨Z228,Z2044,(R Z4046 u78 78),(R Z5539 u124 124)⟩,⟨(R u68 Z590 68),Z2667,(R (R Z4809 u78 78) u91 91),Z6581⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R Z3074 u58 58) u64 64),(R (R (R Z4959 u15 15) u91 91) u112 112),(R (R (R Z7696 u64 64) u94 94) u128 128)⟩,⟨(R u96 Z1583 96),Z3710,(R (R Z5318 u90 90) u91 91),(R u96 Z1583 96)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z4394 u112 112),Z5577⟩,⟨(R (R Z779 u15 15) u32 32),(R (R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118) u125 125),(R (R Z4844 u78 78) u102 102),(R (R Z7094 u64 64) u128 128)⟩,⟨Z1177,Z3317,(R (R Z5001 u15 15) u102 102),(R (R Z7807 u64 64) u128 128)⟩,⟨(R u65 Z1689 65),Z3776,(R (R Z5366 u90 90) u112 112),(R u65 Z1689 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1782,Z3784,(R (R Z5383 u90 90) u112 112)⟩,⟨(R u68 Z366 68),Z2210,Z4406,(R Z5585 u124 124)⟩,⟨(R (R Z806 u78 78) u112 112),(R u53 Z2807 53),(R (R Z4853 u78 78) u114 114),(R Z7132 u94 94)⟩,⟨(R (R Z1203 u22 22) u32 32),Z3355,(R (R Z5023 u15 15) u114 114),(R (R (R Z7841 u64 64) u111 111) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u68 Z1853 68),Z3840,(R Z5414 u90 90)⟩,⟨(R (R Z490 u90 90) u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z4740 u15 15) u78 78),Z5721⟩,⟨(R Z967 u91 91),(R u117 Z2847 117),(R (R (R Z4891 u78 78) u114 114) u124 124),(R (R Z7433 u64 64) u128 128)⟩,⟨(R Z1311 u58 58),Z3540,(R (R Z5201 u90 90) u112 112),(R Z1311 u58 58)⟩⟩,⟨⟨(R u68 Z171 68),Z1986,Z3884,(R (R Z5507 u91 91) u124 124)⟩,⟨(R u4 Z561 4),Z2576,(R (R Z4785 u78 78) u90 90),(R Z5843 u112 112)⟩,⟨Z1023,(R u57 Z3001 57),(R (R Z4938 u15 15) u90 90),(R (R Z7604 u64 64) u128 128)⟩,⟨(R Z1473 u13 13),Z3620,Z5281,(R Z1473 u13 13)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z2080 u102 102) u112 112),Z4198,Z5555⟩,⟨(R u109 (R u77 Z645 77) 109),Z2681,(R Z4817 u78 78),(R (R Z6828 u64 64) u128 128)⟩,⟨Z1137,Z3211,(R (R Z4967 u15 15) u102 102),(R (R (R Z7753 u64 64) u94 94) u128 128)⟩,⟨(R Z1605 u91 91),Z3718,(R Z5331 u90 90),(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1802,Z3806,(R Z5389 u90 90)⟩,⟨(R u68 Z373 68),(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R Z4663 u112 112) u124 124),(R Z5676 u102 102)⟩,⟨(R u65 Z849 65),(R u53 Z2817 53),(R (R Z4869 u78 78) u112 112),(R (R Z7144 u64 64) u128 128)⟩,⟨(R u96 Z1217 96),Z3413,(R (R (R Z5039 u15 15) u112 112) u124 124),(R u96 Z1217 96)⟩⟩,⟨⟨(R u4 Z153 4),(R u68 Z1862 68),Z3859,(R (R (R Z5447 u91 91) u102 102) u112 112)⟩,⟨(R Z514 u15 15),Z2407,(R (R Z4746 u15 15) u78 78),(R Z5742 u114 114)⟩,⟨(R u4 Z978 4),(R Z2881 u64 64),(R Z4897 u78 78),(R (R (R Z7487 u64 64) u111 111) u128 128)⟩,⟨Z1347,Z3566,(R Z5221 u91 91),Z1347⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z2025 u101 101) u111 111),(R Z3982 u78 78),(R Z5527 u102 102)⟩,⟨(R u68 Z574 68),Z2635,(R (R Z4798 u78 78) u90 90),(R (R Z5851 u112 112) u124 124)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R u57 Z3011 57),(R (R Z4948 u15 15) u90 90),(R (R Z7666 u64 64) u128 128)⟩,⟨Z1553,Z3675,(R (R Z5295 u112 112) u124 124),Z1553⟩⟩,⟨⟨Z329,(R u57 (R u42 Z2093 42) 57),(R (R Z4286 u90 90) u112 112),(R Z5567 u112 112)⟩,⟨Z669,(R (R Z2718 u114 114) u124 124),(R Z4822 u78 78),(R (R (R Z7000 u64 64) u94 94) u128 128)⟩,⟨Z1156,(R Z3235 u64 64),(R (R Z4973 u15 15) u114 114),(R (R (R Z7762 u64 64) u94 94) u128 128)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z3756,(R Z5339 u90 90),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u4 Z1822 4),Z3827,(R (R (R Z5400 u90 90) u112 112) u124 124)⟩,⟨(R u1 Z389 1),(R u42 Z2243 42),Z4696,(R (R (R Z5690 u102 102) u112 112) u124 124)⟩,⟨(R (R Z914 u90 90) u114 114),(R u117 Z2833 117),(R Z4875 u78 78),(R Z7217 u94 94)⟩,⟨(R u57 Z1242 57),Z3427,(R (R (R Z5044 u15 15) u114 114) u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z162 68),(R u53 Z1881 53),Z3863,(R (R Z5478 u91 91) u124 124)⟩,⟨(R Z540 u91 91),Z2461,(R (R Z4769 u78 78) u91 91),(R Z5751 u124 124)⟩,⟨(R u68 Z999 68),(R (R Z2907 u118 118) u128 128),(R (R Z4921 u15 15) u90 90),(R Z7522 u94 94)⟩,⟨Z1364,Z3577,Z5231,Z1364⟩⟩,⟨⟨(R u65 Z207 65),Z2032,(R Z4034 u78 78),(R Z5535 u112 112)⟩,⟨(R u68 Z586 68),(R (R Z2661 u113 113) u123 123),(R (R Z4804 u78 78) u91 91),(R Z5870 u124 124)⟩,⟨(R u117 Z1067 117),(R u57 Z3015 57),(R (R (R Z4954 u15 15) u91 91) u102 102),(R (R (R Z7686 u64 64) u111 111) u128 128)⟩,⟨Z1571,Z3692,(R Z5307 u124 124),Z1571⟩⟩,⟨⟨(R u4 Z345 4),(R u42 Z2151 42),(R Z4299 u90 90),(R Z5572 u114 114)⟩,⟨(R u77 Z742 77),(R u53 Z2732 53),(R (R Z4840 u78 78) u102 102),(R (R Z7052 u64 64) u128 128)⟩,⟨Z1163,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4978 u15 15),(R (R Z7790 u64 64) u128 128)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z3762,(R (R Z5359 u90 90) u102 102),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u4 Z1836 4),Z3831,(R (R (R Z5405 u90 90) u114 114) u124 124)⟩,⟨Z440,(R u42 Z2254 42),(R (R (R Z4735 u15 15) u78 78) u90 90),(R (R Z5699 u102 102) u124 124)⟩,⟨Z944,(R u117 Z2843 117),(R (R (R Z4886 u78 78) u112 112) u124 124),(R (R Z7247 u64 64) u128 128)⟩,⟨Z1299,Z3471,(R (R Z5051 u15 15) u124 124),Z1299⟩⟩,⟨⟨(R u68 Z167 68),(R Z1950 u46 46),Z3880,(R (R Z5493 u91 91) u112 112)⟩,⟨(R u4 Z554 4),(R (R Z2477 u46 46) u64 64),(R (R Z4778 u78 78) u114 114),(R Z5815 u124 124)⟩,⟨(R u68 Z1010 68),(R u57 Z2921 57),(R Z4926 u15 15),(R Z7578 u94 94)⟩,⟨(R Z1419 u32 32),Z3593,(R (R Z5255 u102 102) u124 124),(R Z1419 u32 32)⟩⟩,⟨⟨Z243,Z2055,(R Z4048 u78 78),Z5541⟩,⟨(R u68 Z592 68),Z2668,(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z6677 u111 111)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R Z3075 u58 58) u64 64),(R (R (R Z4960 u15 15) u91 91) u114 114),Z7697⟩,⟨(R u96 Z1587 96),Z3712,(R (R (R Z5320 u90 90) u91 91) u112 112),(R u96 Z1587 96)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z4396 u112 112),(R Z5578 u124 124)⟩,⟨(R Z780 u15 15),(R u53 Z2754 53),(R (R Z4845 u78 78) u102 102),(R (R Z7117 u64 64) u128 128)⟩,⟨Z1178,Z3325,(R (R Z5006 u15 15) u114 114),(R (R Z7811 u64 64) u128 128)⟩,⟨(R (R (R Z1706 u101 101) u105 105) u113 113),Z3778,(R (R Z5367 u90 90) u114 114),(R (R (R Z1706 u101 101) u105 105) u113 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12070 ok12070)
