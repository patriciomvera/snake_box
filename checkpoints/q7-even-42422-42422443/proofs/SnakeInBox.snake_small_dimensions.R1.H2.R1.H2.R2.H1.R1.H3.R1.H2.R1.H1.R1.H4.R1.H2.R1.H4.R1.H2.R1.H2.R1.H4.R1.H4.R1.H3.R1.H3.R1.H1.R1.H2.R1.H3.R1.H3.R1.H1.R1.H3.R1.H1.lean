import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 7010438364923710062604) (lf 90117)) (node (lf 12416589993) (lf 112159112331340) (lf 7010591498306157215776) (lf 12416589993)) (node (lf 1646665) (lf 138553095848026) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 9298167939321234718810) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3359079) (lf 6051207674188580175886) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 11543085084) (lf 990893084902883376) (lf 8781442908838841073806)) (node (lf 14966939847) (lf 7822230230848925761582) (lf 14966939847) (lf 14966939847)) (node (lf 1957999) (lf 1022425976594284558) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 9060515868) (lf 828752495148040212) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 1144026463994478620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 9371954894725486215220) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1022424878290599968) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 1116987274514333740) (lf 990893083158052886) (lf 33537319477269)) (node (lf 69823216705591) (lf 136351119769646) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675210) (lf 1144016568390025274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072825) (lf 120958896332860) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1335431) (lf 3522875) (lf 6789122472035066576908) (lf 1335431)) (node (lf 1417261) (lf 1035945570965700694) (lf 990900780410650656) (lf 1417261)) (node (lf 14564335817) (lf 139653412798566) (lf 14564335817) (lf 14564335817)) (node (lf 8121016393) (lf 9371981940512506298464) (lf 8121016393) (lf 8121016393))) (node (node (lf 42334217805837) (lf 3539315) (lf 7969741115451901263886) (lf 42334217805837)) (node (lf 16174686381) (lf 810742494416699420) (lf 7674701319752812838968) (lf 16174686381)) (node (lf 1513262256791027728) (lf 9371783754641110941742) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175177905) (lf 124807320944660) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980840616371656237060) (lf 11678031918) (lf 846777889042399252) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 1144031961552699420) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 1116994970222805046) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147481) (lf 1022418281489170468) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013838499) (lf 1135002771930857477) (lf 6125039693076896153626) (lf 12013838499)) (node (lf 1564849) (lf 14227767350) (lf 1564849) (lf 1564849)) (node (lf 1135028616763703500) (lf 1135039061183922252) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3178761) (lf 1022435875822960708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3293511) (lf 7010510422517748121612) (lf 1105927)) (node (lf 97318390243469) (lf 131956428505093) (lf 990893084097576996) (lf 97318390243469)) (node (lf 44535388872717) (lf 8043591158634331406380) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 124805308178464) (lf 811051) (lf 811051))) (node (node (lf 1215997189231337478) (lf 3383707) (lf 990910674807488526) (lf 1215997189231337478)) (node (lf 837768498751226002) (lf 98959670804508) (lf 8191246184813662093372) (lf 837768498751226002)) (node (lf 6107586627) (lf 9298167915131978907694) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 1022418280549646358) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 15033475168) (lf 891820483057057812) (lf 3825410069)) (node (lf 102816351084699) (lf 131956831207452) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048106303450790821912) (lf 1135030259721961526) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 1022435873809694758) (lf 2089211) (lf 2089211))) (node (node (lf 810740302977712260) (lf 131953476018228) (lf 7010555466210603302938) (lf 810740302977712260)) (node (lf 13624713411) (lf 126456320278586) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 120960775381080) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3227993) (lf 7969840193544191967244) (lf 1253511)) (node (lf 34637904994343) (lf 139646433263623) (lf 8191147093527231856678) (lf 34637904994343)) (node (lf 121509793800333) (lf 9150548925446248644652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1022425976460066828) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 98964972404764) (lf 855768595756695572) (lf 9731956877)) (node (lf 846777897163571364) (lf 138546787041308) (lf 7969930296323065118788) (lf 846777897163571364)) (node (lf 12544308436063486623812) (lf 1080966177230372916) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131061) (lf 1022424877887946778) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 17046741118) (lf 6789122477532624715798) (lf 50031738707979)) (node (lf 68723570745373) (lf 126455380754476) (lf 68723570745373) (lf 68723570745373)) (node (lf 9150593986187708924056) (lf 1080980471284400186) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 14093884496544902529086) (lf 1022424879901212728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 139646903238710) (lf 999920073890840602) (lf 1384489)) (node (lf 117111747289283) (lf 136353669906516) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961617) (lf 9371954913417183887446) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 720652908340871180) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 5903651734897633214476) (lf 155655)) (node (lf 3959791659) (lf 1135019265209892940) (lf 8191183119025716002848) (lf 3959791659)) (node (lf 598087) (lf 16107962464) (lf 598087) (lf 598087)) (node (lf 1892455) (lf 1080990369036681306) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3211625) (lf 7969669057857863204878) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 12482723868) (lf 8191201142220318539824) (lf 11215841098488869093392)) (node (lf 16040845455) (lf 9371756733043346669614) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 1022439170734014478) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 16106356743) (lf 936838887815544852) (lf 12013723795)) (node (lf 66524279136297) (lf 116554944118812) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106488855) (lf 1135006070466183220) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1022431475360464928) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478020865789331144716) (lf 95666437537838) (lf 990895282181341206) (lf 10478020865789331144716)) (node (lf 12819325103) (lf 102266661453876) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 9372080998813587701818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712081633) (lf 1022424880303865918) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1335443) (lf 3162431) (lf 7969714092754625363980) (lf 1335443)) (node (lf 33538124849165) (lf 1144031961552699399) (lf 999920074293493792) (lf 33538124849165)) (node (lf 1679563) (lf 138555109113976) (lf 1679563) (lf 1679563)) (node (lf 1621351947657871400) (lf 9372081019704308629600) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 7305703364793423233038) (lf 81000834017453136398098436)) (node (lf 8855234388183685070992) (lf 1008900880973791260) (lf 990906279579484216) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 8265096203806836424750) (lf 16174948557) (lf 16174948557)) (node (lf 958547) (lf 138002668584980) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 442373) (lf 972878680487821332) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 1144034160575987740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 131955623100470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8120901689) (lf 1022425978070679588) (lf 8120901689) (lf 8120901689))) (node (node (lf 1351717) (lf 1144009971319816199) (lf 7010483408616565243930) (lf 1351717)) (node (lf 1548473) (lf 819254) (lf 1548473) (lf 1548473)) (node (lf 69825498701915) (lf 963886875201421396) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 1130517868967493702) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3244369) (lf 7010555458514021908492) (lf 581639)) (node (lf 103915460010125) (lf 1135030259721961479) (lf 7969840206738331500580) (lf 103915460010125)) (node (lf 12249124497688531337228) (lf 9371756731943835041836) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941731) (lf 1022399588180606988) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 3506559) (lf 792716001010696212) (lf 783705509597364358)) (node (lf 33538661834773) (lf 981883680853491740) (lf 990910677894496316) (lf 33538661834773)) (node (lf 14295916739) (lf 1080990366083891246) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1022425977131155478) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 1966085) (lf 972891874627551252) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 138554572242972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441764553) (lf 1117019159478976566) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756268) (lf 1022420481317765168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 30239724199971) (lf 1144013270325116980) (lf 7010591495007622332442) (lf 30239724199971)) (node (lf 1613893) (lf 139650460008506) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 9371981933915436531796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 124809469722718) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3391835) (lf 8191210129628363997196) (lf 1253509)) (node (lf 34637770711055) (lf 1117019159478976519) (lf 7010609516003201613862) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 9298140892434703007788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 1022439170599796748) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 102263507337244) (lf 120956614033428) (lf 10805715085)) (node (lf 1098981675319574692) (lf 131953878056988) (lf 999920076843630662) (lf 1098981675319574692)) (node (lf 12544308436063486509076) (lf 954862083760619572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564565) (lf 1022435873004388378) (lf 7852564565) (lf 7852564565))) (node (node (lf 119857170497674) (lf 810742499852582956) (lf 7969714098252183502870) (lf 119857170497674)) (node (lf 12685107373) (lf 139649520484396) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002698) (lf 1080981570796044346) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783983) (lf 120958627897400) (lf 17114783983) (lf 17114783983))) (node (node (lf 335911) (lf 963872583764852794) (lf 7010501426313609642016) (lf 335911)) (node (lf 954875284611965060) (lf 123159664394326) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 123709890896033) (lf 1135024762163855446) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 828739301008375820) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 6936669403027247153164) (lf 286739)) (node (lf 12550774955) (lf 116554944118789) (lf 990895282852429856) (lf 12550774955)) (node (lf 5973352521) (lf 15435874404) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365720846534) (lf 1144046261378203738) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13624270987) (lf 3391851) (lf 6125039686479826386958) (lf 13624270987)) (node (lf 97318524526761) (lf 14630469660) (lf 990906279042613296) (lf 97318524526761)) (node (lf 1071978771065159822) (lf 131953072717870) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958119) (lf 124804904730644) (lf 1958119) (lf 1958119))) (node (node (lf 945853788618670227) (lf 138547391594524) (lf 846767993437601812) (lf 945853788618670227)) (node (lf 11511308765289750265880) (lf 1135023662652096540) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511405016791359471638) (lf 9371981916323250487348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 1130522264463933472) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297054836503805968) (lf 963865986695086126) (lf 990896381692985366) (lf 1297054836503805968)) (node (lf 139650796044462) (lf 12080414772) (lf 139650796044462) (lf 139650796044462)) (node (lf 139103053766869) (lf 8486466156383682871372) (lf 139103053766869) (lf 139103053766869)) (node (lf 1144052860462170336) (lf 1022435875420307518) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 1089541) (lf 3178821) (lf 6936714439023520940044) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1035947769988956250) (lf 7010555471708161441828) (lf 90673421238057828838834188)) (node (lf 1663171) (lf 783720896786710572) (lf 1663171) (lf 1663171)) (node (lf 1007725) (lf 1144050653250650212) (lf 1007725) (lf 1007725))) (node (node (lf 774698310208405636) (lf 3375485) (lf 7305739393590442262542) (lf 774698310208405636)) (node (lf 3557187603) (lf 1144008871808172060) (lf 999920075904106552) (lf 3557187603)) (node (lf 16174948497) (lf 1080981569990737966) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 16846127124) (lf 974899) (lf 974899))) (node (node (lf 117657945956486) (lf 12482723845) (lf 882808885621522452) (lf 117657945956486)) (node (lf 105016045559979) (lf 1117015860944044060) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 131955757334582) (lf 1777753) (lf 1777753)) (node (lf 16712114361) (lf 1022439172210409508) (lf 16712114361) (lf 16712114361))) (node (node (lf 88253503491431971867082756) (lf 918833288956182580) (lf 990879889286758426) (lf 88253503491431971867082756)) (node (lf 1515697) (lf 16912449590) (lf 1515697) (lf 1515697)) (node (lf 15101321435) (lf 9371909876321398472788) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 972891875365814352) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3195219) (lf 6936804511016068513804) (lf 1630343)) (node (lf 6936768500368374268044) (lf 126452897726564) (lf 990896382632509476) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9371783753541599313964) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 1022408384273760268) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 126452897726469) (lf 891795194289242132) (lf 3288473615)) (node (lf 33538661720085) (lf 131953475354652) (lf 7969930293024530235454) (lf 33538661720085)) (node (lf 14430134419) (lf 1144046258425413678) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 124809334931478) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 16644087928) (lf 999917870841004052) (lf 12416458905)) (node (lf 33539064504349) (lf 1144052852273938460) (lf 33539064504349) (lf 33539064504349)) (node (lf 136903762043081) (lf 139654083887158) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347516) (lf 1022431476434206768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 116557158711350) (lf 7674692296060883664922) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 16107798604) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 9298276022413756923988) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293463) (lf 6124958620587021942796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384593) (lf 3318163) (lf 990910674673270796) (lf 1384593)) (node (lf 97318524477583) (lf 1144040758250029158) (lf 990896382766727206) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 131952938876972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 1022401787338113038) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 112159246352412) (lf 828750296124751892) (lf 14027071633)) (node (lf 34638441930791) (lf 954875276826345500) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 9298122882434240004148) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114389) (lf 1022407286104293408) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983751221386) (lf 954857687928700972) (lf 7010501420816051503126) (lf 981886983751221386)) (node (lf 139100906021037) (lf 112161863598126) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610379350227) (lf 9371927876426256826426) (lf 122610379350227) (lf 122610379350227)) (node (lf 9408965512754617893054) (lf 1022421581634715708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825606697) (lf 102261292744709) (lf 7010510433512864399392) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272225) (lf 9371981935014948159574) (lf 15101272225) (lf 15101272225)) (node (lf 3375405) (lf 972854491231715340) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7969687071156861091852) (lf 1204357)) (node (lf 11745452171) (lf 1117009264746889300) (lf 990896382364074016) (lf 11745452171)) (node (lf 14027399367) (lf 17046683748) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1135030259721994336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3359091) (lf 7010501416418004992014) (lf 1155085)) (node (lf 11879702673) (lf 1966108) (lf 7231970454783723536440) (lf 11879702673)) (node (lf 53331750395977) (lf 8264979110216524578862) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958063) (lf 124805710135316) (lf 1958063) (lf 1958063))) (node (node (lf 46732801187861) (lf 139646432673799) (lf 846773490995822612) (lf 46732801187861)) (node (lf 16711622837) (lf 1035945568885194780) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881943) (lf 9372062981116543303732) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 1022439171941974048) (lf 17114783959) (lf 17114783959))) (node (node (lf 123156108083344) (lf 1035923580733145134) (lf 990906277297782806) (lf 123156108083344)) (node (lf 12819308721) (lf 138550545711156) (lf 12819308721) (lf 12819308721)) (node (lf 139103053717709) (lf 9298167931624653324364) (lf 139103053717709) (lf 139103053717709)) (node (lf 3416479) (lf 1130525565012131902) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3162439) (lf 7969732107153134878732) (lf 565253)) (node (lf 103915460059301) (lf 1117012563281772634) (lf 7010591500505180471332) (lf 103915460059301)) (node (lf 14698504331) (lf 6862999537914772619308) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 9372063008604333998182) (lf 1007727) (lf 1007727))) (node (node (lf 918828891648401540) (lf 3473789) (lf 8191210130727875624974) (lf 918828891648401540)) (node (lf 12148170915) (lf 95664222879772) (lf 8191210156016643063868) (lf 12148170915)) (node (lf 1728595) (lf 1080983769014026286) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1130491477466808342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 13691314252) (lf 999902477677985812) (lf 2214797335)) (node (lf 103916399583387) (lf 16106946588) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 131956025802806) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 1022421580158320678) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 1008905281503756340) (lf 990882088310046746) (lf 99517413499043)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 1008922871475208276) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 124809335406672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3408215) (lf 990893082486964236) (lf 598033)) (node (lf 8707709974640019669132) (lf 136347495727111) (lf 999920074561929252) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 9150539918246993887276) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859787) (lf 1022420478901846028) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 94566925828124) (lf 747682203089190932) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 116553870131228) (lf 8191327250706466537534) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 954862082686631988) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1022418280818081818) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 16912523388) (lf 6936669408524805292054) (lf 1269787)) (node (lf 68723570860061) (lf 102266124582956) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843240136) (lf 8265060181606887161914) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 9335178535360133824700) (lf 1130525564072607792) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486285992611741450374) (lf 126452763508790) (lf 990900780007997466) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 9371927891819419615318) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 7305550241306580729868) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646761) (lf 3514795) (lf 846754799297921038) (lf 1646761)) (node (lf 105015105872015) (lf 1144050653250650117) (lf 8191327237512327004198) (lf 105015105872015)) (node (lf 14027382927) (lf 9372062976718496792620) (lf 14027382927) (lf 14027382927)) (node (lf 16980484301) (lf 1022413881966198798) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 123151744991239) (lf 972865486348091412) (lf 1543675923)) (node (lf 34638307680279) (lf 1035940071326973980) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269854716114) (lf 9298140896832749518900) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443416757) (lf 1022418281220735008) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 94566926286892) (lf 990883187553255446) (lf 15944730714125)) (node (lf 139100905971885) (lf 123156980039726) (lf 139100905971885) (lf 139100905971885)) (node (lf 121510733373595) (lf 9298167921729048674362) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089209) (lf 1130517868296405052) (lf 2089209) (lf 2089209))) (node (node (lf 11879653543) (lf 1116994971095728186) (lf 7674638256163890004000) (lf 11879653543)) (node (lf 15503777987) (lf 14630551642) (lf 15503777987) (lf 15503777987)) (node (lf 843875) (lf 9372062999808240975958) (lf 843875) (lf 843875)) (node (lf 3178801) (lf 5903633720499123699724) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 7969669056758351577100) (lf 155653)) (node (lf 828759099802173604) (lf 112159246549068) (lf 7674674284960909033504) (lf 828759099802173604)) (node (lf 4899528773) (lf 139652607492186) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 9371954915616207143002) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3424615) (lf 6124994650483552600078) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 11677319196) (lf 7010609521500759752752) (lf 8781505959783715651726)) (node (lf 14966939791) (lf 8264952088618760306734) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 1022431474152505358) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 126452897726492) (lf 846766893925957652) (lf 3422773267)) (node (lf 1515577) (lf 963886874261880860) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1035926877187637300) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1130511269347491872) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 1135001673023848492) (lf 7010609507207108591638) (lf 33537319477261)) (node (lf 69823216705583) (lf 138550143057966) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 1135039059975962682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980517089) (lf 124809335242812) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1204363) (lf 3195197) (lf 6936696424625011425292) (lf 1204363)) (node (lf 33538393350181) (lf 1035945571099918422) (lf 7969930276531855818784) (lf 33538393350181)) (node (lf 1663051) (lf 16644964472) (lf 1663051) (lf 1663051)) (node (lf 8121016361) (lf 1135039062526099552) (lf 8121016361) (lf 8121016361))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 990883187016384526) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 94561624227868) (lf 990896383974686776) (lf 132503030833297)) (node (lf 12396644407632368042000) (lf 8265060175009817395246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16174948529) (lf 124807723646996) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237015) (lf 11678048302) (lf 855785088431357972) (lf 1237015)) (node (lf 34638710399003) (lf 1008926169741606940) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068439) (lf 1135009369000722486) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147449) (lf 1022420480512458788) (lf 8121147449) (lf 8121147449))) (node (node (lf 11476983971) (lf 1135002772535476270) (lf 6493974574551758274586) (lf 11476983971)) (node (lf 1564833) (lf 14362001462) (lf 1564833) (lf 1564833)) (node (lf 1135030266232471756) (lf 1144046260438679628) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 124809335308356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3342663) (lf 7969741114352389636108) (lf 122887)) (node (lf 130304007577765) (lf 131956428808288) (lf 7010609514903689986084) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 8264952087519248678956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 124807724097604) (lf 614443) (lf 614443))) (node (node (lf 96216999387275) (lf 3408255) (lf 693636807732150292) (lf 96216999387275)) (node (lf 1482805) (lf 837768490630152220) (lf 7969930291925018607676) (lf 1482805)) (node (lf 102157552558725185994768402) (lf 9371954891426951331886) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 1022420479572934678) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 1089636) (lf 120959432949780) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 1135033558256893980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297584074776) (lf 1144037459110920246) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 124809335062566) (lf 2056411) (lf 2056411))) (node (node (lf 810742502000967812) (lf 131953475354631) (lf 7969786158045244817434) (lf 810742502000967812)) (node (lf 14161584323) (lf 16107651130) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 131955623231572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 124809335472216) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3277145) (lf 990895281510252556) (lf 1384583)) (node (lf 26941189316623) (lf 139647037456484) (lf 6936804525309719674918) (lf 26941189316623)) (node (lf 130305886822541) (lf 9298122878036193493036) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 1022431474018287628) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 98959536390151) (lf 891797393312530452) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 954865381221548060) (lf 990910678431367236) (lf 9002857885867424759972)) (node (lf 12544182333624451366932) (lf 9297996781644673400884) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566565) (lf 1022425977399590938) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073868947) (lf 17046683655) (lf 6936696430122569564182) (lf 120409073868947)) (node (lf 11658617006051033448476) (lf 16107536428) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1794139) (lf 9298113878533520130106) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 1022425979412856888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782949) (lf 139647037456438) (lf 6493992592248802672672) (lf 2751782949)) (node (lf 918844288368394372) (lf 138552693194836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305049) (lf 1035945568885309526) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 738667307118788620) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3178809) (lf 6125012663782550487052) (lf 286727)) (node (lf 3959808043) (lf 1144026464464650316) (lf 7010609512704666730528) (lf 3959808043)) (node (lf 5436416069) (lf 136354475212896) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 9298194960918998990938) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3309929) (lf 6125012664882062114830) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 13690830876) (lf 7969849220534656024624) (lf 11215841098488869093392)) (node (lf 1071978771065159878) (lf 954858784151748654) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974511) (lf 1130525561790906382) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 136348368306204) (lf 972867685371379732) (lf 14161207443)) (node (lf 66524279136281) (lf 1035944469373550620) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232641372183) (lf 1144013269855141940) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 1130517866417356832) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 837765197128482862) (lf 8191201127926667378710) (lf 1318945)) (node (lf 17114325179) (lf 112162266251316) (lf 17114325179) (lf 17114325179)) (node (lf 123709890978005) (lf 954875277900152908) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040049) (lf 1022425979815510078) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1597587) (lf 3309887) (lf 990879888347234316) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 1008926172224684122) (lf 7010510435711887654948) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 139654620758136) (lf 13758980291) (lf 13758980291)) (node (lf 1621361843396739112) (lf 1144040757645852772) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 112709673787531) (lf 3449251) (lf 7674638246268285353998) (lf 112709673787531)) (node (lf 1466419) (lf 1035922479140667420) (lf 8191291218610912624696) (lf 1466419)) (node (lf 14027432081) (lf 1080980470479093806) (lf 14027432081) (lf 14027432081)) (node (lf 958515) (lf 124809065988116) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 1089590) (lf 120958627545108) (lf 118207768879251)) (node (lf 94905178124558541550600218) (lf 123152013983772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 1135023662652096566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 1022431475628900388) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528357404707) (lf 1144009971924451374) (lf 7305631313796454940698) (lf 55528357404707)) (node (lf 1548465) (lf 15435874358) (lf 1548465) (lf 1548465)) (node (lf 69825498701911) (lf 8486466160781729382484) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 1022435875957178438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3260753) (lf 7674638245168773726220) (lf 1171591)) (node (lf 130304812884133) (lf 1144037459580928096) (lf 990895283120865316) (lf 130304812884133)) (node (lf 121510062301387) (lf 1144008871808253996) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 1022401787203895308) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 3539327) (lf 828744798566531092) (lf 1187857)) (node (lf 33538930286629) (lf 1008905279020367900) (lf 8191327249606954909756) (lf 33538930286629)) (node (lf 14295916691) (lf 9298194936729743179822) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1022431474689376278) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1966213) (lf 120960238354452) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 139654083887132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043093) (lf 1135033558256894006) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020088513050675347516) (lf 1022421580829409328) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628540203047) (lf 1144013269854748679) (lf 990893083426488346) (lf 56628540203047)) (node (lf 55530505150531) (lf 116561923440716) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457315920) (lf 1117024663211278420) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 138003609256030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3440987) (lf 7969876222341210996748) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 1135033558861054054) (lf 990895283255083046) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 1080987067414741036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 1130525561656688652) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 102258473926663) (lf 738678302235164692) (lf 11879456909)) (node (lf 1098981675520925860) (lf 1116994970222805020) (lf 990910679236673616) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 1080980470881746996) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564533) (lf 124809334964250) (lf 7852564533) (lf 7852564533))) (node (node (lf 119859250946194) (lf 94566925910060) (lf 990879889018322966) (lf 119859250946194)) (node (lf 16980091067) (lf 98967723868206) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844703002650) (lf 8265123232001670463546) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783967) (lf 124809335210040) (lf 17114783967) (lf 17114783967))) (node (node (lf 3288670245) (lf 981886982274367546) (lf 990882088712699936) (lf 3288670245)) (node (lf 1630279) (lf 14362116182) (lf 1630279) (lf 1630279)) (node (lf 15101304993) (lf 1144031961552814166) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 846753699786293260) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 7010456379322219577356) (lf 548883)) (node (lf 11611234443) (lf 116557158842452) (lf 8191201133424225517600) (lf 11611234443)) (node (lf 663625) (lf 1966180) (lf 663625) (lf 663625)) (node (lf 1108016365720846502) (lf 9372081016405773746266) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11476885643) (lf 3457387) (lf 6493974567954688507918) (lf 11476885643)) (node (lf 11879702701) (lf 15033171996) (lf 990910677089189936) (lf 11879702701)) (node (lf 1071978771065127054) (lf 1116988373153005614) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 124805307432980) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 138546786828295) (lf 855775192826560532) (lf 46731190509587)) (node (lf 11511308765289616048152) (lf 981902372551442460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110882003) (lf 1117024661063794740) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 120957017284640) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164750401552) (lf 981880385204600878) (lf 8191210135125922136086) (lf 10625756950164750401552)) (node (lf 12819341497) (lf 126455917625396) (lf 12819341497) (lf 12819341497)) (node (lf 139103053766861) (lf 8486484170782192386124) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 120959030550590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3195205) (lf 7010501415318493364236) (lf 106501)) (node (lf 90673421238059478307602444) (lf 131956025802757) (lf 990888686051000356) (lf 90673421238059478307602444)) (node (lf 1794251) (lf 1080959579623637036) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 1144052852273938532) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 3391869) (lf 7010609502809062080526) (lf 918813498284261508)) (node (lf 3959873587) (lf 918829986595848220) (lf 7231979464182001549372) (lf 3959873587)) (node (lf 132506252353741) (lf 9150548926545760272430) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 124809468690452) (lf 811091) (lf 811091))) (node (node (lf 117657878806662) (lf 12483338298) (lf 936852081955274772) (lf 117657878806662)) (node (lf 105016045559963) (lf 1135030259721961500) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348821) (lf 1117010363385823286) (lf 53332287348821) (lf 53332287348821)) (node (lf 16711884985) (lf 1022413883576811558) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274378863047984037892) (lf 954862085975212084) (lf 8191075029336124031002) (lf 88255274378863047984037892)) (node (lf 1515681) (lf 17046683702) (lf 1515681) (lf 1515681)) (node (lf 140202833862875) (lf 1080983771564163156) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 1022435876628267088) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3375445) (lf 7010591487311040937996) (lf 139271)) (node (lf 8707709976289488486564) (lf 16107216996) (lf 8191210142822503530532) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 8265060173910305767468) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 1022413881831981068) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 16107216903) (lf 972859988789870612) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1116991671687872540) (lf 990906279982137406) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 9372062977818008420398) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1022439171270885398) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 16643981319) (lf 122060555403284) (lf 14563942553)) (node (lf 68723570860085) (lf 95669054717996) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043033) (lf 1135043453861691446) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549853) (lf 1022435874480783408) (lf 16980549853) (lf 16980549853))) (node (node (lf 88859811120685952419553286) (lf 117656670355510) (lf 7969840201240773361690) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 9372062998708729348180) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 6493893502061884063756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646737) (lf 3375457) (lf 999920072951316492) (lf 1646737)) (node (lf 105015240155279) (lf 138554572316796) (lf 8191210143922015158310) (lf 105015240155279)) (node (lf 14966989003) (lf 9371981911925203976236) (lf 14966989003) (lf 14966989003)) (node (lf 16980517101) (lf 1022405085873045518) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 116557158711324) (lf 846764694902669332) (lf 14027202705)) (node (lf 34638441930775) (lf 963882476215304220) (lf 34638441930775) (lf 34638441930775)) (node (lf 134705007206597) (lf 8265123228703135580212) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 1022408385615937568) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236565) (lf 963864887183458348) (lf 6936723451720333836310) (lf 18143888236565)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 1008908577824047162) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114833145) (lf 1022424880169648188) (lf 17114833145) (lf 17114833145))) (node (node (lf 401449) (lf 102263507681338) (lf 990883188224344096) (lf 401449)) (node (lf 12027736550504451858438) (lf 138552827412566) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101206689) (lf 1135039061855010902) (lf 15101206689) (lf 15101206689)) (node (lf 3440941) (lf 120955674460172) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 990876589812301836) (lf 1335429)) (node (lf 12550758563) (lf 1117009263874179079) (lf 8191210140623480274976) (lf 12550758563)) (node (lf 14564270279) (lf 16108011622) (lf 14564270279) (lf 14564270279)) (node (lf 8121016421) (lf 1144037459110953056) (lf 8121016421) (lf 8121016421))) (node (node (lf 24740957888523) (lf 3391859) (lf 7305649321597894688782) (lf 24740957888523)) (node (lf 16174686383) (lf 16643981340) (lf 7674692312553558081592) (lf 16174686383)) (node (lf 53331750395921) (lf 1080966176827719726) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194321) (lf 124806381305876) (lf 16175194321) (lf 16175194321))) (node (node (lf 83417800140907063963435012) (lf 11543814188) (lf 855780690384781332) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 131955757334556) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 9372080995515052818484) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1130525562998865952) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 131953073365038) (lf 990910675344359446) (lf 2617548835)) (node (lf 12819308705) (lf 139650057355316) (lf 12819308705) (lf 12819308705)) (node (lf 1008927827197329612) (lf 9371954907919625748556) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3449251) (lf 1022425980218163268) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 3211591) (lf 990882087370522636) (lf 1155205)) (node (lf 95119232770189) (lf 123152013983749) (lf 7231952429390097743908) (lf 95119232770189)) (node (lf 1679437) (lf 7527082324569524437036) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 9372081023002843512934) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3506557) (lf 7305793436785970806798) (lf 1171471)) (node (lf 12148170899) (lf 131953072652316) (lf 990899682778054716) (lf 12148170899)) (node (lf 5839167571) (lf 9371927869829187059758) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 1022407285433204758) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 14228185172) (lf 972881979022753812) (lf 3825410071)) (node (lf 105015911276715) (lf 136347495727132) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 1144034160575987766) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 1022424878693253158) (lf 1007707) (lf 1007707))) (node (node (lf 99517413531813) (lf 98964972798004) (lf 6936723453919357091866) (lf 99517413531813)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 8486511196778003169364) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 138003474939984) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3424599) (lf 7010609501709550452748) (lf 335897)) (node (lf 8707709976289488437388) (lf 138547391594596) (lf 6789194543922755797030) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 8265105209906579554348) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 1130506869958737932) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 94560953008135) (lf 792718200033984532) (lf 3288604689)) (node (lf 101716973740197) (lf 123151745204252) (lf 999920076306759742) (lf 101716973740197)) (node (lf 48933972369429) (lf 131953475371060) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 1022420479841370138) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437539397651) (lf 16912449543) (lf 7010456384819777716246) (lf 32437539397651)) (node (lf 33538661785629) (lf 117659287601196) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265118743802991411352) (lf 918836585276473402) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089087) (lf 1022420481854636088) (lf 2089087) (lf 2089087))) (node (node (lf 1035920284480454790) (lf 16107216950) (lf 7969930273233320935450) (lf 1035920284480454790)) (node (lf 97926681115943860034904068) (lf 123159530176596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321433) (lf 1008923970986836054) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 990869992742436876) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7379454317793767374980) (lf 3375461) (lf 855761998686879758) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 1144050653720461432) (lf 999920074696146982) (lf 131403384938639)) (node (lf 16040845521) (lf 9372080991117006307372) (lf 16040845521) (lf 16040845521)) (node (lf 16980484269) (lf 1022418280012775438) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 123154362794012) (lf 120957016735764) (lf 1812111379)) (node (lf 34638307581975) (lf 131955086163996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 1008905279289163828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 1022420480244023328) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 1035922481221517356) (lf 8191147084731138834454) (lf 33537051025429)) (node (lf 1135011022429913260) (lf 11677761582) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245066955) (lf 9371954898024021098554) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114734817) (lf 972880880249536572) (lf 17114734817) (lf 17114734817))) (node (node (lf 12416524455) (lf 1135009369605242938) (lf 7969786161343779700768) (lf 12416524455)) (node (lf 127008023044291) (lf 126458467762266) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 9372081014206750490710) (lf 811075) (lf 811075)) (node (lf 3211569) (lf 6051207673089068548108) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 990874390789013516) (lf 548869)) (node (lf 1400875) (lf 131955086630988) (lf 7969822190140798730272) (lf 1400875)) (node (lf 5436416071) (lf 15033204832) (lf 5436416071) (lf 5436416071)) (node (lf 6778560549) (lf 131956025884762) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3457383) (lf 6936651389728249266190) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 12080021532) (lf 7231970450385677025328) (lf 8781505959783715618958)) (node (lf 16040845511) (lf 1080962878292787246) (lf 16040845511) (lf 16040845511)) (node (lf 7449927727) (lf 1022435872199081998) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 16106356741) (lf 855774093314916372) (lf 5570256915)) (node (lf 31339772813353) (lf 981901273039798300) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 131953475747892) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 1022425977802244128) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537050976269) (lf 1144008872278605868) (lf 7305757412386998288406) (lf 33537050976269)) (node (lf 69823216672815) (lf 139649654702126) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 1144046259230720058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072817) (lf 138003474776124) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1335435) (lf 3244349) (lf 7010483400919983849484) (lf 1335435)) (node (lf 26941055082509) (lf 131955757719638) (lf 990906277968871456) (lf 26941055082509)) (node (lf 5167996995) (lf 16913399932) (lf 5167996995) (lf 5167996995)) (node (lf 8121000009) (lf 1144046261780856928) (lf 8121000009) (lf 8121000009))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 8191102044336818536462) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 837764092583575580) (lf 990899682509619256) (lf 16174686377)) (node (lf 14027432137) (lf 918829988206706734) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919390896) (lf 124807857881108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632912558071889926) (lf 12080021511) (lf 882806686598234132) (lf 10256632912558071889926)) (node (lf 33539064487963) (lf 119853479051292) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571270) (lf 1144016568389681206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440164409) (lf 1022421580024102948) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013854883) (lf 1144009971319816197) (lf 6789122479731647971354) (lf 12013854883)) (node (lf 12685090993) (lf 14630469686) (lf 12685090993) (lf 12685090993)) (node (lf 1826911) (lf 9372081008709192351820) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 1022439174357893188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3440973) (lf 990883186882166796) (lf 188423)) (node (lf 103915728511117) (lf 131956428505095) (lf 7231970443788607258660) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 1080962878158569516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 1022395190134030348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745239183) (lf 3441023) (lf 720658405899026452) (lf 11745239183)) (node (lf 33538930286643) (lf 918833285130780700) (lf 990906279847919676) (lf 33538930286643)) (node (lf 14430150867) (lf 131953073094702) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 1022421579084578838) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 1106020) (lf 999906875724562452) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 1144040757645852700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297449857048) (lf 16106946614) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 1022439172344627238) (lf 2056379) (lf 2056379))) (node (node (lf 810742502202318980) (lf 1116991672560844852) (lf 990888685379911706) (lf 810742502202318980)) (node (lf 14161600707) (lf 136351925076026) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 1080990368634028116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293461) (lf 138003475005528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3342681) (lf 8191201122429109239820) (lf 1646727)) (node (lf 61026184060967) (lf 131956831207429) (lf 7674674288259443916838) (lf 61026184060967)) (node (lf 130306960629901) (lf 8265123224305089069100) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1022435872064864268) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 98965106622492) (lf 936833390257324052) (lf 11879456911)) (node (lf 1098981675520925874) (lf 1008908577555300380) (lf 999920076709412932) (lf 1098981675520925874)) (node (lf 12544308436063486623764) (lf 9371783757939645825076) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 1022431474957811738) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 17046757502) (lf 7010483406417541988374) (lf 120409073868939)) (node (lf 11658900734476825231388) (lf 136350985551916) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 52232909905947) (lf 8043744288718243676218) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544365527102) (lf 1022431476971077688) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670247) (lf 918836587491065914) (lf 6789140497428692369440) (lf 3288670247)) (node (lf 954873085387358340) (lf 139652204838996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890961569) (lf 131955757449302) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 747674506507747340) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 6493947545257412608012) (lf 155659)) (node (lf 11745468587) (lf 981901275925528660) (lf 7674692299359418548256) (lf 11745468587)) (node (lf 5973286981) (lf 138553498501216) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 9371981937213971415130) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3342697) (lf 6936669404126758780942) (lf 10403045515)) (node (lf 1369121227842846736) (lf 14227767324) (lf 990896383437815856) (lf 1369121227842846736)) (node (lf 999913480043151502) (lf 963865983540707374) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194287) (lf 82470016040980) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 136347495137287) (lf 120957285203988) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 131955623100444) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215151174) (lf 1080990366486544436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 972865487086747680) (lf 7986798647) (lf 7986798647))) (node (node (lf 53328528777241) (lf 918829990421299246) (lf 7674701301061115166742) (lf 53328528777241)) (node (lf 17114325167) (lf 119858847760436) (lf 17114325167) (lf 17114325167)) (node (lf 123709890977997) (lf 8486457149184428113996) (lf 123709890977997) (lf 123709890977997)) (node (lf 2040033) (lf 1022431477373730878) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1597603) (lf 3350935) (lf 8191075021639542636556) (lf 1597603)) (node (lf 90673421184014633310388236) (lf 119855693725786) (lf 6789194542823244169252) (lf 90673421184014633310388236)) (node (lf 14698520779) (lf 139654889193596) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 138554572243044) (lf 909421) (lf 909421))) (node (node (lf 112711552835723) (lf 3187075) (lf 990888684574605326) (lf 112711552835723)) (node (lf 3691421747) (lf 131952938418204) (lf 990910677626060856) (lf 3691421747)) (node (lf 15101206729) (lf 9150539919346505515054) (lf 15101206729) (lf 15101206729)) (node (lf 974947) (lf 14764761108) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 442375) (lf 999900278654697492) (lf 83573018345606)) (node (lf 94905178115550791936065562) (lf 1035951066443415580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061472918) (lf 1008923970718318646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130745) (lf 1022435873675477028) (lf 16712130745) (lf 16712130745))) (node (node (lf 55528357437477) (lf 98964972421172) (lf 7674566195271317061658) (lf 55528357437477)) (node (lf 1548449) (lf 1966134) (lf 1548449) (lf 1548449)) (node (lf 69825364451415) (lf 1080981572540874836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 124809335324742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3293521) (lf 990888684440387596) (lf 1237127)) (node (lf 130303739076749) (lf 1144037459715145824) (lf 8191201135623248773156) (lf 130303739076749)) (node (lf 114912724082829) (lf 1080966176693501996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 1022405085738827788) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 95666437472263) (lf 846759197344448532) (lf 1140973581)) (node (lf 33538930286613) (lf 98962757812252) (lf 999920076172542012) (lf 33538930286613)) (node (lf 14698602707) (lf 9371981913024715604014) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1130517865746268182) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1966087) (lf 999913472794427412) (lf 12416393367)) (node (lf 1548349) (lf 1135043453861691420) (lf 1548349) (lf 1548349)) (node (lf 119311441764505) (lf 1144040757645852726) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711436586065756220) (lf 1022424879364341808) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88858040197222780681601030) (lf 102263507337270) (lf 7010609509406131847194) (lf 88858040197222780681601030)) (node (lf 55531042021443) (lf 117661435084876) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315872) (lf 1135039061720793172) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227927) (lf 5534662810227242549260) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3490139) (lf 990900779068473356) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1144040757645852677) (lf 7674701309857208188966) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 9298167914032467279916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 124804099375118) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 102263641554972) (lf 747685501624123412) (lf 14026940557)) (node (lf 34638441930803) (lf 1135009369000722460) (lf 999920077514719312) (lf 34638441930803)) (node (lf 121510599237829) (lf 1080981570393391156) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852433461) (lf 138003474497562) (lf 7852433461) (lf 7852433461))) (node (node (lf 119859250946186) (lf 837764097616855084) (lf 6125057705276382412822) (lf 119859250946186)) (node (lf 103916399665325) (lf 11677384750) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696389844702937114) (lf 1080983769819332666) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17114718431) (lf 1022439173552586808) (lf 17114718431) (lf 17114718431))) (node (node (lf 3825541157) (lf 1008908577555300357) (lf 6789149504627947126816) (lf 3825541157)) (node (lf 12027664485213765386246) (lf 126458199326806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101272273) (lf 1080990368768245846) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 855760899175251980) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 7305604284502109274124) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 131955623100421) (lf 7674701306558673305632) (lf 11745452195)) (node (lf 729161) (lf 16643981412) (lf 729161) (lf 729161)) (node (lf 1071983720075411622) (lf 1035951066443448416) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13624369291) (lf 3285391) (lf 7674566188674247294990) (lf 13624369291)) (node (lf 132503030849709) (lf 819228) (lf 999920075367235632) (lf 132503030849709)) (node (lf 1071978770662473870) (lf 1135002771930923054) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2089199) (lf 137999446966292) (lf 2089199) (lf 2089199))) (node (node (lf 29139004497941) (lf 138547525812252) (lf 120957419438100) (lf 29139004497941)) (node (lf 12416622761) (lf 1008923970718318620) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881991) (lf 1135039059573309492) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 124809335013408) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297089471455625232) (lf 1008901982968873006) (lf 7305793441184017317910) (lf 1297089471455625232)) (node (lf 12819341473) (lf 16107601972) (lf 12819341473) (lf 12819341473)) (node (lf 123709890928845) (lf 1008918473428697164) (lf 123709890928845) (lf 123709890928845)) (node (lf 3260675) (lf 124809335259198) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3293509) (lf 7231862344203410636812) (lf 172037)) (node (lf 97318390292645) (lf 131956026155098) (lf 8191147092427720228900) (lf 97318390292645)) (node (lf 1663115) (lf 9297942734051098345516) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 1135039062928752742) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 990895281644470286) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 981880382318559260) (lf 7969849227131725791292) (lf 3691405347)) (node (lf 132505178579089) (lf 9298122879135705120814) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 138003608223764) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 12482723847) (lf 972880879511109652) (lf 1253401)) (node (lf 103916399648939) (lf 1144037459110920220) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882133) (lf 1135024762163740726) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 1022418281623388198) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274414891845003001860) (lf 963869285229969460) (lf 6789140494130157486106) (lf 88255274414891845003001860)) (node (lf 1450145) (lf 112162668904506) (lf 1450145) (lf 1450145)) (node (lf 15101321431) (lf 9150566961834990714964) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 1130522267685158992) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3424597) (lf 7231952416195958210572) (lf 204817)) (node (lf 8707655931444491223180) (lf 136347495727109) (lf 990899681167441956) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 7896161321232462676012) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 828739303894351884) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 229381) (lf 120956345565204) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1135006070465789980) (lf 8191291221909447508030) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 9372080992216517935150) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1022405086678351898) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 16644104312) (lf 5903651740395191353366) (lf 14564139161)) (node (lf 33539064438813) (lf 98967589650476) (lf 33539064438813) (lf 33539064438813)) (node (lf 136903762026697) (lf 1144050653250650166) (lf 136903762026697) (lf 136903762026697)) (node (lf 16980484317) (lf 124809335144496) (lf 16980484317) (lf 16980484317))) (node (node (lf 127005338427555) (lf 123154228576310) (lf 990895282449776666) (lf 127005338427555)) (node (lf 97926090784102505085681668) (lf 138552156323916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 981902373222563926) (lf 15101321437) (lf 15101321437)) (node (lf 3391773) (lf 6936615359831718608908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384601) (lf 3408225) (lf 738668406630416398) (lf 1384601)) (node (lf 96218744414351) (lf 139654083944574) (lf 990906278371524646) (lf 96218744414351)) (node (lf 14027415695) (lf 1135039059036438572) (lf 14027415695) (lf 14027415695)) (node (lf 16175177933) (lf 1022407284896333838) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252850316) (lf 116553869918215) (lf 855771894291628052) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 1008918473160097820) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 981883681524891700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 1022413883174158368) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888236557) (lf 981879285692973100) (lf 7231871356900223533078) (lf 18143888236557)) (node (lf 16980091061) (lf 117659421818926) (lf 16980091061) (lf 16980091061)) (node (lf 122610379350171) (lf 8486511182484352008250) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089213) (lf 1022425979681292348) (lf 2089213) (lf 2089213))) (node (node (lf 466985) (lf 102261292744711) (lf 6789194540624220913696) (lf 466985)) (node (lf 13490512067) (lf 139652339056726) (lf 13490512067) (lf 13490512067)) (node (lf 8302034753247350751392) (lf 1144046261109768278) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 999876089398591500) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 6125039685380314759180) (lf 1138823)) (node (lf 12550758539) (lf 1135023663256404052) (lf 7305793446681575456800) (lf 12550758539)) (node (lf 14027399365) (lf 136354877866086) (lf 14027399365) (lf 14027399365)) (node (lf 6913040457) (lf 1080990369439334496) (lf 6913040457) (lf 6913040457))) (node (node (lf 42333143965709) (lf 3424627) (lf 6936723447322287325198) (lf 42333143965709)) (node (lf 11879686313) (lf 16912449564) (lf 7969840217733447778360) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 9150422825756193669166) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194289) (lf 124806918242324) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980732527781374738436) (lf 11543830572) (lf 972874282441244692) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 1117010363385823260) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 1008908577555300406) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371723990) (lf 1022408385884373028) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11208532131) (lf 131953073381422) (lf 8191327228716233981974) (lf 11208532131)) (node (lf 1564857) (lf 12482723894) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520916) (lf 131955086360652) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3514795) (lf 1022431477776384068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3227975) (lf 8191093036038052151308) (lf 1351813)) (node (lf 103915460059277) (lf 123154362826848) (lf 7674674287159932289060) (lf 103915460059277)) (node (lf 44535388921869) (lf 7822230229749414133804) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 1144052859924365436) (lf 909355) (lf 909355))) (node (node (lf 1215980696489771014) (lf 3539325) (lf 990900779202691086) (lf 1215980696489771014)) (node (lf 12550824099) (lf 1135002771930857500) (lf 7969885255928744820796) (lf 12550824099)) (node (lf 6107603027) (lf 1008901980754280494) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 1022408384944848918) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 14362402902) (lf 120959030247444) (lf 5972893719)) (node (lf 105015911276699) (lf 138546787418140) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 1035951066443415606) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 1022425978204897318) (lf 1007675) (lf 1007675))) (node (node (lf 6641602578041397330052) (lf 98962757812231) (lf 7010510430214329516058) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 123157785346106) (lf 5033730115) (lf 5033730115)) (node (lf 17114587351) (lf 1080987070099095636) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 1022439175163199568) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 7231970430594467725324) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 139646433263621) (lf 6936768496512700645414) (lf 1433647)) (node (lf 130306155323533) (lf 963864884968865836) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 1022421578413490188) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 94567060045852) (lf 828746997589819412) (lf 5436088337)) (node (lf 103915996995749) (lf 6711328796) (lf 7674737355146901635140) (lf 103915996995749)) (node (lf 46734814781461) (lf 1144013269854765108) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 1130506870898262042) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437539397643) (lf 16912539772) (lf 7305604289999667413014) (lf 32437539397643)) (node (lf 68723570810925) (lf 123156845821996) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150593986187843240088) (lf 1080976073237823546) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 69826438225983) (lf 1022421581366280248) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1035923583082487942) (lf 136348368306230) (lf 990906277566218266) (lf 1035923583082487942)) (node (lf 112713432342723) (lf 14227898452) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 1080987070233313366) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 675616911396077580) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138699) (lf 3424613) (lf 891790796242714638) (lf 1138699)) (node (lf 7010555477762724118670) (lf 1144050653250650119) (lf 6936804530807277813808) (lf 7010555477762724118670)) (node (lf 14966988943) (lf 810743594062610478) (lf 14966988943) (lf 14966988943)) (node (lf 15906480301) (lf 1022420479036063758) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422724115) (lf 6711115781) (lf 999887084514967572) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1117004865827602460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 1080987067951611956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523817079) (lf 1130506871300915232) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 131952939147308) (lf 6936804516513626652694) (lf 33537051025421)) (node (lf 1564735) (lf 126455514972206) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1035930175722520634) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089201) (lf 1022435875286089788) (lf 2089201) (lf 2089201))) (node (node (lf 11879653541) (lf 1144016568860000314) (lf 990888685782564896) (lf 11879653541)) (node (lf 15503909063) (lf 16107913306) (lf 15503909063) (lf 15503909063)) (node (lf 811043) (lf 1008926170010091610) (lf 811043) (lf 811043)) (node (lf 3244337) (lf 6124994649384040972300) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 8191029985643268849676) (lf 90119)) (node (lf 3154485291) (lf 1117004866700378188) (lf 990893083829141536) (lf 3154485291)) (node (lf 5973286983) (lf 126458870415456) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1144034160576069722) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3178857) (lf 7305586271203111387150) (lf 10403029131)) (node (lf 1450033) (lf 442396) (lf 990895283926171696) (lf 1450033)) (node (lf 14966907023) (lf 9297969756748374245422) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 124809334865934) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 16107216924) (lf 882795691481792532) (lf 10403111059)) (node (lf 66524279136309) (lf 1008922871206674460) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 1116991671688265780) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 1130512368859136032) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020867438799962124) (lf 810743599364210734) (lf 7969840199041750106134) (lf 10478020867438799962124)) (node (lf 1432179320012849198) (lf 12080037940) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9224362949183415074970) (lf 9372062984415078187066) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072801) (lf 1130525564877914172) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597579) (lf 3309885) (lf 7674566187574735667212) (lf 1597579)) (node (lf 33538393350157) (lf 1117010364392734806) (lf 990910676015448096) (lf 33538393350157)) (node (lf 6107537483) (lf 17047617662) (lf 6107537483) (lf 6107537483)) (node (lf 8120999977) (lf 9372063005305799114848) (lf 8120999977) (lf 8120999977))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 6936768483318561112078) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 954857684640038940) (lf 7969930289725995352120) (lf 16174686353)) (node (lf 15101206733) (lf 7896161322331974303790) (lf 15101206733) (lf 15101206733)) (node (lf 974965) (lf 124808529051668) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 12080701492) (lf 936849882931986452) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 131956025802780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191327264458147414166) (lf 1008922871206674486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131065) (lf 1022424878559035428) (lf 8121131065) (lf 8121131065))) (node (node (lf 8338730055520019054755) (lf 1144009971790233646) (lf 6936696432321592819738) (lf 8338730055520019054755)) (node (lf 12685090977) (lf 15033172022) (lf 12685090977) (lf 12685090977)) (node (lf 53332690034775) (lf 8265105231896812109908) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 1022431477910601798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3457357) (lf 6936768482219049484300) (lf 319495)) (node (lf 130304007577741) (lf 1135030259721961477) (lf 7674692301558441803812) (lf 130304007577741)) (node (lf 12249124496039062568972) (lf 9297969755648862617644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958125) (lf 124803965157388) (lf 1958125) (lf 1958125))) (node (node (lf 11745222795) (lf 3473791) (lf 747680004065902612) (lf 11745222795)) (node (lf 31339638579221) (lf 954862082686615580) (lf 8191291220809935880252) (lf 31339638579221)) (node (lf 14698586323) (lf 1144009971320258606) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1022424877619511318) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 15436144742) (lf 120959567183892) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 136355548954652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509781) (lf 139646433263670) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 1022418282294476848) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 1135006071070359604) (lf 6936804518712649908250) (lf 1368103)) (node (lf 8338874188302428700867) (lf 138550948364346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 9298194957620464107604) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326229) (lf 1022439175700070488) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3359067) (lf 990896381021896716) (lf 1187973)) (node (lf 34637904994319) (lf 1117019159478976517) (lf 990893084231794726) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 1080983768879808556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 124809334849548) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 8925921308) (lf 972862187813158932) (lf 14026940559)) (node (lf 1098979476296319140) (lf 102261292744732) (lf 990910678565584966) (lf 1098979476296319140)) (node (lf 12544308434414017740820) (lf 8265060178308352278580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 1130517866014703642) (lf 8389566517) (lf 8389566517))) (node (node (lf 102264984453258) (lf 783720902088310828) (lf 7305631311597431685142) (lf 102264984453258)) (node (lf 12685107381) (lf 138550008840236) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 8265105217603160948794) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457101795695841518534718) (lf 1022435875017654328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541159) (lf 954865384510095418) (lf 6936714450018637217824) (lf 3825541159)) (node (lf 954875284410613892) (lf 119861129461846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101305041) (lf 1117010363385938006) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 792710503452540940) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3227961) (lf 6789095450437302304780) (lf 548875)) (node (lf 11611234467) (lf 1008922873689800788) (lf 7969840204539308245024) (lf 11611234467)) (node (lf 598085) (lf 139653010145376) (lf 598085) (lf 598085)) (node (lf 135805189808295) (lf 1135039062123446362) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476787339) (lf 3359083) (lf 7010456380421731205134) (lf 11476787339)) (node (lf 1369121227708629008) (lf 14362001436) (lf 8191210149419573297200) (lf 1369121227708629008)) (node (lf 1071971074081079438) (lf 1008901980485500974) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 124804636262420) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 136348502523932) (lf 828753594659684372) (lf 14161240211)) (node (lf 94300641405253634983526424) (lf 1117009263874179100) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215151126) (lf 9298194940028278063156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1022435873407041568) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528777233) (lf 954858787440328750) (lf 7969849206241004863510) (lf 53328528777233)) (node (lf 140200551866543) (lf 123157382692916) (lf 140200551866543) (lf 140200551866543)) (node (lf 121510733455565) (lf 9150539935839179931724) (lf 121510733455565) (lf 121510733455565)) (node (lf 1974497) (lf 972881979761164350) (lf 1974497) (lf 1974497)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 6789140486433576091660) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 119855827943514) (lf 6936768495413189017636) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 6641611587432091074604) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 139654083887204) (lf 893027) (lf 893027))) (node (node (lf 112711552868493) (lf 3219847) (lf 8191147080333092323342) (lf 112711552868493)) (node (lf 3959857203) (lf 1116987273641295900) (lf 8191327247407931654200) (lf 3959857203)) (node (lf 16174948553) (lf 8265105211006091182126) (lf 16174948553) (lf 16174948553)) (node (lf 974931) (lf 15235514388) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 1105974) (lf 855787287454646292) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 131956428505116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 1035945568885194806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114393) (lf 124809335046180) (lf 16712114393) (lf 16712114393))) (node (node (lf 55528894341157) (lf 837768495663366196) (lf 7969714100451206758426) (lf 55528894341157)) (node (lf 12416589985) (lf 16643981366) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 9150548947436481200212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 1022439174492110918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3342673) (lf 8191147079233580695564) (lf 1368199)) (node (lf 130304812884109) (lf 126452763508836) (lf 7969849213937586257956) (lf 130304812884109)) (node (lf 121509793849541) (lf 9297996777246626889772) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941675) (lf 1022407284762116108) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 9060515845) (lf 855766396733407252) (lf 2214731791)) (node (lf 31339638464533) (lf 1035926877187244060) (lf 8191246185913173721150) (lf 31339638464533)) (node (lf 14430134467) (lf 1135039059170656302) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1022435872735952918) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1966215) (lf 120960775290900) (lf 14563877015)) (node (lf 33539064504365) (lf 1144050653250650140) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930391) (lf 138554572242998) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065690684) (lf 1022425978875985968) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88859811084653856798556166) (lf 112159112134710) (lf 7231970438291049119770) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457250336) (lf 1144046260975550548) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277079) (lf 5903597691702104670220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3539291) (lf 990906276626694156) (lf 1253521)) (node (lf 97318524510375) (lf 1144040757645852679) (lf 7969849215037097885734) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 9371954890327439704108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 1022399588314824718) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 112159112134684) (lf 792721498568917012) (lf 11879587985)) (node (lf 31339772796951) (lf 1144016568389681180) (lf 999920078051590232) (lf 31339772796951)) (node (lf 134705007239381) (lf 9150548929844295155764) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980582645) (lf 1130525562596212762) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983751221386) (lf 918828890909671468) (lf 6789140491931134230550) (lf 981886983751221386)) (node (lf 139100906021045) (lf 102266258800686) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696388194831515674) (lf 9298140900131284402234) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114587327) (lf 1130525564609478712) (lf 17114587327) (lf 17114587327))) (node (node (lf 335909) (lf 1008908577555300359) (lf 6936723457217891975200) (lf 335909)) (node (lf 12027736542807803314182) (lf 16107880534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709622460577) (lf 9150621006130030886998) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 936825693675880460) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7674539165976971395084) (lf 1138821)) (node (lf 12550791339) (lf 131955623501908) (lf 7969849211738563002400) (lf 12550791339)) (node (lf 13490512069) (lf 16912449636) (lf 13490512069) (lf 13490512069)) (node (lf 1108012517094375590) (lf 131956428537952) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 990879888481452046) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 15435874332) (lf 7010609525898806263864) (lf 11879702697)) (node (lf 1712209) (lf 7896044228741662457902) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 124805575901204) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190542357) (lf 139646903238684) (lf 828759092217905172) (lf 46731190542357)) (node (lf 12416622745) (lf 117654455762972) (lf 12416622745) (lf 12416622745)) (node (lf 135804653084887) (lf 1144046258828066868) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 138003474546720) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756950164750401552) (lf 95666437914670) (lf 990900779739562006) (lf 10625756950164750401552)) (node (lf 1564861) (lf 136351522422836) (lf 1564861) (lf 1564861)) (node (lf 139103322218701) (lf 1080987069562224716) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326211) (lf 138003474792510) (lf 3326211) (lf 3326211)))) (node (node (node (lf 303109) (lf 3342661) (lf 7674584201973245181964) (lf 303109)) (node (lf 97318390292621) (lf 131956025802759) (lf 6936804524210208047140) (lf 97318390292621)) (node (lf 14698504387) (lf 9371729710346070769708) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1144046262183510118) (lf 909411) (lf 909411))) (node (node (lf 918828891447050372) (lf 3441021) (lf 990896381156114446) (lf 918828891447050372)) (node (lf 12550840499) (lf 1008901980485435420) (lf 990896384243122236) (lf 12550840499)) (node (lf 8855446076609772716176) (lf 8265123225404600696878) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 1022405086409916438) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 12483354682) (lf 120958896013332) (lf 1677910037)) (node (lf 103916399648923) (lf 126450683117596) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 1008926169741606966) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 1022420480646676518) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044227608580) (lf 981883683739484212) (lf 6936714446720102334490) (lf 88255274414894044227608580)) (node (lf 855787295642878112) (lf 116560715481146) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967070935) (lf 9371927890719907987540) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 120960238510160) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3490133) (lf 7969822179145682452492) (lf 335889)) (node (lf 8707709976289488486540) (lf 136348368306276) (lf 990910676283883556) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1080980470344876076) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 1022418279878557708) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 1105948) (lf 720660604922314772) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 1144013269854748700) (lf 990910678028714046) (lf 93091568007182266614972436)) (node (lf 1744981) (lf 837768490630168628) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 1022413882771505178) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972878685320454294) (lf 16912449541) (lf 6125012669280108625942) (lf 972878685320454294)) (node (lf 68723570860077) (lf 11543167020) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762026649) (lf 1144052852273938486) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980353213) (lf 1022439173015715888) (lf 16980353213) (lf 16980353213))) (node (node (lf 783718705347707014) (lf 8926298166) (lf 990896381961420826) (lf 783718705347707014)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 9298140915524447191126) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490077) (lf 7010402336126691033100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3490145) (lf 747675606019375118) (lf 1646745)) (node (lf 105015105904783) (lf 1135043454465704056) (lf 990910676418101286) (lf 105015105904783)) (node (lf 14966988999) (lf 1144046258291195948) (lf 14966988999) (lf 14966988999)) (node (lf 16175177901) (lf 1022408384407977998) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 123154228576284) (lf 936836688792256532) (lf 1204243)) (node (lf 34638307680295) (lf 112156897542172) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573217476) (lf 1080983769416679476) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980549813) (lf 1130500274231050272) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477275) (lf 1008900883457245228) (lf 7674593214670058078230) (lf 33537319477275)) (node (lf 16980091053) (lf 119858445107246) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 1080987068354265146) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114800369) (lf 1022431477239513148) (lf 17114800369) (lf 17114800369))) (node (node (lf 11342766245) (lf 131953878671418) (lf 6936768493214165762080) (lf 11342766245)) (node (lf 14430036163) (lf 123159932829786) (lf 14430036163) (lf 14430036163)) (node (lf 827491) (lf 9298276023513268551766) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 5682272791614206427148) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 6493974566855176880140) (lf 1204359)) (node (lf 6862972516324592599178) (lf 117656804687958) (lf 990899680899006496) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 138553901154406) (lf 14564270277) (lf 14564270277)) (node (lf 6913040425) (lf 9298194964217533874272) (lf 6913040425) (lf 6913040425))) (node (node (lf 42334217707533) (lf 3506547) (lf 7674593210272011567118) (lf 42334217707533)) (node (lf 11879686289) (lf 17046683676) (lf 990895284463042616) (lf 11879686289)) (node (lf 1513254010118275088) (lf 9297996778346138517550) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16175177937) (lf 124807186710548) (lf 16175177937) (lf 16175177937))) (node (node (lf 83418980840614172431630340) (lf 11677319173) (lf 120958090608660) (lf 83418980840614172431630340)) (node (lf 1116994424494424216) (lf 1135024762163740700) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804653068487) (lf 102261292744758) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 1022413883442593828) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 1116988374025961518) (lf 999920073622405142) (lf 11476967587)) (node (lf 12819243169) (lf 13690830902) (lf 12819243169) (lf 12819243169)) (node (lf 1135030266232520908) (lf 9371981929517390020684) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3383707) (lf 1130517868833275972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3260743) (lf 6936723446222775697420) (lf 1613957)) (node (lf 103915728511141) (lf 1035951068523839584) (lf 7969822192339821985828) (lf 103915728511141)) (node (lf 42336231399437) (lf 7896017206044386557996) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 9372081032898448162936) (lf 811083) (lf 811083))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 990906276760911886) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 1144009971319816220) (lf 990900782289698876) (lf 12550824083)) (node (lf 6107619411) (lf 1080987067548958766) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1022413882503069718) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 14630838362) (lf 999903577189629972) (lf 2214797333)) (node (lf 105015911211163) (lf 139646433263644) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 131956428505142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 1022431475763118118) (lf 2072827) (lf 2072827))) (node (node (lf 774711505958748292) (lf 1035926879268028468) (lf 6936768489915630878746) (lf 774711505958748292)) (node (lf 13356277955) (lf 12483067962) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 9298167936022699835476) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 1130525566220091472) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3211609) (lf 7674692288364302270476) (lf 1187975)) (node (lf 26941189349415) (lf 139646903238756) (lf 990888686185218086) (lf 26941189349415)) (node (lf 130306960629957) (lf 8486466138791496826924) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056363) (lf 1022424876948422668) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 95666437472284) (lf 846761396367736852) (lf 5436219409)) (node (lf 103916265447589) (lf 16106569756) (lf 990900782826569796) (lf 103916265447589)) (node (lf 48933972254741) (lf 8264979113515059462196) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 1022421579353014298) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738724379) (lf 17046683653) (lf 6125039690877872898070) (lf 50031738724379)) (node (lf 68723570810909) (lf 11543543852) (lf 68723570810909) (lf 68723570810909)) (node (lf 9150593986187843141784) (lf 8265096210403906191418) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529118) (lf 882806688678707256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035923583015338118) (lf 138547391594550) (lf 990910675612794906) (lf 1035923583015338118)) (node (lf 117111478853827) (lf 16107864148) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321377) (lf 9298167937122211463254) (lf 15101321377) (lf 15101321377)) (node (lf 3277089) (lf 693631310173995020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006739467) (lf 3457381) (lf 120955808677902) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1144052852743716988) (lf 7231952435987167510576) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 6862999539014284247086) (lf 16040730767) (lf 16040730767)) (node (lf 1135039063399170220) (lf 1022424877082640398) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1812127763) (lf 8926298140) (lf 792723697592205332) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 1135019264605519900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716100) (lf 9298167918430513791028) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8121147495) (lf 1022421579755667488) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 131952938418183) (lf 7674674279463350894614) (lf 18143888187405)) (node (lf 34638576148527) (lf 16107552814) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 131953878401082) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089185) (lf 1130522266342981692) (lf 2089185) (lf 2089185))) (node (node (lf 12416524453) (lf 112156897542149) (lf 6936804522011184791584) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 136354072559706) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 1080987070501748826) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 6936651388628737638412) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p36647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f602180bca84712840ca884b112a1f7a3d2c8a30f4a0172a10c4a114c7298c02e53fb80ba4fec0d8541f90fa22ac45b541d829a01eaa0dc85d0f9322b43e4489b916a226c35c54198326501ea0387cca82f505408e885f90be1efe45787be98a331241a98c50a82b10342a254138f5a1e8aa08c7dd032d1eee40088710f75503e07c8126a81b0a34188940b901e1ff2a04c3ff092932566918c951aad20264558808913b22ac44e86b890c3228c43047b3915a1ecaa03c8a30fb950161bf8d568f5b22bc3d6540385ea4de2a00c381192b0e0c64a53ff86ae0d4c4b44dd581e201ea517c5a91ba928b65178a2d00f54ff642984e4a7f71f8c3d153f98a8a1e9e02e87a710c54fde02e84a314c7298c3d253f590c2298e45188488fcb228c3f24a5f94be298c03d53f381ce01ea0b6c15500f505ae0b6802302d54fc615382a500f54fbe104835706554fb614a87498d1a0a0a27fd2ff0dca18cc3a444f789ee1b0427f53eba7b2161c33184d509a6084c107802ea7d30afc15e842aa5e31cf41c093c290b722ac42d482f898e4bc2410c82f10414f9e149827e910b225c44253898e7a0e049c448bf87fa18423b0c8bf102e1ce43b086b1064d4f9643a85cca7c74ce445853e1897e169c2b453dfa736198a9eec8b510e94f6e38286830ebd4f6632c86d10b0d4e76219866290ef21dc9ce53d78d32198a9eac4a9091d4f4e2148466a74f10b4263858f0b0d4bde3a2889306924bdc15e82bf274d4f463ef92f58f4e0172449c7450cc2086c10e92f4901f228c407481390e2204a3f8c4bf0a1d1e7e3cf87f090d321a43af4645912619129e7c433277110be3a286d5057a0afc2178588a717134c01747998f3222ca434c73b117e230c3cf8799116221a49c586330e9d4e5e39d84270cda4e5a9e6c745042e0e241a353cb842e198a9e4c53109f1219e4608866a73b1cec2b6856b0c764e72998c74502ca10e499893c88ecb1ce43b253c98e8a08740b28348a78f01cc03b8198a64f1d1499353c58d164d829e1c7090ec521de39b88bf11861e7c3cc88b110d24f0a3cec79d10ed4dde02e937706254f0e2b6856b0c661aa43a453c1820e04ca9dfc66f26094eae37a84f88abb19bc9d5875e8ab3156403b855ca77b1324265802e8a5b1d141c587708a4f14b43648526a7771a1c39c8709070a1d829dcc68b0cc54ede21a8431005d4ed639c874927674e3c9d8c7390e0a1a0c3b0460d8bf218329d7c5ff0d220ff438d8618a75b10a49cc53aba71e1d3a0ecc5ff0c060762447c64511622304447486d8f3a21b29d4c8b510d14e9e21c842ea74b02540b1842f886e00ba215c42f085600ba999d33310d14e8e0158168a7430dc433d8252a73f220c462539d8d5e1d7a9cdc6010c0600ba423c897108d48e60fa81ef24714e6633e9360a72f230c3cc8869117e1e7c45887490d5215a29cac7390ec14e4e10b8282a72302ec247538fa6fe22fa441c8ab11054e3632b865306d60d0a9c5c73b0ad21aa43a6538985660c9a9c3c20b05660cba9c2c14f02594e0e39b87488ebf1ce43af538190ce4dfe46088b08fef225c3fb537d83ae1a4c0ed537b809e075c3499348a6f30c4402e937790221e9e44a87a685d700f40fb819d03810b8617086c305d502c601d824501614dd62668582a6e703540c8529d856e0d0a164c68d017202c433a808b0432198a163c6cb0daa1492162c2c5058e0b2494e42c5a26a0b1489445138a26145c36b5371882a104c911536f833a06fa9b6c35726214dae30083e2a6d34d84331874302e14d9e0fc81f704a54876204840f24394d960d1821ea6c707cc0f791f5048247929b0c7450422198a9afc6910852198a9aec1f303de478a9adc04f03f601ea9acc1f106194d5e3a1934b01664d56106867d0a3f10b4331451d8a3e147436b5353898e05a29a8c24926954d3e9a580b30cfa094a9a6c33302cd4d2e01d80b08fc722bc3f1534983ee013c0ce81daa68f013c0fc81dca68b003c003800100ba0fb43d08839915a20e23a8c79f11621d429a1c21104b2094c1a4808701d602ca3cdc1af06b61e6a9a0c31b063a01ea99fc6e50e721c1c25d933da6361d44458879f102e226419386410d714c6e31786350d720c9c422c89d1156206a3f9c4c70b161d0c2d8931a8f370f4c37480a10bee181c43e879b0fe621149878643088d4cee037855aa673230440b53378e720acc384832f262a1d8299ad31f0b954cce3cc88c2a6631b542c452f3a5e61622997c3f7005d4cb63a2821106d20d1a40cc7391032207c3cc879d118621b43af863b0ad94c3e338930ea61717dc375866b26154cae15b82e8a65314cc2e55327868a0d1c361864f0eb14c963a1842d0b0d4c8e39f8679085a1d643608586a6430c64172531fa5f621ca98ec743099a16dc98dc4330b014c663a184cd0b6e10cc2c453178dce19bc1ae874aa6231ce4988879f11621d3435386ab0ec60ca498ac8c3262722d440c53118e72205c45f83290d621d8a987c0a104614c361578326a61706bc30353098e72219c434879f0f3222c446187490c5a1d7a983c3070e554c1639c8687040e1d84448c645118622d4448530385660cb2980c2bd03b54bfe39d84bd0ad14bf61df84170de20f9297dc8c1117d4be637a8758a5ef161c36a8348a5eb161c979c4d309aa00ba978c5910b01) (ReplayFast.packedGroup 6 0x6f2a53c8571175503ea0788baa94b1d2c9f18328a9471a3c38b8610818708640618282a9434ea42b4549f86be1d2aa4ec6e528d9526e1ea882d00b95266048848ea92f21b43d5549587a64d8aa49c08d019152460a6812ca91f14cc9f2c4ff27c952361418285042a076aa45c8010f45522610b8342a90f51fc2b6548581b6520e3d1880105194d8e9b192fea903230c9d492fea8ff4e043a5547d8cde1d2a27fd3a90f3213faa3dc3d30a6612ec37484e0a8f304a4a3bc7c90f2d51d60838166a8e7109c44b54718b1e51be2638580a8db19b49c1546b8db619b49f79469a7024e0aa28d3e30655511629d85caa88303c40cc542d8a2a157aa07c79d0b954fbe25f93eb884e15a29f0c58d0b014f0e2cc83e4a70f0a7c14e807aa6c7138442a886aa6af041c096534f8f462004147534d8cda4ed29a1c5af099a1602246c65509194cf61df83fea5ff109c97f5337806650b298dc74327d5157639b855ca6071d149a152f38e6e4cf2048c04b012110d600e843489ff1cdc27f42c980760b22876c74325e5404601d9356918300ec9a746318c624c6a45ac1f526c522be1c09336915b1d0ca2848ab83024042454c73d21d9228e022940e914319dca22489f8cee510244cc73d27dd225e39d93e0912b0dfc9c3488d8e724f0a445c08726990cae39e832a823700d408d41b3806e06ca0dac037036906c601b81b087af00e41eb43d580720f521ecc03907b1029e01980a6814700cc05140a580660292054c033015104a60228128824f01140934125808a049208fc035023d02fe02180be8183010c06041cf808e073a0e8c04703a1073602381cc824300d409043db80720f6a0dbc037036d074e02381d2823b00d408e48818e7a4c0a1f7c04907dd0fc602483f087db01241f643f380920fca3b1c7390ec51f5645a87d48f5323043d44879918222023cac8950f291f9e44a87e68f6322543d847ff912a1ffa3dcc8950f71212e44a884a907f225441f47ed91461fb23e6c8a30f991f0645187c0907b228c41e485790f2215a3ebc8790fad191644b864490fb22ac45448079156201a42ac8ab10a920de455887c905b20b441b4871905a2232432c82d10c9213e416884e908720b4421485190e2222a415c8711055209e4388826900321c440047ef90e21fba3f4c8710fd1130e45784c2906722bc4194823915e208a3c9c8ad0f2520a645688288fd722b43f546b991421ae23d5c89f0d711ea644c86b889872144261405d8f5601723d1c7a900b91e863d1805c8f2f1e8402e40158f2e00523cac79500290c9e39e8326865f1cf419743298e7a0ca2196c73d06591d3e39b874e8ecf1ce43b3456d8e7615b22b4c73b0ad115ae39d856a8adf1cec2b746078bee181a3cdc6710f354e160269384a84b1bcca1254298bfe50a2a2ac4a928a950fe33a943ea7db08349f6537b83ee4dea9bec04f26f902c607580b0a5f31cfc97c53a184224e829e0c04d27814dd63a19374a53b1d1494e536f83ee4dba9a8c08726a1075e02781d683b7013c0ed41df809e077a1ffc05107fd1dc63a0877083bb013c0ee41bf807a06fa980c04f260116163a185848b071d0c2c1434b8e8a0d2a2c4c7430b1116063a185808b0f1d0c2c3482f8e8620ba991c593264502de01d80b6816700ec05941a78c06069a1e3c601078d18662ff8618825f01340974133809a04ca098c04d0261032602580c8816b00ec05a40b9807602e2096c04d0259185e2ff86168c2b17fc30a46138bfe184a308c5ff0c2106f601e81bc838b00f40e241c1807a07020e1c03d03850f8e01f83e287cf00fc1f343e5807e0f921f4c03f07d10d0e3a28342868b1d141a243478e8a0d1a1a4c74506914c5e39b93168eb31cfc3ac4d6f8e6e35ba9d3c743274d008601e8020a85f19dca1753d98e864f620ecc04f03b14dae01f936aa5fb00fc97e47938f260052048c0c9011e0244331546780ba046c3df87a2a2ab15d40b543c587fe18041e286d69ff33fe4862817922a9519636b8111012d518e26784d1005d025e32d8096a82f050c01c9416812f196404b939aa8c3012c02782809adf1cec39e8d6ea8bf30342d48c00a8bb1c5434588bf8bfe22faa2dc6030cb6070412a54098d0e1a0c665521fa43e18148f54435804e10d4a045459a0ce44f40bf9218a8af05cc0bf901aa8ab1a2ca29c4290921514637884c70dad008603180210381513e00e801f02d1513618c82e08ea31cdc3a8544b87060dfc4f0544992d6259c1bf896ca88f1b8c9eec20b26ff0e0c9bf48b3a7ba22ca9ffc03b007a0d34a2293ff135e0d744b654458542096a9bfc687102f1cdc9bf479f8f3e205aa21c6e30cce1d2e39b874aa87b17fca1e54418542084412a47f5912e1fd2a1fc03b007e12cc238530d82f23b528d0d1a321de05e480f474d8e6e1d32876c20b261940768d0901d02f243b2a1ec713285150ee0e3828704d547a601d803d23d14dfe3a58761a6fe1d82a1cc605256550de2d6875ea34f40448118179234d40460b9817f20211d463a88816a82f137ca0b5425807a5092a1acea11cba05fc77f543385821b5aa18c73d04160dfc19351e9a20a47a40bf9032a85f00ec01e8295041a0952422c8450d71504ea09805ca85b0174a0980a8a857046448854298d12184aa13c03f09f614c42e5542586320b9a43fc89710fd)) (q (ReplayFast.packedGroup 6 0xeda98fc53b0dfa4c7c2e6566f81c6524a9c5c66104364e2c2c0442f8daa10bab36c6610436087487654c7885212a4a63566b83fe0712b34c4fb08c213e29f2c53b27c9599e452872aa8ff1c1c25f9308a7df51fc9f75665a95a1d7ab31c14b025d598636a85710afa224c1a5565f8052075ab2ec5b90ee1596e0a68130acb30d241cb834aacaf01bc09656558e3216e4296c6950a5910be2c48439085d594e2668524aca306e4995564f87fa1c6c29254378e0e50dab26c57d25ed50463d29410ac97166497c5649810e0d1ab23c59125f14d7e2ff935eac8b20844659394ac874e5431e8326ac83201c43e889d05aa136c395563f8e521382b1ec2ad0f5158ee43688bb0e9d58e61298259053e02caa66c6d52c3e53341a45637894e4f4ab1ac4c50abd58ce97d9394ac630d643a7562f8d921cd2b16c6e706a61d2a98fd31f0ebd58ae3729382ac5312dcb13c0e7092956b60148023025656b2085c2cf0361042608581090dad589604280e1269602cc06495ff88521a64aff5623842a0754349827e88e3584c3cb446988e21934234562188ca114c331561f857a086c1a4561d82360c34b0dc8130f891f1e20183bb023a1f1c1ea56198fd220d213dc27b2bfd585e06e8849093958560a681fb063d584e3f581cd04ba0322b08c0d50066011407c87a10f7e583e0bf811cac1b03ec0b9811c8fa7210c3e94493859e137c27d82e719d11236246849290031a3c3b8428b8f462004145560b80ea157ab04c0f3096d581e037855eac0b116c25b5603824a00440e65471885a51c2a29c69528a5580635d86c909f13186323865508d93156630853b0a723152630cc590a663182affc67d2ab11f1e41687c6abfb054c2af55fb8f92228aafcc107270957de20487a4abeb19343308252abe70c541db55f18cf6117637b8758889b113422e8662abdf050c07c8509025113ae27584f10dad57b62f684b6abd717b42af55e9877e0f8aaf3c10d0dad579607c811cabc706840e055e183ee075aaefc11b001a028aaeec0fb02f20472aedc0870165576617a819b03a1575e03f80bd014a1eb43da55958236565409355d5877e0f92356c6ad0d6a574e9ca95d1a62a0c9aae7c1fd0381564e9db9592ab9b07fc0df55cb8f6e1f3409355c9a5ea01743e788430252004c1f655c78822172406e9420ab8b133429454d58b5a5352ae1c7010a72169c28652c3a5964b0c2e3920eab8316ac2d68dfcab7f18b49ca55bd81a2033c8fc55bb810602f2adcc0dd01a6424aadbc035007200dc88355b58fd21e8aad9cecb0a0e3ef2ad8d1fd2b5f4a4c2e49290ab5b518c294533d882e4cf2ad5c19b036156a612081beab4f1d4c37a83e508cd28be6f58a2f1bb5569637193b498bb199c3378c5cab4700fc01d846a963712ec58d55a186c2567e337874eab3b08441a3559b8d860d22accc533023212ec272559781d202e2acac7bf0f95564e3488662ab2302340b4558f81c202e2ac6c80705a9562e08c82d4ab131e742e655878db61d32ac2c3612b071b94a3e55818cd2554aabfc7b10f8555f610b834aaaf7109c2235575a5ea55d2abcccfd1c2e06bc63555778dfa1d8aabac8630a8155ce083812eaae31abc31d8568aadf1d943b1862d0d4e4e0aab6c6fd271d55ae3848bacaad3028422348bf8d221c6c45f5567855a2272a5bc4bd0dfa52daab2c3531151558e3438764aac30da4a6f555f8dca1d32a99d533065955761068282aab7062c1db5559841a198aaabc1af05a531c6333866f18e1555625e856aaaa70f4c3035551866e1b5aaa7d3b70cc55536336938fa7064e3c3b1484d90022132aa5c71b0dad55262538429298f1a44a6355478c7e15a2aa2c6950ee1550e042802ea9df1a5ca7755418cde4e0aa9fc5390e5554f637386e519d554ee3438cc8aa5f0e24a9755398db64e0aa4fc6e7293d54de29a850eaa3b0acca8e547f8cda51fa386c5f90e1a2272a9ac2b7068954ce321856caa6308741a3552f842e530aa96c35f2a571b9c3a6552990fa1caa412c8250f82046aa93c133278204241a255258db61b946e555238f5222c29e8d3d10321548603c80750ac1547e36d946caa3b0ab467053218de64c82a8dc66104ad54661598328aa2f053c0985515aa2a34541a88d82aa2b0d7c1ac8ce0aa2701c403a8198aa2354441af835b18e9544668a83611889543e0a8819900e20c7a9efc16502c60cfc9ef550d80e60f8aa85c6370ebd542620b83e2aa0f0f8c27b5505898a13e2a81d3810ad94ba628492e8aa03131ca7b54ff861a502c14754fd80de12daa7dc2b705c953e6199816aa9ef10cc2c054f587421dc2a79c24b0cc553c60a5812ca9df0e343b854ed8f7e1e82a75c06f0ac153a63199382a9cf082419554e589761382a71c3610ab953861d48734a9bf08441a154dd856e1b5aa6dc41303ea5366531849ea9af21b44648762a9ab1bf436d9308a9a7199c3719382a9a30844a6154cf8436533610e93bca99702249a554c9897a52da9f0c42d27c1531e1fe848aa98b52fc2e654c386ce4a72a59c38929114c2698485690c6618eca5954c1a71e1d7aa5bc6e509fe4c242b488c3296d52fe43a88730f324beca5ed383297718b43af54b9a5f615a4a5bc63b0ebd52d61f58610a9671d7c46194b18f324e0aa57c4c709e952b69c7874aa9571a4c30854a98342) (q (ReplayFast.packedGroup 6 0x39042ff8221116a5c64683971b081e05643938605087616642c99707036e340c6748cf52c3215642b087e1022613741de8501029e1f242b78eb7025221ac177870cab9f180cae757218cf61afc1bb875926d6178cb7686d301e60b9432d860304ae094c0e0807100ea1584b2595db03325c6636986bf05ca3be477d8ed51d2605ec1669706addb180433d86bf06ee1d649b5968501e6196c369860300f25c64b76971fae2e094ab76c42100f201cc30183b52e3656a4b76571b9df63be432d86d30d7e09641718ef12bb60b2c76a8e9302f65c1ab8cd36b0842106c20080790c0219ec35f83770eb25a1407986590cb61b4c301843b08d60b940e08253076a3c047828ed31de20eecb0cc221116a18140db961907ad5c5606f80d11d055a1620f93c2a6d719ec35f83770eb25a14079936b2e2a0ed477c53c3a7860f8ab8ac67b06ee1afc3ac80f32d0a4dac32d86d30c065c5412c81fd2e2f0b940e057158da60ddc33d86bf0eb203ccb42936b04820b8cb898785076a5c54787536b8cb61b4c30186bf04ae094c230936b05ca01e40e056858d7e1b443c29717076a0e8c27d86d30cb60ddc1a1867b04a6095c07986bf0eb2180c11082e503820bac03c81e12e1a5a14b8c971b1eb63d8474e84df168e5c761a88d60ae375be40a49711008e5c6c7538e9b0826037c9a7571b859a3dcc39484df1b955c667b38f7d059a3aaab42d6f92e323d9c7d98eab1e823d4c7c8841301be050402382f12d095c666898f611d3a137c67557178f0a03cc77c8f0f0e525c5c6e596b1ad623a4ab8bc6bf0da213eab8acef91a271ca46894cd985ea3362b89d7131d3e0b2c74b5713859a0b3c79157119e6e0b3474c4d079df63be436986bf1de20b8c1658d06ae1f3be477d82cd1d255c362f39604ae173ddc2e48f7cae13116c05957078bfe5b26b648ad2ae0b07bc0f48f1cab6b56d40db5703807200dc79357018826103c7ce53fb83364feab7fd6ff030205dc74856ff9d3e05cc76d40f387661e1407956f5adea1e82b7ec0d501ba398a598d6cf1661577e3df95deadeb1efc09056ed8bfe3bec7268e931e123c040c2844115fa2be657c861b15ed03ce33d83770cb603cc6c6c3b104a529966d48dae81e703cc33d86bf06ee1d6432886590da217fc30181ff14ca179cb76845b2b5203b4b4e96052bb602cc03b84010842008c03e808509f612542cd85b7025e076cb7796f92dea5b0c6c68147168e5bf473e81811cd95bf606796fb8f4a1edc05e56f9806a00e475156ed8cb60ec412b4a6587622992b73ce1d1cb205fc74f4e1d83025bb2532c1ff01e60ddc2ff860304421e1c0ed85ff14ca3c14779860b18352996b7785ff2dd65ba402396e71d4a3a6c3058405168e299470e818d2d815b9e02380dd006a04fc5a3841303024d3c7a45695803a017c0594dab8ca2196424540f38cf61afc1bb87592dce014432d85ff0c02179c20c83ff2c0a096412b803d03fe03ccb4a8dab00f55ba679b96e91d315bde02380431ced5bd676a8efb1d2605ec5a356e78cf60ddc32d85ff0c065b9cb79d36703b55b9e1d896e6addb060c72356e78cf61afc1bb87590cb6088412b96e70baa121cb5396ef26e25bb4b788f0f1d263c2477a8ef31ce6050c01a80df008e2392b78d6e32dd61724b748f7ca6e34dc420996eaaddb2914b7796ed1e1e3a4c7848ef51de639cc0a1803501be2392b76d6ed2dd55bbe0f981e91e655bb606e8a41006a04fca104a4181ba3aacb768147148a1ff452087a4ad4f106cb5356ed81ba0a3c74d56eb9eee3a9cb74c181168d5b9e32886590cb612440708085073a09fc06456e59f8e3c3c78c85c31e113f1e7e38fb30b8a3ef27e3c5c90b8e3f1ab71ceab0b923a9ab70cf0102e63b82b6fcf0902e63b92b6ecea50a123a3a6c6ceab1dd205cc5a340ef80ce03ba6c5cd8f1b1a186c6c556db824e506c29f4b47ad7a2d1ab6cc61b1a19341e3028d06adaf1ecc05f56d58fb25b4e3e48124ada3180cb4656cf8bfe2cb430d8b2aad9b3dac3948fc2ad97387430d8e16900b4ce440256c9959e186c56656c78c0a3c02b62c139024d5b0e02480451d915b0606d934e96172c2c30d8b089b570534b5f4da98bfe36ac30d8da8ad7f1b1c368852b08ee14a2b5ec5ff2d772d0430d8b38ad7317fc30181daad6f3c54b5acfb90b923f0ab59c6430add5ac678084df1e1d5abe0af96ad8b4e12fc2b556ab8c0213b41f256a980ce01c407680f328b55a9e2ff86010a2a0ffa472c2630515238647088e500f55a9622a96a3883a0f8ab50c3e309f55a7e17a8eb687b7017441683daad3b10740768457096d5a6e78a96999cce05fc757560581da5812b4ac15500f60804b4a569785d609fab4ac1ff04a95a4e20c8494ad23194432c968f8096014424a568d83fe0702b45c13f03d25842769cef91de20b3c74944259f5e3f1c2848ed2879719a41e58425088d5a26043939a81df01c407780e928b55a1e2d685a91acd35966b285ab1ad51e9e3d3853ead0b1e8c4099358ad07191c3278282ad0310cc248567f83f6076ab3ec19d037959ee075934aa4bb09a492e55c3897e570ab3cc2bd04360d0a8dbd1b7206205e488156778b1e59daa98c1652a6159de36a86c307c213f2944c7130c214936832924d044a4a22b3ac72d0e621b5ab39c675096a03a423656718d46) (ReplayFast.packedGroup 6 0x7fc16d572f8bb25cba077c64901dd5aa632496a8a8071924a014cf582ea33d2ad4c1fd2b5156f606995bcab73037cadc48a3826e228a44ac73d11295b5e068828d2dae1fe2b92c0852e49575620b95d4ad57107cb5548018e2e2002b25c6792c954dee0ce937aa6df00f49b75645870259149c457df84120e0419348918bf222449d857ddabce02540b857b585765ed2bedc17f2241217e0a1885eafb3208445e874cafaf15b49998766afab18b431a95d282db08040b647978822037c3cb57d381da02e2ae4d5c91fbe000c3e78128afa31a2c352864d09215f3e34c848eaf9b07d4be5c1490f495f2633b86a4af8f05243948544af8b03acbca57c381ca524abe0c6570cc21252bdfc2cf02415ef6076845b2bb55eee323865704a55ee638a852eaf6f02540498662aee303b4bb857b5857200baaf0c19d2bc15ece34584290cea198aa84d60109ee542429557b1a1da5ebe0b1802e888719b421384429bab052c6ea54dd8e8a5372bd6c0e501215eae29d872b0d5e1382bd4d49f055a548ab03c7b30f9202f40068124850b01ccb03427d850a195c13e57a7a53a1bdcbd2c64f0eb15e8e34b838d042e0ed4141578faf1e119abd0c71f0f214bf69cd92fd077e1b5c15e802eaf3f18041f2579d85361d22bcdc0270056134c0b38586af330ed4352579781d25e56043934aaf271b6cb325791841622babc7c67d269611a2bc6c6890c21579609b95e4af174bd4431854299df1ca41678ceeaf13186c18957878442070abc2c60b07e55e0e3618110abcf043caf3578180fe0334052577f8476198abbec44d01655cee09c973aaef70294bbcc43b07cd5dde0249410aeeb17740cc577390860172bb8c45701655c260769708aedf17940cc56d382365b4c3de576d88ae0f8a12dc5e502a61582128c2510c9e096a41fc7cf107e0fb2bb5c7c902515da609497678fa60fc2bb2c17f032e577c3ed57638aea1672a03d6c5280e0652bb0c3bb07d95d7e0bc9752aebb118405956d5adaa0642badc0e901655d662808130aeaf046cbaac7bf0fb60642ba9c08101495d4638c85bd2a895d3e20283eca83304e4a0c8126ae9b131c2c3574b90261f42ba4c7db032d5d1e04280e101655d162638582ae8725944b0807aae83021c46055f7809257dab9fc017003a01eaaefc7ad2bbd586eb0d8120ae7b01bc039855f098a1582b9dc04527a15ce6084971e87830f041f1573780920eeca4d42db85b60702b9ad33d2e671a44309560d827e5832b98c0890116198ab93c5192e4d5cbe210814f0a32156a08ec035032e1f6c3ee87bf0f4a002408e567d83ee59f2b96c0750261165e01a8596ae572b9c566835316795ca61dd860b07dd5c9e0a79572ae4b03849a55723807603a403d447f88ea11fc33155ed884257b21eac40307760fb41ea8833107557c61bc95f0948303ec167811a814f0894053423383ce2902115c22b0c6a08cab90c5d703315c7e0a78519025d1e8e3d18813061907463f781d0ae3701cc03883e52e3300b40e0485f823a217c29f571783da0bcc186533b80e64ceab83c1e3033606d2b81c4c50a961bc427d4fdf907e4bd400283ec817f020c05f48ab91563f7c0bb8feaadf32a7c544838315055bc637b81c081e71e04079436586ca060c0bb8e4aaddb196c3019403016601c407596eb8382094ab74c5b702615a267c885c91f195a16046939aac333ba42e48ee4ab575a54b4454038cb656aa762ce5d1eba3ce476281f5006603540a29402abf75c4c7908f5b05a23a72adac0cf1d0556ae12c95cf04ad4dc636886bf0792137c27d8b0ca6d73a4c0a18f0e9da70b340a0811a9a0f04dc07c812494830bc418649bd85a256aa412c147027e3aaa2cbd2f50f8604721dec0e1010a0322079c0f31a0d0d9676d81751cb103ce1bb865b0cf603cc1b2825903fa095a1b2c67b0cb60ddc079936703c201d403886010d7e1d6441293c3077a062c32882212bb610ec2cb859908b65be42b0836503fa1a94b7596e926e25bc406e8047148204fc9fb436580ea018c32d8e1d270e094a079c67b0d7e0ddc3ac80f306ca017c4de95db0b26513a4dec67b0d7e0ddc9b543658cf61afc1bb80f30cb61b4c3018e4106ca03ac76943658cf60ddc0798e410c021afc3ac882527860ef40c5865b1c3a1d1c03d81352b6a021caed939b0b2e166422d810702ae156428089bd2e020d924ded5db08b60904b8189bd2bf63d6a4ded5db08b606044de84131d4d57ee74f8f731d863ddc0fa840f008a0374afd8796ab6b19ec1bb80f30d7e4dae32d86d30c063b4eb8b82589c3b00f401d8258904b0ef4079867b0d7e0ddc3ac806500da01cc03c84011a0e387439343658da61afc1108241010e0b8c9cd80f71da626f41b28f2105a25c1a1b2c13f2e2620941b24ed38da61afc1718f5b2e265c1a70ece41044238747ad81f5028a5b9c12080872bb63c8c9cd846108b65be4b8981071ee63ddc761860501ba0114ada4e1d9c82060470e89bd8da61afc11082412bb60b8c74b846108b65be474e8ea71d4607b41658605028a03744de95b49c83196c36986030d7e5c7a683c3bd06ee5bfc3934d03a5ea1ca4408831299eb035445ac08101451c9e3c28b46877b03cc33d86bf06ee4dac3ac85e32e42196c36996ed05ca573c12c80eb076a3be474981411da63bc430096851e02)))) (q (q (ReplayFast.packedGroup 6 0x52d638085350976216ca5a850c9ef71b7c25d85350e023dec44e58db86ae560a454c353115163669c09554b1af22dca694c7198e24e0ac6ac6bf26de0b8ac69c2eb050161fe36f8caf198251b4c69987e906f19a441b44398cc210dc21c8e1d005d634e36f8cc1197a51b43368837116d634605b97f90116161ac67c7190dad633657a83d3165522669f18898b19700fcc0358c985ba1b5ac63c5a5271d366e6cd8e1b166a1e6c68058c58b464c72c61c1732269630601e82e8b17f1a5cb2e58bd8b765512b2ec7192cb9554e0ac9318906f0c0c36f88372aa606a417058bb8d0e52b2c5cd859116d61863a6986111614bfe43692feb16f0f4cc1c58b5841a19dc9c2c295270962ce25e86b8b163164c3ac58af913a4ea4aa358a18b4a10a434584a9298e57fc2458d7519320fac9d8868303966282c56c68b315712a435246b98e721ae26b2cd65296d62a63439394b14f1a1c6605893a7b2624c2c35879895261e4c175633ac6622c2c52cb3329a62caac51c7430d1a4d52c50d39f0c19627e40d989e8d731ab435c889d1042627e46296428d5b190435657ffaffe230abecd45f1c5122a6bec88a8a7971a349e554b79ad635e4a5b8d7aafc71a34bf15851883e1582293c675007e00ecc4844d18a52149c36786d109a2133c0289850b13b05940b1939ab09f5edcc27589b99fe559c6a05899971e559c5d35897ac8222dac3bc4a930ed625619c8662a94312a4a50589389a61354c28d8510cc560be33a84a9305d6246254988f885211aac46c41d07d136569c194d30cda3652c45cd7929a635cab69c0f9026e5b4aa3bd477024d40260c2900887f70fec308588986e2537ab1ec7032c79556633d80f32ab1621e20f83e88f2b1e54093588581c60242a4ac4bd292960d625d9834b10712eca9b5881885a11b28e1c173238561fe45b887d301d58fe1e9963eb0fb071ca14472190aa1b9439b85f707a6227439084e0b0f71b3c36897b2b0ef10a4345867509165154aea987708d561e6b92848eb0ef02b405780c8b0eb5cc405b58399162219cc0c84bd116e215445c8847307255eac39c6590dad4bce15986e525e561c620a978ab0df129c2fa470b8dca1cdc25d870ab0db10cc2c252f389764bcac35c7152b8961a6aea848aac5f1b04b17586788261e92c32c1792055618e36186cb0e694bce38792f2b0c34ce443384bd02be6122c2fc17309c96176266931d0bc6593ac2dc04f00a21862c2cc703055a5902224c039006611227b4c2ad1ed1615e07d811ab0ab00d401c84e6b0a70464895470b8bf21c2aa19c02b005a50cac28c219042a00bac27d5e702cd1e563ca87ce90af138442b87aab09b5eec3524f699ed25902c25c4cd0dad61262b786430655603e36f980ea73b1a649ce584782b21612c22d2eb088241c2c21c699091520ae41587d0b08305cc8e5583f903660f62b7863f113960ee0af8c02b00b0834c02938526f6094ac1cc17909cd1c2e385889cb06f1a3c38b8612b06b14d4272566d8e7a21ac437889d1042190419756418dbe59020eac4292cd9069e10a81d5034d60ce01e803b04a160c6013802b02cd54de3809536b05f10a42364171805605c2c16c64d0d49147e33a851eaacf1c0cab3582b814219c4117582985c2609e0fe81bea383446c8e081792091609689b906302fe4842c11c185242160860bd91a4b03f084415b836d069159b62538490aafb085c1a3442facda10bc1a444639c5a186c71a445188a2118c331438f871e55f2c0cc4bd3031607608c9136b037472c903817520b16066213856eb02f5cc405958158302060c7f447978f661e5ab1cd639010e0962c09c0eb0171604620f83e4af4b5e941a453a3804e4e8ac07c7010a6a1caa8e2d1fd223e05cc8e243fb80a20fec017580d81da5e52c05c69904fd526632b865b0cc25262c04c095010e11b2c03d2ad2256137c952580584ae5d1c13e5803897a15ba9c2c2572e8e5572163c2c7270a14bac00c2bd2fc20d2abffc73b097a226abfed66d085e0d2abfdc6750d1610a4a2a848b2e4a575423554a1885219d4a2a972508d950dea1b84bf0b5a528446157f9810e02dabfbc2b7265606fc0ff82e4a8771a24352943b28515fd61c08ba0afe71a4c3094d8f8c7a4e5262ccb0f1b1e028462c57f188664f7abf7c4d3086e1602bf6c42d2731540e213950329a55fae33b97e98422094abf3d7e12c3d5f96346820d052a19dc13f82eb04a55f8e10686770cc54f1633b843327895f86012802902d1521e2139486afbb02841ad9030ac9302dc0449648a95b52b49ca562dac5a4f8cab2411d827e04729b8c53126e1564e2ff9592ab930114ae453df8e8a4f7a448c73911215f3632e97dcaa131314a84573788065cda9c5c21d271539063248e409fbf01247ef561d82825872ad3c6792b4d571e0a395c6878b01441e256458e125912bc9c4152f99539637294e4a83303fca0c571782725c5ab43c6fd2f253596b438d64addb1924b7655ad80d256b2b08c1392c2159362b8964c8d5b18dc356548f8b4e523a9b1c4bd26c552563749494a8b71924a2d57df85665f7abe3c4152f8d5efe0a097be9bab01346ea4a4182822902bd3c0d32b75029e06b80a6ae53103cb94579b886e5e6a4dec1e3137956ae01d95aaac1f04fcb0755d7819a575a085c1ed02150dbe1b797a685b7) (ReplayFast.packedGroup 6 0x22dc6cd98a51b2a04646ef8ead27f9387e43e8b8f060e603c5f44e038e06045c7008e031bfa2c8c2fb94d3116e22c498a92fb19e63e3ca978cb69497045c36f8e1f1c52292c70d8b350bee199c9c188b7262a3404a688367056e4a74b3c9531068a195c30d81632fee388435d83faa62b1cdc183835f30b1387e70f84d73189387e39c871f0f221c0c08b86df0cea10b470f834d06ce0eac7c88c831f1e231446187990e9a386467f85f7060e61627c8c745042e1a34a30827f2796180c2ff86d303b60d2c035989c9c3f10b433a87390e06045c98a933f19060e147c788c5118620243cc98a519f6386467f861b060e0ab470f82fd0e3661f267dd52d197b534c67d4c839506330465e8c831f2217dc183835f31714cfe3a294b30da64f2a98ac11709ae534415b8345263a3e562ba97fa9f233304a698cbc9f1f0e14c544d9b99fe51b46734d75899a552a6b7c42d0b2662c436085808d5b0c1c1c082b30dfa1cf4c4f86ad30b1359e1aa97de822f045c6044d3d85266012696c381056616042c385a502b24c543b14ab7900e202416a82fd02322cb40e58ab6997f0824b224caf9b3631ba632c71f09ae15642fb8f8f0a6a376a56dc02902cd045e3c281168e1713342db99032631045e08b8bbd18121df438549ef916e22c444e88672a8d27b63818535301e0bcc287470b974e1c2c36f8703070238a47018adb097a0acc39e88b711622274433863f31c2600a385c9ef0e161df469f470b93de27b43858c0c980f617c440470b97d212ec63288b710b621f4385980f180e0bcc40085a52a6d319636f98dd152527be5d389ed070238a46f083810dbe27bc56dd8dd166927be25d838105661c0c39e86df116e22742fb8e1a93db27b4c5f877d1a7e0dfc65f49ed974e0e0460747ab821204ca358c4cd0b1227bc9ba4117822e1ac436f87ab0efa27b469f8b2f1c460d649798ddc93db1334c5f965d0b7219542c481591a7e388c15998df11624ce4194889506b22ada3d5c7ab0dbe27b46a08adb1a8634f49d998dc93db30344f68c0e93df10b42d149ed85661c0c36f89ed06b263b4c6e49ed8f562cb49d889ed11851eae4f78c0d100216e436f8c6515b61eac45b98dc98cb2a4c1ac92f317d127be2ff873d0e861b7c38f84d70f2227bc6a08b331c521c0c1598c650ab2377c25d8f950d7223141aa8433272a31b4bf198a698cb135cc6285b7298d27be38f87910dbe135c195855913de2b6c6968d4306b2637425d85350e024cfc45b88b110aa4bec99c98f331d127be19589ef166a37841ac92f293df0accc6d87030e3e135c19585590bfe1d0c36f8d670b464b5c63289ef0a6a1a1c6b78cae9acf0accc6d8703065617fc36f8c6513de628c31b868731fa12ec657432b8dbe359c56d8d4306b2637437e88b125f64ce49ca863d2aa60caa6b3c6df0e06303c26b8d67318927be9ca89ef118618d4a584d678d1217fc3a1851f040a27bc316938f0b4a531a4f7d3952c8a230c1ac89ed8f32629208bc6df1aea5acc6b38d790dbe045c3be88010d1e1c5cc6f85a528a1045e35884d70e3e5acc2ac8ae51ace14d496b85a3085a10ec7c884bb1a3a1c0c4f789ed0e861b7c3c88d7b0d12622c33a8663116e22c442a887d25f612a427284e1301e4e5496881170792103c184868729b211ac64c80cb01124042b59cd1d0d621b7c38f96b31aeb35d4c1c877d1aed60e66bc8d7b276a199c6b956b3ad6616e440056b389ae1e446bd988b11624bec44685a5263a531c2d1563dac7a599aa5bc73731f552861ae94ac9f2f03449a74f958dbe6412632c71f09ae156436f8c5b321231926b7c4332fc531966378c5b097663f23d5c8010d1e1c5c2dc87ab1a591ac66b786df09ae16747c986b118ca12f4c308703113a206c43588b71f2a35946bc98fd31be1df46bd4d6582be35927cacb3331fa637c3be8b349acb5acc1974c658d62135c2ce8e011ad62c8c69b98db06b2319495b8373075233cc18392a28d63135c2ce8f951f2e1b7c38f86b1321661841598d7915ca641c3c894b71af63594a508d590cda51b4c1c83d31ae552862d298a12941641e3be9906b0c3350456d98611a39642e6b582b31a6d642629a8f8eb1b708241ab98db27c60c9ac83c2b31aed641625d85351f1e227298ad315065d640e38d83fd2c9e6406afc852eb1ff18f419753858d1a4d549c258fd8e6e226c44e88c3116e56fa385c87d0e160bb4c0758fba62e58f445858af8e761d7c46298af11855fee25497faaeb7021cbad58f9875a3c32c3cc68b095261e4aea8466b16319e4c584805855e08240d7832d100a0b62c7bc1af06b6440aae9c3830d0e082cae958f5af6e059a9fec6df097614d43d493fca6674ccc2b55583913a21ac2b448998cc20a0a422c3571132560a392c4bd02321b7c157815f06a21c942b786430c7e211419658f3b0be0c9490b83ad256963c632b8256b1df19dc12a55bfab7e4e0ac76c8b125f64ce4b2158eba7061d343378c4306be2aa2c74d3950c7a0caac73c67704ad6396341860c9acb35946bd537f86ae0824337937eb1c716b45f4586186b26182c70c15f166953a69d4879929d2600ac0ec35f30395146a5a88b690df51443a647ab8b4a52d2392c2af0dbe21ac437886d10aa201c41084e505aa0cb439286410f55637e6bb874d06b22cbac6ec3590e99)) (q (ReplayFast.packedGroup 6 0x306a2d7c34d0dbe321c1c08703056616bc3c3878f3166383a643c70318b5320e190837a98eb1c0c15995d30d5a321a121c2090486359a2d7c6df069a0e0438182b30f1e1e1c35c84bb18b616bc6f94c638412318a2d7c703069a1b7c62d87870f1e16bc641837318ea0824b22868330ba38d2641c703069a1b7c68a8c5b85660e04bea874b18b6320a58dcb1b179d37761a88c869b371c6cbf9479f80e201bc18f42438f3e60aa11ac2350486198a6c7cd8f065d3656344861490af17dc1e988569aeb12e45e74d738f1e309268acd150d5a0d445a44d6b8d0e5e426b2c8bf16f935662da95488bfb22fc5e042b58bfa0ad43d44cfb8c2e0fac2884cf38b5e6172673c117174d32f6461879929d20c943a64c83afaa52b2637c4bd179d316e458863d26724e2257ac42930f12adeb36983f1ac91ad62bf93de86571b7c64141178656045c35a8ab707161e147124ab78d6a045c55b877507212ade1958117071a303a51ec6992ab11ad608b832b156e1ad41c58e248d6b045c35a838d165e303436f811706fa28f445893391aee0acc1ac832704162de255bc77d0d6928f6c6e988a8d6b0cac60745678bfe35d2195cc090f0a0caa198c75b2f410cae38f875b0f22045c198838906561b7c67d8e2086630cc4606832b0e06045c1be86df0ace22c497d9339147a0cac35a4a3d964635acc858c6e8d6b045c1be87030dbe159c45892fb272a18f444685a52672135c2d18bbd05660cbc21998468acf51b43a68af506b23562195c703022e0df436f832b147a0e246f08159181a159c1b482110d6928f619583318e06045c36f8c0d097a0df45e782b317790cae6068c5b1bfa045c19583890e8a28f41a6836706620da455b8caf8bfe1a2428f4a3d885a316c08b832b0cea1c0c6578f8f11861e6434584a9197a568c369865b147a5fc41a44cbd8dbe5fb4aa08b5c995f0cac08b838916f1316e08b832b0712303467d94d29657230c3cc94d286570cac3ad8391022d0cae6578bf7181a1d6c381811706fa1b7c6b982b331b62cac2ff832b3146316c55484bb19792cae1598b2b1c2a0d64bea93b4997b0d6435c4caf822e1c0c1be86df177a2a4c60682b306b2199ca56863d0ea131be1ac96428d6b1d141a486d32f65159e25e8e1f29922f3c2b38b5d0d6a4efc5bc47518ea20c9a5e7d8fd0c5e18dcb1993829497201c1694117822e2e9a176c6df3069045e1768775022e1df4711411785da2f3c40081170efa1cdc525836906ce0d3436f98eb116e33f440386df060e0ab4c2c82d50bf204645964bcf822e292c1768775197a135c2ce85a50e6e0da41b3834d0dbe0ea4c7588b71162219c6378cf3097a2f3c2b44c6f8e060c1c7b44a4b822e0bb43ba870309ae292cab094d1055631bc6578e0119fe1cec2ce8b3302323ab49fe97511bbd32be17681171496558436595450b4a31bc08b82ed1496558415f932d02d202543b68c6f022e0bb452595610efa4cb40ac86d327321b7c6ca88b110ce55546ff4c6f822e292cab086cb317a0bb2525cce718de32bc52586df31d622dc43e8d9b060e33f2673d75105d9292e08b82b7068a0564b3c8ce714965fda6cdd80f1bb9339e1768117253a195cb3c8cbd0ee21aecbfb4cbd8b760bb2657c77d05d918fe31f8867300531be17687751819292e08b929d0cae0bb43ba86bb0efa1dc42d286df1c4637fcc6c8c7085db292c1764bcf8c7e6262525c78518110c561d8982885db292c25e873b0ac61c0c08b86df09ae2f3c7148cbd0b3a2cd465794d106ce31bcb3c83612b0a4adc7c088b7113a0bb417b929f24d60c540eb4cc18bee548ca694cbd979e045ca978cae99070c1c156835f2b152f3e5258f95179e158c26b859d097a1cec38186df1982320c1c28f8f1f26231446195670f3232f2660ccff198238641568f8f0bee5ffa629c7452f652f3e5258117042e3e54bd0829b0d1a4c54141827f2e8e0bac44f93330ac6135c2ce8117042e0ea41d68c5302b20d2c1558bcf19fe2ccc183981a98a712f436f8d9b1162219cc0c856f1b32314c673863f296d4cce2b18117279a52cc04682bf02d14c56525856309ae167408b821705361a342938283262a0da4b92982ea62b085c346829b28c219d4a5993e9267d2f3e25e86df1b2a22dc6028721179d3e565258703022e1b7ca978367056e0d140ac8de1897a158c6f08e1f28be4ccc3b14f9187ee0f1a70fd4e916f2230c7c74e03857e058c1a24de1870a2de2680c151033133ee38188b125f63e3c5bc4ab78e061b7c5bc83851f1e2314461879931d633fc18382ad156d32be36f8e29166a340418382ad2a5a04641af8ca3ab1a22da632c5610a55292e38f87910e06045c36f84d71c06292c2ac8caf18ca38a470d8de1166a1cdc2fb8667097614d49c197a9116e340443e889d29a20d9cc0782ed18de0d8495a4c6599461ce438186df19060e147c78c65118a230c3cc98a519f6377c25d989a99471c0c08b86df06ce387c71088b125f63e3cc3f8ca29c4336546064e1f89ae045c1b394d1056e0d1494e86610c9e3e54c3c4caf94961c7c3c881172a5e0a6c7c88e1f195e0da4bf24e1f822e0a6c7c8952f1c420ea46cd8e1f116d366e26b85a30dbe366cc52830730a53e4633a842d1f21388639c8117042e1a34a9787030e8a1b7c26b94b305561b4c28f85a31c3e) (q (ReplayFast.packedGroup 6 0x2acc55a8f8f1ad6231446188c9020a20243cc879d1b32534c47e8b2502c216a4a3f84c11492072255acab515922ae2559c67d0acb1a34106825708b61a9221ccc4106b21b6c1c08703056610e4336856528da4e3c5e788b10b4a12e497d9339272a18f419781590b062a4221ccc4106b21b6c1c087030566382c21c8ab315e22f3c25d931d15e52ace705842d06622b1462083590db6061c1c08703056623c4559820b1aea34b2559cab9179e12e42c08667318d23c6150867d041a094c0dd8cf8866333b42e086ad066110e662083591c3223bc4788afb1c16131c56281870e060c8457b85f70cce10e46418ab2887319dc15086f9098e083469e979b073a10e415d82e49c33382c2638ac518820d6436d81870e0619f421694711a5a1694102863504164bc4463887f1c320a8412981a9037633e43038ab899f319f41508253314633e41ce8e409c331d0c59c8abb2d7a186c9aa8693183538563338af69c1731041ac8e0b1521181e37c8a470c0d382e62083590db633b41c087031b7e199c54a4a498e5217342e580dd08262922700cb2716722b263338dbe958b31041a983590db633b41c0870305662b147008ac9085a2f3c25c8d2d0b0218d4c634e0198820d4c1ac86db07021c0c6df8667159937f6a5f85ca9bc3229c452879925f656fa6efc4970b95375e9ca815931fd371e345954e99073e3c64188c69b7f16a49c74d99808e01141804d8fae8e1242676cd8f19da31041ac8a988873094c12b81b9005e10e404385869b1f33b43c78c4106b22a4a67cc20d0cee1d0c63493850bfe4d22676cced19f119162fb86690c8933e63568c2499db1ab43c78c0c8acb4e3ca368bcf0aca22c497d93391b1d321e1c087030d021a249ca88c30f32534c30d8dc69907082c32284231a5920766e68b0d06b2310240dc3571881191639e8687041619123caca4b103506ce46193131ace2314404880707021c0c15983070dc20d4440e82d505fa0bfcae981b305a51ab63c286ad1531072638182fd05fe1cac0e4813d0f291ab635687870f0a0e0438182b310323022356c6ad18c71e145fe46b98cd21ae2524c30b06124f4240cc15f0b5220645244ab782be2ada465c539260d1ab60c387030f0a1ab4263859125f2193433d8d2d04122d8a356c7850d5a2f7a40ec3810e060acc18386e106a21cac43e989e8d7308246b383550142591440e863b108e1fd42238605261d1ab63c2878719ce14ec36f81870e061ae435686f731622d8c2198a3d18c6232c4624c639f1e2dfa356cc630d5a2e5235ccce7030e1ae437b98b119060d5454c4c838a761b7c0c383810e060accc4f88cb90fa1cac5e887d1906e304a35cc6df07021c0c15987d12fbe1ab435c88210976232c6764a3d8e7e28f2631cb9506a22a6255bc73d0dbe12f455b4c45883e13f261ed4810ecd2926197863d0c865f5a523c3c909f91f5e3e88c4506a22ab23e8c34f06aa2b42281c20d04a5061e2818187069a310461e8c86830f0d341c082b30e06061cc4f887d1012201cae983070dc20b5416982ff05fa1cac0f481b38a7206cc3e888a28b5f1a64aae41b3833606ca281c34d030e31042e08c3d2fbe208446592f128be16bc61e8187069a310410496450d065f7c41088cb25e216ac2d2843317c6131c121c58917e6640c60f4187987a0d343818c630a0631046418cff069a1d6c1b98c6d16665f7c41088cb25e25f64bef882111964bc42d282092c8a207c3eb881d0fea211c31d8a49148e0acc1c097d52ba6131c21994710b1236640ac824301424c3c0c48187088a111c0f5813f19e3036c205948299070d346208503187a320c643cb6706e62e62641c34d2fbe208446592f10b4a0824b22868318c61fcc6208c3d190616b464384c50a8e593c3c78e34990f1e3c6f94c83869a310461e878f1c1d31a6106868d052a09fa631cc3d0b5e0d346208dbf0f1e3732620c7030db6316a281c6e10a051fa62d493ea839f13142a3964e83671fbc3f481cf0c3606ca61ec34d0b5e0ddc1ba8c3d0dc231a464184c718c530f61ba8377069a0e041598703313e21f440386b9097230f462086f519060c1c16985030e5614c427c84fb0b320f243c28c8719e2230c989951918ce057c5564cf1a5e216a46334c878e060acc1c097d504125f7c0d79645103a2ce46ce863b108e55a2641c7870f0a3114bef8821119633f467b85a925e131061ba85af188231a63c28cea987b0d34381838105661ae425c989f10fa30f42c886f518c60c1c9e4872a98c716441ba83770e06318c1048b5498c710cc6964c3d869a1c0c1c082b30d7212e41ba83770b5e310461e843304121d5c6964c4186ee0d341c082b30e06627c40385af060e0b4c3c28c57035e370a281c34d0e060e0415986b9313e21f440488070b5e0c1c16a872b05fe03e409b84150a065b6a61fc15f307916be38f875b187e16bc3c88c3f0b5e1c0c36f834d07020acc35c84bb097a12e464384d718820dcc63a85a318c631a46eb8209117e59143418e0a98c710cc98e8c631a5931d6345867509520eac3524c41987e16bc38186df069a0e0415986b9097612f43568c8709ae31d467c8cf10d1a0a6c64197c90952631261fc7030dbe0d341c082b30d7212ec25e86ad06ee0dd43c28ced11864c4ca8c97df02b230fc98c8c4099db4ec46768d15917e) (ReplayFast.packedGroup 6 0x1c0c159873d0f0a37ec6608dea91e3181c29d88598f1e339a303c6070976292231fc59308bb19e422e46078dbe058438182b30e7a18fc44e8607116e2ad231fc5f702c238ba303c1611c7a18fc08b853b0e061cf4159816110b2181c717485985661b7c39e8703113623c431f81170a761b7c38188a70e560c1c0b08d170dee0dd4c5888a710b2058438182b31c222d2c2d389ed156d23c626081611be918fe26081610c7e1ab625d8bf48c7f1b7c0b0870305661cf431f88f10d5a22dc458885510fa227499c9855149214d4c0784e106160c242078af10c8217042f385e30bd63ec448c8f0c95e31904c2a85c11f8217b42f88fb71e26246606e8ac512325042562c359180d18fe31f86df02c21c0c159873d087616344788cc1149214d455a88b710aa21f444e985509c2603c2fd8fc1081e0f5c18583090bda17c44198fb71e26037453087a0956b63745a54a49898205845fa48f182c21e1c71e488180920114288463f91e21b7c3818161098218fc39e82b31982381c36f870302c2130431f873d0566292231fc4bd09763762260c4c10efa220431f84c10b721c6436f94ef156a0d64c6e88b126721ae45bf4ab58c7e1c2cb5d48fd86fe2dfa440c4c10efa22fc23187750981206e3bf8ce6898323f43c78ab50c7e135cc6288fd0f1e045c29d881b156a18fc36f84d702c219d4562835931ba22c445d93390f3a1ae426086b9170a2da414d868d04121a94440849702b2172c2d286b089832e1460c84c10c363082562cab502c230b255ac78511f920be03994ea88bb0dd422e481b82c22a7a31fc63f10361b7c4178ac515e22ad46004af1871a5d42564d3e30d712b163ba881a956b0d64c6e88b126721ae45bb482f952218fe40d877d10361b7c38182b3105e18fc559c775184920be38186df097a0acc39e882f10361dd454e481b82c2300c36f81610e060acc39e84bd10362926660863f167d206e47e8785103526861bf8c8891fb058461348f182c21e1c616463f82be12f439e98dd116e22c431f889c915f0424096482f9982304a40ec5f71c65206e0b088bf103338ec30d8e328d730acca1846ada8da368a322c5b530dd181e36f88571b45159607c9594889336cc2d48dbc866320bc197c64d25f10bfe71185a91c1d06ce14a86a4830f1f04af241618d5a33b42e08105030e06cc0b042438d16123a0c3c187020a1ab40d992f10b4a30941218a9d16ce1ae417f8bd484871ab408281b325e230942d2818704860bfea3897fa84871ab4082838103664ec467692f10b5617042d282430b464c746f44243898e10cc12141b38d5a230c9898187020a2d9c6b38a9c830f041467686ad07021c0c1598187153a206460041878366041467686ad07021c0c0c3939525e23e3ca0485ab117e32d20c3c1870e7a0acc46286450dba1c0c2fb889d09721124216867d11921e7446193130366041467686ad0702186c31386250aca0cc4150832f02b216242d282ff0d0e574c0bb85cf263e125c64386a485ff2684665868905fd0cbe3a18381056635ac1978ccb040a32ba2b2c6450c36061c39e82b3118a1b7438185f7113a23243ce887d0366041467685c10d5a2c4455e8b49168614ec25d8d6b05421a243958b1f02b21ac42d28564830f1cf415988c50c8a1b7438185f7113a12e4224842d0cfa230c98988c710fe06cc08286ad030e0e049d3858f02b234b46b58329040a18d455e83511732333c15082530352181a224c8c50e060acc39e86450bee1b7444e84b90891191608286ad182d1126356810517aa191438186ad19da041460b86250c4e1cf415988c50bee1b7444e83310cee0a844619313118e211c0c383810cd210cc34597c9092e12c422482ff0b4a16240ac95db065e081412b42ffaf92125c38188c510123664464879d0aca173c2e582ff031a063c29c810128ed19163568ced020a06cc464879d182e186c19882a1118e2af45a18aff1ad61914344815908465f242c484970b4a16dc2e58539163d10e645f8bea8367041467685c10d5a06cc0b082b30e060e043568ced020a06cc149881b0cfa10e434698aa90370acc3818381118a2024464879d0d5a33b408281b3052608342e08187087219dc34682572e8e517c14081c705fa15963948ddf2f9110e67078819169106ce10681050d5a0e043a181b32762309433b939d0bfe307a0d9c187020a1ab40d984390982159426088f108c51596684861b1a1d13063a185ff0d264d5221cc4390cee0cc221cc7430526083408286ad030e095c12984c1041a10e2260d7470d1a1a9414080ed269202cc2ff973088731d0c716861b183617fc9ce41b38dc20c1c0828ced0d5a0e0438182b3118a202443e82fd0e56071c0f4853903662c7c59e8d9b0c362d0a0e4c74327390586a2f92f0820b206c0828c4106b22a02082cc4106b21b6c1c08703056604140b081c90cda38520e4c4330ac9058615983810e061b6c21c8bcf0972041421685650c5a18d445781590b121694333858f1bc231041ac8ced030e1d6c19081c905421304584853b0e560c0c0b04565979e12e49c793830b4a22c42c492fb2672375a260c67d054215920e4c70307021b6c62083590d5a0acc40e8b1b1672199c9da8d1482c30e44aad931e820b0acc1c087030db610e45e78de118820d6467685c10d5a061c2cf8e010542))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7445b887d0dfa2e84494892d0a7609ac3954629820a1fdc31494d311624bec411881515ba32f43fb862910461bcc36c81050cce0d649ee8b8129a622c44338ca517fe17043b086f70df21afc35e85a50b562fc44fa931c994b057c65248238fee18a408294d311624bec3798d1f2a5e208a68fc6f3178932f63798a9a902b4bc440a4ca58b5221da411c82317012ace333962a8c532acc3144c9d844a4a1262dc35718b5324e94390b504c649aa56ec6f315ba302a5eec16b2bb6084412b4b258b12175c2c34af799260e0464e4ae781d6576a56ec78f0ec12ae63848bae95671df43b04a03b0ee5fea4fac4330b465f8cbfd44e7897a0f4c2734871a872490a411d3bb175d20563798bae8fef1bdc3798c2887af1bdc37c86c10b460f5a3b0c6f3184518a63798c2a8ba304fcbab443987f21842082c1050de63052185c70918b509b6346851e820b1be45ee89f5020909ae0fa853b0b96104c3d1410596f6382c786830b19ce1a1c37e8439272a230c3cc962b0cca18d4aaf86d92a8223243ce88c510aa231c3fb853b1bc21cac0fa810505861aec136811715662ce4a1d9429092e071c2e8826b028a036ca7f426d8db23da40fa82c30d76304ca1d9429092e071c2e8826b04da051406d828f00861fec9a78823081e0d8c0c084e888733c34343830b19ce14ec70586fd020a182416186d9070a10e4700875f297e23142e5887d0e5607d420981450c520c34438881488730c2c6738f0d0b5610e4082430b93ea2dec18588b125f63c349dd8ba88b6310cc2c4430b9c161b642d8830b069a1d322d8ce0b16be561454a430b93ea3c3437e8e0b0db20c2c2d88761156638523b0cae715722c943438383197a31ba2d8ce0b0db25344c0f837d02b24e0c3169395118653a43c78e048617382ca4e81050db20c2ca68981f0b62280c50093830cca1d843448d9c8b630c2c08286bf2fda1a24609430b9c163c344fa949d06161b042d8430b9ab62bdc1858ca493eb54bc70749f1885a16223b0c33f27be58e40dc93a48dff60649c0949c8d0b0fac42d851086171a1c105838306b21d8455941059c6a04147058f131afa3c4c71a81051c161b64709878f19ce14ec1858dcb1c161a1437f8d1f07064e54461879915662b72185c6850dfe045c0e58dcb13e227d41c293bb1bc2188c31093b5118e1cac31a866f0fee0c2a709cf131c250c2e185826d1f2e09aa789cc1318221e3c673853b1c16041478686870dfa1b64789837d272a37849da88c7118a1cac31a866f0fee215431186211752072c185826d04d6010c068934f1ed300d401c84e89e27382c36c94d117520e149da866f16bd3c3671a8c189afb38ac6be86fd0d0e0e0c9ca88c30f322acc59b4cbd997a4e523d1c5cd0b96051406e87a298e31b6435d838b29861df4a68865718e21dc445d85a52b1138d63be8c129c430e2ca6186570ee1387e1b383449c2b1e3c6bf4e0f977e045c5d445b18b624f82082cb7b1c1e041470a4e198d1a0a6c3524e15aa5e372a082ce0b2a5e2efc0828ba89c1f383ca97877d1c2735fc08b8d449c1f1df46624e0b8dee305a6e5cd47022e36026e2cdc31b96186c6e24e018dca14ec37e94c49bf71a542454deb891637a620d83fe9bbf0a84c734dd783e6520a6d9c66d0d5e1a9ca3493ea9b371c1c9844d99835e0b626bac3772c8d35aea60951e9acf16a4a644d2d804a00a40b74d0f8d221aec35e861326be09be0fc81a304de075a684c7110ee133e60f193fa8fdb1f343f6960299db0914be24ccb826204b438a8108996b107c01f804b01ca05b2657c3710c5d321e21484a908cd320e05b97f9043a0d22620c73b28e612fca4b4c078d3a5cc258dc3f90e39292e98b835d035e292c45b4b09842e4f5a57fd41319e92bc607c8596958b1b4cc6a4ab58e8a4f2a559c6e531b929260bf982293db086cc00451f8e86147a48cc5a928fd23c603095ac839f16d40e745678e86159a443c6e92b01214638298e4906b19d4c48481d8e7e556216dc1a105b511c6023847089270c0c24948198dce5ea239ec05125f9140e14985028d5b186c3088e368c5f19ec97c45fb827e165a2fcc61b1c5d16ce1bf8b84898316cc9f042b5869e31ea08bc2b50efa045c25d84c117dd0f5e2dd94f68613068c0ef41178dbe1c0c39e82b3103233043a382b50982135c38f86ad022e156429d881d0bf218bc2fd8fc12706168c45b843b10aa21f4270872b081e0c241eb883510a218a240ec6df0e7a330444e88b731ba1df459c4819856a1df455982b48d5b1dfc15a46418b4a53ba303c61b1a090ad626081610d5a1b7c0b0870305661cf440c88f10c0e330440e88b71162215443e889d0e1a4ce415a985509ca138439586410bf6103c1848629110e2cfc530835902260cb40ae8792903b51b4c6e8b008c0f181c48c8a491039246626081610f0a37ea40ec1610dbe1c0c39e8535056620646d288571c65206626086df09ae0584381871f05661cf4478891910322ad42ac881d31ba0d6445b88b11ef6215444e93390c822b14c7c481d8dbe330459f481994922464478860702c21c0c1598ab5022e20745a886750dbe1cf444e87a910d6214c27083c913da384c3a1842d095211ac40c8ab78bfe1a243529731054259ea55ac78f0c0d29263c2860693db169c0af95549233181c26086df02c2) (ReplayFast.packedGroup 6 0x189c31284bd293a34ac45b885530aa040c45f8a2884f7189c30d86250586367c5378a6d1b92040e1e984bd0cce527437f88b9116e62dc42388550e42110cabd84e709c2040c06c814328cd08b608981050c2e18a430d826b0dee1be41168d9f1c1a37243c78add192e63146f8422d8f1e08b437c826b17c908b608987610c5204141e98add0df21aec34486112baa1bcc37b85a325c622fc2ac411384f6041430b86290c3609ac37c86bb10b2044c60d8dcf1c22389455988b710b61a4435688bf07d6570c6fa41138c52144442c827b020a185c30d826b0df208b46db8e0d022e35c4a978cbb022622fc6ec422d820a185c314861b04d61be435d822d1b923704344861107d6534c45b885b2b8622fc6d8422d8c52041430b86670c3609ac36c8add097a58ac45c88b70fea215427083c90c0a19d435f86bd0d1612a4bd988350d4a081404c8237050e343c1168c728a230414314861b04d6353437c86bb0d121844aea86bd0a2121663c7885904d618a437c8dcf156e334430b811316e322fc6fa4ab7aa5e1a1242cc1050c52186c135878f1c6d09ee08286290c3609ac13d8c208d0b354408b8d8484f709ac13d8c268c2f09ac37b8c2c8a2319d42548ab710690bb61d882e082271cdc12e84bb0c521c0429a826b020a1b6435d885929a6330445b885b10fa603c18182ed02260d9c17095e10c2e50a41f58d5105de1442089c26b0c52041416186bb0d0a044a176c26b15de0d9c39b84bb0c521c0429a810505861b6435d94d3198222dc42a885b10fa0bb4c0780fd0c4e0c0c170961d05de578467d411389761c0429a94d3116e215442d887d05da603c0a081131b0a2e84344880b0c221f241f581250a211a1639b84bb0c521c0429a826b020a1b6435d8d850d12534c6608611116e0bbc3424859820a09ac31486bb022e216469d826b04f6354242cd4d3116e1a44a5a8d510b4e21623b0c6f917961d843148bb5022e2e7a546c77d17591d8637b876104d636943be8da08ec309ac5eb8a8d07161d82571c51107d6528a546c6f917951d8608286290d761a3c40085a529a622dca5a9751179909ee2548ae284d709ac6be8cf30ec2169431481050dee1b0413d81610e162e8c2d58d731bc109ee082826b04f635f467987610c521bdc36086bb1abe2dc4a978b9d0e162a326afc37d0b4a0e14495892f173a0d9c99894c31c0659e432b8439005d2dc61358d7d19e61d842d28629020a1bdc3608d5f16e24f8467385ab1b3b1c2c5ba4d5f8c1235cc496427b84f622fc6be427b9afa33cc13585a50df21afc35e86bb1b3a357c5e6842d0d222fbc30997fb140609eca2a4d5f8dee36745f987610c521bf4a4e88b125f64e543438d5e9b3b33cc3b0826b0b4a18a408286f70d8216ac67393e11ae61e3c5e84d738b56339c29a8c971ae52a362d28161070a367454685350b56325c67393e116e254bc5da4de1973e4f846734dcb8c362eaa6cecbb102c20e144944d7d8dee35f46ad8c1e9afb18a40828d5b175605845e0952f16562df26adc6290c360412695c535192d33ce3b0826b0c52041467985a90b5a339c69394d311624bec31481051ab60974a978d5f117e34ac0b08d638c362f026afcba302c22a326adcd5b117e2e8c9dd8b749ab718a40828d2b2776186c5be4d2b8f1e2eb2693c629020a1bdc5f988bf0c36307a68fca031c1133ce37b8c01174a04146798b2b16ed33cea978bbb0c5205845d24c9787a65274a5394e4976f22fc64b4ba18c4e0c325b9d41f29391d863b08bb7020a1be45d08b7316572cac9dd4bb78c521be45db816117412ede37c952f176d32f66af81611a4d08be06f80d9045d2b8e33a86bf0d761a24a14851f04de1a92570c86729712b7629d8ce695b3109ca1b49f5828e0374a11426b93ea09ac37b8c2484d704141358b2b27b51fde658952f1ad109ae08298d7020a2cac13543fd870a2a1a135c3fd0c521bf413586bb0ebe1a0434387f7296a22fc546cbb92a5e2dd23fbcbc12a5e2df21fbc3f7091509ae31481610dee2ec43fb862902c209ac1fe8ce70dfa041435d86672992510cb4388b70d021a0c5d28bab296a33cc5d149f58c520ff4135885892b7058457047f78fee18a437b881582c22ec23fbc62904d60ff467383590f1e2a621fec6f9020a18a437e87f707fa20541ac81610df22b621fec3fd0df235841fe826b0df21e3c6af482386c20d5c5714815a88622c497d97f50ec51fde37b86f90c520ff46b181611a550ff61fe87618dee1be45f143fd8c521bf408286f929a622c497d875f0d0e27d2135c6290dfa0ff413581050dee1be446288c311921e643ce882315662052135c3fd0ec218a437e86f70ebe18b434387f7125209acb1543fd8ec218a437e86f70df21b641fe93db0ebe1d8c9dd862d1252256c5db89f5aa5e2dca4adc53b2c5622dc42d887d0e560bccc41892d2a5e255e2fe8bb8925b35945ba4929978e54bc5c143fd8c52041437b86f90d76231446187991046186c5598c25183e1a24a5a861107fa2fca411d4d317c51fde37c8ba08ec318a437e81610fee231446188c90f321e7408286f9102a199c3b0481590fa18a408286f70df20b0c36c8be312ae256c29d872b0c4a189c3d147f78c52058437b8bb10c521bf40b0875f0c5a1be41358761ac5658c4546426b8c521be416186d91176)) (q (ReplayFast.packedGroup 6 0x123a0dccd0f178606e413d8c27184a1e1c0ea427b8b4a309413d871b0e2a206640c8c1a84f74c640b1894b02ca253c9cd84cd0e8609ec61188bf19f509ee377827b0dad0db602680510a5d09ee163805104f506e60dc8d0f178613342d2931906da640c60d436d984e253c98c81651296058c9cd8a99099a16945d6827b06da206243cc8c30f32347a40ccd5f18250db638a8d1f116e22c440392fb27624eec1be8b7f2a5e2e54373835f055a22b4ab08bdf16c6304c08c8d9884f70af499782c68373343c61381b903ab2fbc2d58c088373343c5e18c270866252c4a787430b4a356c3f9816302ca4e6c5f78819056e06e4bf785810d9209ec253887903aa0db4698487988d23184c3441d5894e5894bca81d5091a01cc34883fe84f72f445ef8b73110d06e66138d5b103203f454c894f02ca252c0b187f3086616942c685771ae20d341b0932b16c606e4a97802f175a2dfc13d8887078e21ec1f583f910f2306c0e588509ae32f443368bdf0dca1d2c45c887f110f2f4407e8bdf1826221c0d48d6986ce4caa40cc7f317be2a6425d86e50e0e1cdc5ca81191ad216345e8866d09c222dc42a84e50a0e2eb49e088189ad32a645ca835f0fe62f7c08c84bb0dca1c1c39b8ead0e9a22dc44e82ad1759356e5d68c270b4a356c07e8367056e63041a4842f0cae1984b474d5b97de16946ad953d0e12253c4a58bdf172a5ff425d82ad06fa2f3a40cce8d1031357e30d8c22858f1b2c1634d5b8b165d1269dc29304a9343e5e1838b1a1d34c69cd874301fa1b5c2699651005d349e2e192149a3f534c6094d0f8b4a1a546848c231003200467dcc1b0c36304a679c5750b7d332605980b90cee5cc2632c12d18c932ee2148457077e123a64dc79f076d325e21483e11f2131c65d7838517012f2e5ff85a918552ede15b8e1e976b164c3c84ba186d662c4361834296e319ec3ac4ae3a56e419c0c2913c90af1ba442b4ab783e25032559c35529cd28a60a6957294074aec89b84df2591225e086816891231a1c347488f8d060824338889090b319ec1b882112b361d6241bc38125e5206e1ac9310902f05fc82d47d38cf635d23cac41907fd1d9e3a198730b111d8638287668e4317dc333888f28851be6458874e8def208445e874e8d1f205c34786ab2ba11a3e9ca86a7102d19061ab97de8c531c24b2146178fea22e43a74609855e55941a986e70f29130610684c08bfb0af410d834a8a6b5cc4058450fa0a605d4900450d897e16b46cd42d98dda046416c44e18cda527a260c69727cd110e043802e87af535c2b643d18cce56921e6c74330950416082874a85df2b7471385331bf10a1e07e803d05cd09be07e82e8820b4f8c19641038b8e4b4207ec6d9020a040c314826f050e1c0425d853507a21cec1eb94d3198222dc42a885b10fa189427084e50e560f3407e81410c360bbc2d3881a85df14343f883ef05de1f4c09243d782061bdc3be8c2487a318a4143826f0a6a12ec3808103020a1b6422183d107ae1cdc5598cc1116e216c43e85fd15190f5e314828702061bdc35d850e87a31be413781030d820f5c2608629050e339c08286f70db21aec16183d10a1f62f43be838b0de50f4630d83d10b4a53bc5018c1a8887110c30481050c520a1c13785350a1e325c3b0873702061a3c25d87010bee1be436c86bb0c2e22dc42d887d113a52d42fe85a529de280c5d64617820a143c333962b050d17f6380872b05de2b8a287c6f71801110e6ad8bfa87a312ec38085350e6e2acc66088b71176215442d887d0f3a18947b488810a1e603c31382ef0f4509be3148105050e1c8408b861b04de040c35d83d10b7217f21e8c3d10c520414143844319ce349c30d826f02061b6432087610c2e1fde1cb97508ec31d846c9464187a218a4082861b04de190412e81030df216f445f8d1e87a318a408282870886339c6938ab3116e1b6439081170c3609bc08182c30d760f442d285fd9c4217f2390c1050c52186c13786ff917e2eaa273c38b2ea109be27382870c5209bc37f8d3084df040c1c587210c82097414381030c52041435d83671c42530cb3c876d0efe339c56e861b1bda31c4309818b04de57cc0eb47218dee139c6f946ff822e35a2320c1030efe0a1c08186290c821bfc08b877d1a611bfe32081030efa1fda320c1030d7619042dc94ef02061bfc3be8c908dff040c2dc82870c521aec08b8e210efa326a320c6ff0e42190408286290c362db41438629022e2edc5e04641820a0a1c3148ce7156622dc08182c30db21aec41b864107a120de08182870c5220dc3be8d38906f045c3be8d6c8e4354bc08286290c36139c45f8cc88dff040c37b86ff0efa333a37fc103050e18a437b952f0efa1bce6a781171b051ab60238cf88c2f2acc45b887d10aa0f4c41b97aa87a314ec25e885509c20f44272949529a64f9427f88b1027e21d443394452aaa0374c2f80fb02361f0c425849e8a230d643a844e78efa040a1ebc44307ae040a259d3e32885110e3bf8102850f1be4081877d17bd09eeaea83e707d2009c03984ad01921232135c19f043d08b633a84b3022710b42c68466820718a4082826b0206185c0898da30c3638dc37c8dcf1a562dc2081c10502261b6437c862904d6185c116827b0ec2534c45888670586040c21388bf1b62225c3c78dc08207) (q (ReplayFast.packedGroup 6 0x14042ff86010a0e142c7d08de91f35073602381e90f41072e7518a611e761b4c2ff86bf060607340f381cb1e4e0b9c1678ace94db0ed478047ed81821fb43db41cd8606079c0e682f107423e224d4c4011d2210243f5cdf91f35079e36986bf047e0b94ae741cd9d4605040f38f2703360b3c0e687eb10160c324d2c2492e4917e6042967a8163021405845b3847e38947b982210306028a288c0cf01b639e20ddc5111f2a26a460c85f906fa06ec5cd8bc90b6626945368b69035e3c841838a6f98561e2c6134a6d8a220df42fc8f9513522f242d989a50ca2196c324829304a60954aae974718ea309a4d4c6030bf21b4c288837d0cb60d0c1b481c306963e540dd86c70d7e2e6c60c8b69035e3c8417983071d7630acafc8734934b194432d85ff2692573c13f45f98bfe180c2fc81df1f2a14441be865b29862b145a282f114da3ccc6288ccd134a331c4d48a6f03e20eb474c8ef302821874a424c519f2a14441bf8bc894db3e542888e25054229b41bf8d84968b17e42ff865b0a220df4a618f950c06077c0dd8f351f263282562c6bf03761b4c17345f98a220df40dd86510cb61b4c2ff86bf0bf209fc55fd34905cd17e6288837d03760a4c1d586510cb61b4c35f8ac505c6389413f45118a2235442fc4a79ad123bfa2fcc5111a8e17fc6a6861b1aa914462fc83ab0a2129862ff860303f2076a52eca611df1272e53c8f328a2331445a285f90a2206ec6688ce51eba3d2c7929239006e0eb477f814501b6272ca97837314b9272e2ff8d111a16272c55f4ce5968a0e246728a5d94ba17e41a68bc918322da415986670dc62bba672c5f918a20dcc5cd4cd18ca2196c2ff9349072e09fa52eca5d185932261cb828298e760ec54f4c518bf22d140dd86510cb617fc1cb827f2692381a5a2c51117092cfe1598aef84121d4253cc2f51d7d29762fc83750c0603cc0e18a5d1e4a1e1468b4a5d872e17e652e85f903761b4c35f82e514f22e6a55fc61d290529e60dd85ff14f23cdc9a495fa94f306ec7ad830705ea3b0c16181bb1eb61b1c30186bf2e26070403c860b1eea37e439a8c2a8bf329bc28886d30bf229e4a598a7d94fa346c672835915ad29f653e835f06a2362253ecb5106a62bba53cccd519120d7c55f42b598a2362415a8d1a94df1afc0dd86d305c929b614982a119a12986b4f8ef293573d6c77c81811d39144628885ff0c0609740ef8a5d03963ce41d183971de629844d58d8094c33cdc0dd8f352e2229840c08e9894c306ec35f94fb15ad29762ff8c208c43196c36983a107560d0a2fcc7850f0217e2288c20b056609742ff86210f021e2c71e8a5d039638ac33386e30a222d2a52ec3210bfe180c0ef83911e7118862ff860304ba077c0dd85f90f0a2cfc79a8f3903ea0e841d183971e663bcc79b80db028a29b43108a791c6229f471f861d1689188630d862114ba29845a28e3294db17fc5368a6f1c5638e471d8625168b0d5c9a74b3f84160acc12e85ff03963e047158e3b0dba199c2888b3e837717fc717839d07523e546398e1f06fe3dc479c81bb063a0c5cb688b451d420b447924e1f8ca20ec432d8e2f073a09fc2ff8ca199a23334663878b0c36334a639c6d30752196c1ce83430bfe36045e089ab8c36361c3c58d8483773e5436983a90cb60e741a18651076238bc13f85ff1f1e3e4c7b88f8f1f2a072c2ff8e37073a17fc32883b10cb638bc13f86d307520d0c7c78f95039632844d586490d4a1e1471d835706a631cc6888e1f095e06ea7cac5ff1a8e353430d8d551aa31e2c6a84f9386fe32827c7c6510762196c717839d04fe17fc6688ccd198e1e2c30d8f8099432f040e58ca09c6b38d45584f819c7235540e58cd29ef73c347d34ead9d5a3c122fcc5ff184617e471b4f1d882a104c7d94f138c025a92786c60b1e7d3ab63058ef29d23103c20a8fa09d1b3c9cb838f3a9c5f17fc301967e9b6f17fc30085b707fd367e3028a719e5a137c74b49e39cbe399426f8e468547192432d8e1d0ca201ec15197c90376094a4d5c9e314e2072c4d54d579b6e3d4a68bce2f1b3e345a4d0c9a119c934966ab8cdd06a6349271ace351b120d845774e3586ae0d545a84e0d9c1a389e0bf81751d21389630198269c433bd41118efa9c2b5b441294c519c2a314270fc65b0c920a841294e1586ba0d5c6724e138ca219243524e119c9a3bd41128ef09c1f06fc16f82569c1b4c347494e0b83da07c478f4e09879213ea703cf251eba0b3c75041bb807a196c3248257037603b403d4df98bfe180428d83fe9beb3c743028f3a9be316541f14dedad8e3bc26f0d70b1df537661678f2c9b930dcc0df4dc181c201ea6dbce9b09be3d326d2c41f2f3d368e2d38e06847f180c11f98269b3f06bc63b4d9b8cb21b4432486010d7e107420f846d09f20f9a57fcf011cbe3b8406a813f15fd3666006960e9b273ca43028f9a9b07041cb424d7d859a0b3c9254d759aea302a68cc58f274e10b433a846708de12d4bca4b459a32342c30d8d10967f2d3c59f861b168935d66738dc09ae710849f94d71a7b64e7c4284d5b99ce302a507cce7141d34c6488835b138d343e1ae836111c1328e37e85a90dbe2b74570966698c32b743954b7399461d2a443c4bf29a921ee3458051009610a49ea427b8836108424541d58d1610cc3a186a52f5a) (ReplayFast.packedGroup 6 0x3e743f383950803037c06985f91e9a39fc79d83a583f209c613881d8872b00d40948f9d036e02fc7b0814125ea011c79d80bf1ec20e541758f27059e238a1cac6d30bfe1afc55f41b78802104420287eb1f4104a60948ee101f602fc7b08141036e0b0c08d87c510261b4c35f82e705ca17fc9a48f3b04663e241d283951e010e960948ee101f602fc7b081b705861b4c35f82e70282046c3df87db03ce18aa0dbc1291dc203ec05f8f6102820e9408d87bf0fb606dc780861d0c5718ac7a6461d817e079c0948ee101f63d840a083a502361f1440987c30fce07d42ff831314c23a3435196d8836f0ed430e8f2702523b8407d80bf1ec205041d2811b0f861ec47a681b71cbe08942d941b7836e5f4c22d8fa2836f187479381291dc203ec05f8f6102820e9408d87c510261f0c3f381f50bfe08840db8acf017e3d840a097888c3b04a477080fb017e3d840a083a502361f1440981e705d63d3479d935905e20e8c7c445b38102035c05143a582523b8405f8f6103ea050401a86c70da21b4c36686030d7e0b3c1668f271ee600f40f3802103860bac1248f4d04423cec72f80d7008e22d43d787a52bee26a47cd847928c904a605f8f6102523c041d282cd0acb0eb47b943a5817e1b4c35f856505ce0e947b085b303962b022d9cf271cbe196c3248f4d04aa0894550456582523c041d28e5f0aca02fc7b081f5028200d42ff86030b66070c17582211e76577c02387a1159e187456645b3817e1b4c35f82e502523c047b086590f6e3b1c2d996d28f6f03c40a581070332598c1b385e9268605aa2b2c0d7076a3d32094c0bf1ec2050409480db01aa033c7a68e5f1cfe079c01d8ced009611f46c195fb1f4a3b1c5628564825302fc7b08141025206422d9c5ff0c064d2479d82f51d8e041c09680751b9104a605f8f610fba1f7c3ff81291e4e1edc16185b28f6f02fc7b081e71e9a07c40a080350c06070c17582211e7657dc1448f9b04c611e473f45b3817e3d840948f2703ce3d340f887dd0fb61efc0a080350236002407c87a513523b1a094c7dd101e1f6c3f187bf028200d40f682cf02360c4c00480110f4a18940da40bf82523d341d98f01027e02fc31585b30fb918ae06d81908b6704a47a681f307663c0406d813f0f6e00d43e687a5135232820f1c1f32bed04a6094862b017f02fc0f1817f1cbe0e96bde8fa2825302fc09487bf0c060e9472f803b010e56a46768f271ee60b441d78f01027e046c07b80f92736013476343a582521eb42d983a51cfe01fc05182211c4a3c9c1148b44874b0e9405f81290f7e012c04683af1e0204fc08d80f701f24e6c76387b980d204b22d9c0d50c550e9616196d11e4e0b445a2420184e6524a05fc3a51e0204a43d68ee1017e397c0bc8201075e3d32100c0d7040222d21d2cee1017e397c09487ad027e33d44448201074a3dca05fcee101f61edc09487bf0b663c04b70813f02360b0cb688f270f7207bc05f47b983c601644d4840919423e6c3e787b908f256ec73f47b7808e2bfa2d9c3af1e9a1edc2d9888981f604a43df817b02360b0c16896d11e4d1ede0a881e301da00ec09487e3028604dc7d08ec708424d6c6ea8f3b03fe3c9c1d38f73044626f205fcee101f604a43df8f012dc204fc08d82c32da23c9c1688f73017e0e961d28f4c817f3c0409f8ee1006a036c3d287b7111239fc05f826315ff38bc79d4889806a3c0409f80db0f4a1f7477081290f7e583426b96e10076078c36886d30c0618040258085005e04440a6847d1f4a064c2e085c51f42108462841e382521f8c01a8e2f1e76011c2fc81e31e9a07941d98f01027e222412e82631cfe0ef466383b31c5e3cec0f18f4d03ca011cb8080351cbe080457f4cc783c63d347178f3b006a011c09487e30bf207941d98f01027e3e74b80888904c639fc025825d0f4a21243df86030c02524c046807300ce01bc070802f1cbe03dcae384a12c1e3e842e084d718a31ccc2b04889ae02520a2d9c3a71ee508063018221044a573479341e38c56080473f88891cbe01fc09487e31c5e3cec2fc80472e021eb401a813f0b663c9c0f196fa91130e9430195a91e4e38bc79d81290fc61efc7b982d1137a0884b3d80871dc203ec0bd811b027e18aa100c1290fc638bc79d85f90f7e012c1008f27075e3c0409f8889007602149cd80f701623dcc1688181023522267178f3b02521f8c2fc82011e4e397c4448b45874a3dca100c04b040204a43d68603007a5b440df95a905be0b0c1108e5f1ee60614aef88b5026e3b846c18ec6911308a44de45f99f3a180c06f80d301b23d3473f8e5f016256a42fc8f731e4e08844de41299c5e1f2c01a8f3b008e2d14763813703d232843d0812911123e72094cf3b168a3b1c3e58ca1025220ec21084191f423e6c28497849113037c06e8f4d0c570ebc78041299e762d14763813703d200d402387cb19421e8436386d30d9a17fc35f81291f425afc1e28f9b18a257ba094cf3b168a3b1c09b81e9006a011c3e58ca10f42222436386d30d9a17fc35f81550252140456283c51f4a3e6c2ec860b0abe1c7c315412981f204dc0948c5185f63e241cc8c511e99328676385ff0c0210042048f9b07fe14044514c5181b60e6c7804b459e760ec47a681e5008e00d44d48c510f42036c5a24c51827e2d161d98f00958b)))) (q (q (ReplayFast.packedGroup 6 0x1a9461142718bb23c2430181ff2da206fc16182df1d262aec78781431e2a09c455fc4612e8d09c601a8efb0442104c32d86491c9a095c06c81852bbe07341388ef29577012c01f86590c92180420f96ab02aa0f8c6e0846c84cb09946054187882e37c4aea40bd8cd60d5ca23407f80fe5b5a05dc0bd00122afc55d8f05158a180420b83e32baa17fc99e80bb0ca2196424885211d6e061c57fc4611e29061e21d84d71c9a5e043d781871d252b163008f05082e0f8c21d87e32bae393255dc00915fe002405d86510cb2123c01f86c70ca2196436886d30d9a17fc30086bf00a2105c99e95d509220f8cb5385212cd213e455d9464957f02f40048abf168a2b12628c60109ae0f9c7dc843b08c25e047314af1826e2bc25a2c3eb01761ec457fcf1301e217cc57cc9a90331101e20397ca958b1804784841d0fc65e7c1f18e4d087600cc03f80cd014a1ebc3e0883d09ae010c2048e932bca3adc5628ef9028207d43d24ac59c5e10241f58ead07e61404b2d4abf87d602ec3288659092e123a55dc7b922a923967e185091da1222636886010d7e0f9c1f1841f09f102f600480bd11123b544728f150fc63c2406980430c025aac2308f0f1d260f8c20a8143006a05ec0398efb0172088412482451dea4d749a748e58176194432c8abb1e29222605e80bb0012194432c888911ca2aee7898097091d29b6536817b02f23962536ce4702fa3a7a04bcf13007e194432c86d10da617fc028933d012e1244290811094831944324979891cb23944d4c15311c5239605d86590ca2239424780f12eea1252472c659007e1b1c32485ff0c02014420b933d012e0f8c23684a7095611dc0cc815311e1222605d80090ca219642ff860101d21f8c4448417267a12441f185b52d4e11840cc88e380ee5e7c36886bf09f1222632c80090fc619449c847e38c021074bb640bd817600243288659017a22243f180872ee2124245ac3a30ee1222e7e48fad0a163b423f1c0090cb21b4432486010d7e222c6cd979f07c613e423685ef0fc5222e05d80090ca219647898490884b109444585050a0e3b22445cfab0a163b3a444c0bd0176002432886590bb21242405c601010e1184a86975c8fd7013408384428bb33c4c78a40bd80121b4435f80bd083a3c4cbcf84f91e2a17643f1c0f10f6f054c0cc40bd801202f43db84171b6e05ac3dcc65b0da60e8c1d683428f6f02ec3d8c6510cb2123a05ec009017a5aac78a40bd9e12034c74980bb0012194432c86d10bfe180435f8f0f0286123c20b933d2baa0f8c28085212cd23adc72680f900fe572c05e47958baa1d5c2cf462b8ca2124230ec1db1e8517e620d8df88b671b1c368804d00a214aa2b2c04b2a8510f618c8734880303a40cc439584ce5b5a187c45b0b4509962ff96ca84bf17fc57c41cbae8e123a0dbc45b2fa506d62ff86010f2906c60718198825314fc56e85428013002475140bf8e520c4a004c0bf1ec205040948009036a3d340e58e5f007606dc12f8f012dc2036c0438fa32f7a3e740d88fa50b8e09947c481952d221f749cd880f020e0c341798ec683630c3c094800904be5b840e58e5f1e023e8cbde81811ee606d47a680db017e3d840db81410aea10047d097271d8e03e40d8811f09ae0e52200c30f0252002412f8f011f4606047b986d10d7e14c427d83958eae1672187c5c10252097c7808fa3036a3d3406d80bf1ec2072c72f81b7028206543ee880f0bc60c4c3948fa084cb04a4004825f1e0206047b98fa3036a3d3406d80bf1ec25b840e58e5f02820ccc445915501ee041c7d28ec7158a501a12fc25f0bd63e8a12fc1cb1cbe03a40db81b51e9a02fc7b081410ca21b4432d86bf07463e24a8981992d72052c0a98f3b04fe3b1c7d084fb04c20bc411980f91916323c40585332ed5072e094800902fe3c040c28564836b04a400481b51cbe05fc53641b5876a04a40048f012dc206046768f72825302fc7b081f103da3d340f38f26801304a47ce80bf1ec205040048ec701f206d472f81b702361f0c0d887e7080106de05f8f610c060b0c16782cd1e4e3dcc12481c2836b002476380f9008a04a47ce80bf1ec2050401a8e430ca2192430180d90362046c16182cf059a3c9c0f382eb03863d3479d97010d4a088407982f5266e35141458d4f087a099412f87208363011405f8f61028200d43e1970125e900260948f9d017e3d840a080350da617fc35f804d036e0e5440887c30bf2002473f80430f421f8c2d98f2705ce0b3c520811b1dc203dc00881b1036a110c72f82251e9a2b3c0e5861b061d110e30186010076110a2d9c1291f3a17e401a81b7017e3d840a080091cfe010c3d087ad072a1f0c02686510cb619243018601007a079c7a685b30586046c07b800d01f600bc77080871cbe028c110936f0d4a3cec1408263157516ce05f81e71e9a010c7b08141006a180c17581c31e760884472400982523e742fc83950f8606dc02680bf1ec2050401a86030c3a3d340048f27007a360c77080fb02360b0c16682eb03863dcc79d82210492073472f87ad0b6500261ca87c30c3a3d340948f9d0bf206dc02680bf1ec2050401a82cf1482046c77080090022360c3d0803b0fc6397c11281b08c3b013405f8f610282079c79382cf1482046c77080f70f72360a2fcc0df01ba29b47a643958252) (q (ReplayFast.packedGroup 6 0x2478980bb14825d1cb7e400581ca00247898f1d0102025c0024545817605fc0cb4005808202ec0a380091e2600fc300800509ae5e7c1f3806508c25bf40c387a100ba1eb4427849d1f4e398c1f78ea71dca05fc0529781268a3a0c2848d831d950fbe0ba9752830f00d40198e46808338bc5a240058176051c0048f13007e061c322890d093a212442787c110c2151402080051d4a00d4b06805d1dc6010cb618d831d01001641e95f7000a0fbc30d8a3b142216544ff490d8a0202ec0a380091e263e9c02485091d960534ab98ee51d4e238e0b98a688c8b002478980bb07e7032c52096fd010a5d720c3c1470a7e217441c818701ba036c5208fa71ea20fcc1d28f0c830f14fc4318ccd1fbe3e9a04bc00901ca3c4c05d85ff0c02105c99e95d507c6140426b843b08c2165404b96fd030d025e07280090c02105c1f184611e2602ec7e385c92dc6025c7314187828e14fc66688651cc63a9c019817f11f20172040c00901ca061c04080bb15f23c4c78e860111c6135c3228f671eca395c74e85c901ba118401a83e3082e3d8c02487a70f4214243df8ec12c1a1fac76c46458012039478988e30c8a061c04086c70d7e1cd405d8af91e3a24340218a5914aa17247318abf1d052436072800909ae3c4c05d8a671f663aac73280dd101624343d096190f7e5832533c0e50012135c78980bb03161ca453385c92dc6398c230880b2e8e5b7cb0c8a4114d303ec2cb4a6781ca002426b8f130176243460580dd14821654ba38e628c8b1b1c35f87350ca219242ff803513523aac0f387290d4a191252cc00901ca061c04086c70d7e1cd42ff804314aa1ca46058a5914d21e3c6af4a559cca2afc742490d81ca02ec00487a100ba1efc43297c71d563994b06880b1dd1238e00480e5030e020405d8af91e263c7430083e72baa10ec2308e611cca398c02485c901ba391c01a93f6830f196c32485ff0c0607840f981f503de07a47a38f211e6a06fc11f96f2810302ec0c3808102fe3a72040c00901ca3c4c0c380810176035401986c70d7e1cd457c8f1d14aa5ddc7b14187810202ec36386bf0e6a2be400480e51e263c744718eab0176035401980090c021ca4605818714ce135c48693f894cf3c4c30083e708763a9c9fb890d80923a92471c0810176035401986c70d7e1cd457c800901ca3c4c78e817f14aa238c394890d2821238e4718faa94ab180420b95d507c61654598408181762be400480e51e263c742ff8fc72dc602047b381f511c63eac99e95d50a42135cb088ece91c707d405d817f01aa00cc0048603009257dc3d087af0f7e238c26b960f02425efc00682c31e5a5e1c05148e380661e843df86030c025e7c1f380790876029499b800d0442046c0df8dd8810302ec00480e51e265b8c0bf8fc701aa00cc36386bf0e6a2be478e803f0da217fc2e48f650e5207d404080971f4e0124afb87a10f5e1efc47184d70a663144bcf8e8300ca01e46c196b90a563dec6f748e38ca21964af28ecb009a360c2474097817600242ff933d2baa148426b96111d95020605d817f001203947898fc701aa0264b0c80811f4e121c04b408181f602040198601009257dc2cb87af09ae5dea072c0090da21afc072841d19a119165338d5f14a90396004864901ca1964236888881cb02ec00487e301ca187e06e8fb882530a8435240e581ca002436886bf09f2575405d88250fc63c74b5a86c71f863abc7d68035009204a477587eb0a56239430f412980121b4435f84f92baa3eb43f180e50176238cb5a8ce52eb202ec00487e32d6a3c744128889087603947dc86d10d7e13e4aea8fad198e012475780351f86062c30f86450251187e2ff8b190c3e2c5a672ced111ca5062072c0090fc602ec07288d19dd605cc757461f8c3e186cbc540e58ca2192475781811f0633b435283a901c9233e6d48daf1b4e1e246d6462380a2123a020c04111a2186c31188cf00b9234602085ff14a22344313805c91c7238c0044cd189f25e7a666c411093a4fd429f4cc790c2585a650c0db01aa394a645c409082a3eaa5a2c049008e3cf257fc8e51f592be60a381451ecd290606e95b4935300d401b8e968bbf36ec30d8db881cb1b1c35f87352d9a308a05dc00901ca02ec52080e30bbe17c457c45df9352038c32886590da21afc0cc85f30bbe122c27c95d4958b186c6f24a4181ca002452083ad158929067898a40958b17ac1d986c72d561afc39a86d30d7e0b942ec897fabf60b7a2ecc60308e3544c0e042df8bfe09c66828d5f1a1902ee07280bb00123a1cb558f131d0a39b436386510da6192435f83ad076a0ecc73e82e50d4a39ec39a82cd1a25039605d80091ce6176478484131d260b7c72680d912fe03940a081431df232d478740e584e23bc41d28ef30336011c0f78037007e18043d087ad0f7e039476a975f15fe5772072c3a51de60394025808d1b063adc23882fb04023bfa4bfcf0905be393406c8e93082609c477881ef006e012c01f86510cb6192477a86a51c2209544bf8ac51b063adc09b934e95ff135cbbc4ac59c9a38345564abb9dfe3bc41d28ef3033603dc04280e11d261b4432d86d30d7e3adc08882fb19da584c77d82e906861ef43f082d1137a046c1aa8cd685bf2bfcba342719e2a09c477c85d90d8e1afcb558f0f0e6a1ca40f386510c92) (ReplayFast.packedGroup 6 0x4fc00480052d56048400796990321016e0f081f303ea07bc0548f46801f00240028da509ae061c05d87e300b61fac0cb960d0f86003c05287b52d56107c6fc8fad0092053c026813f006a00fc7dc84052f4e4bd474381e11b81016e00487e3023a02ec0c3813f006a020400296ab00b61f0c7dc8f551da2171c0228fc92d4e3eb420281f325e9016e08e80bb030e04fc01a8081001200146d284d72d563ee47aa8ed10b8e011407c95e51f92047c02d96a705863eb420281cd25ea1f3c68383a91ed60b3c17a8f2f05d63d0a0e6c60303c207ac0e08f2e8243047405d8187027e00d40408009000a369426b96ab0c061f6c3ef87bf014a5a6400787e30fd63ee476885c7008a03e47e4811f2d4e0b0c7d6840525ea07840e08f2f03d63d52052c009000a369426b818701761efcb0696ab111210ec05295e50242065c3f58ed0832f002400296ab1dd5048600480052d56399a08ec0bb030e04fc01a808100120014b5588890876369426b811d0fc63284b4c8121032e1f6c3ee80a51ca6078c73041978176002400296ab023a1f8cb4c80811942061c09f81968243047400480052d5622246d285ff267a12a4253854b04c902963d687bf1b32029208ec1cd0102048408e81f503e63d1a090c4130a8904761f78121001200140c38da509ae047405d43ef8242192400480052d56222432c846d0176061c09f8035010210ec0078fb90fd6104c7aa8ed103e6128c0228a62839b194432480810d4a048400480052d56222405d8187027e00d421d8da50bfe07342a283ef082609942a3933d00824fda1f7c0810bfe180c0f081db2ddd073639980048243020405d80dd01b63d42040c12100120014b5588890876369426b80bb030e399c06a80811f5a07341f78eea8103002400296ab0242399c32488890cb211b4040843b08f2575c74341cd8176002400296ab0242399c06a8889030e04fc01a80810876102430f8e872f021ebc3d695f7039a07d47a18e2f1ed5187e00480052d56048473381871b4a135c05d803f00960e946c18f432d163b422a0c0d507df5834abf83ee8243002400296ab1d5e04846768009000a369426b96ab0176150430f8e871dd658343de87b32f4d150605d813f024233b40758009010200146d284d72d56107c01f86d10da6012c04283a5273603dc088814f1bf201ec5a28fad03c215042048596824303ac00487e3000a107c01f8121196a0fcc0b645458012151400243f38cb2194431141218176061c09f8009000a180cad489a90102369426b96ab2bf604843e183f30a82187c2e38f2f1ed63f240f696a71f5a012420292f48c3f002400287e30a8b5aac7dc4541801212763f180052d56187c05d43f3801200146d284d7030e020405d813f0c0656a4afd81210f8a204c07587e307e6015c06e8a411eca02141d2830d1e7e0bc406482731f190fce00480051b4a135c0c38081017604fc30195a92bf604843df9748830f002400296ab1d5d020600480052d5602ecb4c800f19da3abc02dc009000a5aac05d81811f05003e00480052d56234405d40058102001400781e91c5e3d02007c0050102003c02d40e58c065bbcad4970480b700140f480810012039478980bb030e3cfc2e4805a830f38bc04040a98cb619243018f1f1c1e5b4202dc05b00ae07843018e2f1d323944b8296d1037e0b0c1109764801f003c30195a9012f38bcb77400f9c5e5c12002c005012e3eac00780bb001203947898fb301ba18044128eab006a57dc3ee80a909ae0f9c23085451cc902a60028eab017620940408097008200240728f131f66037478e88e31dd202a44058e648153001405d800901ca3c4c78e88251d563ecc06e8081012e010401a87a10f7e5844b078ecf01ee524204bc00f017600240728f13000a3ecc06e8f1d0c02105caea83e30b2a10ec23088251d561274732818702fe212447c87a4801f001400480e51e263c7405d85ff1f8e003c7328097267a575429084d71d9e5844b7140978102003c0c380051cca02ec00480e51e263ecc06e8f1d00823eac04b843b07e602a4bcf43f38012039478980bb09ae2094b7187a102fe1eb4052800d0b2d02a600480e51e263c74002800f1cca02040c380411f56025c21d80bb1f6603743018079104a5b8c3d0817f0f5a02a411081bf1e5a08a41d4970a812f02ec00480e51e263ecc06e860107ce0f8c26b8077104a5b8c02e817f2c22238c42185971d9e586400995730a025d3a007c0bb0012039478980051f6603740408f1d0c02118441296e307ce0f8c26b8073082e010447195db2c31001600480e51e2602ec1f980bb000a1724040800901ca3c4c78e80970082051c3008645006a1e8402e87ad0f7e210c432800f07ce0f8c26b8073121a238c2a096190e3e1e9caed8e628f4f3e9c0bf960f2c2204840098ecb05860fc4b0a8f7a801f00240728f13012e02ec2e48fa708761184731817f014a0034007960f0a660fb2322c0bb000a00240728f132dc5072e3d087ad07dd0016040800901ca3c4c78e8097008202ec0a38601000a10ec1f383e309ae19140e581870f4e14043e0965b2db91f06020814709ae061c9fc87a700ee238c280883d0f8205fc73085092ae639223e0c71f0f8120f638f8e4b1c4e1f065a3878f2d9d072e07280091e263c7404b80050876194432c81ca8c8b))) (q (ReplayFast.packedGroup 6 0x54007803b01961b1c32886590da21b4c36685ff0d7e014c04280112e4a044407980c900ae16740cc93c70aea054c4788059878a122a02bc00507921b1c32886590c9217fc30081130bca175c0b584d109160ffc03c83691c8101561d78053ae2a39e40698f50802b003c00486d10da6015400a8f0901a639cc0888010802b002402a8ed501fe003c02c80091daa003c01d80cb000a0f2430180111ce603440418ef52b523bc46f68a61002a01440da84192d7e05b452e8ba8802b00140048f050776014c01c8ef30336005202ac009001e01540408f0880ab003c004805500ae032c30180d301be39cc77a80112b52080455d4081af7a3c5202cc0232e123c52008c03b0c0618042b2400f801e035c04080a52d7e06d40088f4f1d7e035c7a9850901ae00141e486d10d7e13ec6ab8b03013a0f52008c0a501025afc0da800f019a002406585ff0176004453083af1d6e39cc7878ef31d5a3c1417d85091dfe09cca498e0d1631004605d800f019a002400883a5075e39ca008c0bb014a0204b5f81b50012015402c8057000a04741d78f0f1de63ab478283bb0a120fc4bb488410022074208ec0bb00120ebc75b40bb814a0204b5f81b50012298405d83b50d8e1afc39a8ef90bfe3c3c75687291a9102ee53083b514b902a60028a7109be2b74b6e86051bcd0296052800e8103003c04080a581b2002478480d7076a3d42040c0050152003c06b80cd1cf211e47a783bb1d7e02940a984210102016436386d108fa14bc7ab855b0a16135c1f683d5107602743df95e51d3502a61da80a5801e035c06680091ce63bd423e847900120e947568f0500963adc21080cb000a0f2436386d10bfe3c64297850b1bc628846f6816d03cd02060078009010202942f785e11e29029606c80090be23c22040c6c70da202042da85288103003c0048081014a02ec08e80a91d6e17a4768411d9e1e17a47e140bb800a0f2432c86490bce11ba054c5c101ae0334004805500b200142ff85f31ce63bd478283a50776142475683f11b22378c41c83d310ba14fa052c081001e036400486510cb23c247dc85d7091502062e0800f019a036400283c90da21afc0da8ecb1d063ecc2438fbd0a0e13ec75384df119d003e0408e61001239340528e4501a2003a052c0091c9a11e405240819c92391c07c80a90a1600141dd8080815300247268e690152391405d8e6301be394c1d28e51023e04742eb8e66823f391c724800507921b4436986bf02a2054c0f38e5713c613ec72782e7059e336208ec0091c9a032c0cc40bb9cd202a423e8e44815339a472480091c9a034c0688e631ca602a408e80bb1ccd047672386c70da61afc0a881532d7e079c72b82e70e6a39946778e4e8177002472680cb2e4102a60698e631cd2002472685dd000a032c1e486d10d7e14042848e6502a610842ad972109f9029673180df001f0ed4729400980b203540678009001e5bf472283a51ca211e4730860b014a392400284791cc20eec23e8e471cd2142cbb388a2814b035400780092dfa033c72283a51ca211e4730860b0152012c6c180a4815300142ff803d149e181472740a581aa003c00480cf1c8a0e9472896fd08f2398430580cb000a17fc052823f1c9e18146084015802a210cb9440a59c96391c0b9865b0da61afc72c8349014a008ca4881e705c657ec54240a5823a39741918a88801f002406e80cb0cb61b4c30186bf2b52003c52080b11e5602141d28f771e7e02940548ee5069204741748ea71f1a0b441918b888153180cad48f2b1d4e26f411097c4814b03740078603001256a47958a41074a3cfc0cd804b007602149cd80f70162015402b80cb0fc21f9c3e180a91d96584c05282f51f1a0e647b240a99eee1facb7f8ea705a2046a052c05701960becb09400f800a033c00780a51d020eec00486032b5239d4302803b00b2032c3288659092a02ec02680a908425cbc0a784d700f60f640fc88311cee20e4b9440a9801e180c00495a9019e39d40528e81000a181402c83c90da21b4c35f8e85015239dc7178e7b092639b2054c00507761814b94883b106602a41ec40bb819e3a0400286050d8e1b4473780bb084212b4742852b0a12376c0c78b168177033c7378005001218142ff80bb1d0a5afc2848de30c16298473b40bb819e39bc00286050012015c06585ff14c239dcb94860b108229443f7816d2bb239ea040c05500b20202052c009019e003c36386d1036a106423b8e87014a14a42f086a32c0902960678009001e001430195a91cea181420c84771d0e3a241e486d10d7e37e474285c509f63a1400280a50153137c73640a58bce36e2007c0a52f7a012c3f5803b010a4e6c07b800f1da1029630180092b520214052847d08f202a436986bf0d8e1b443b383a500ae032c00283c90ca2196c2ff80bb023a1dc41a581bb0192097408f8df50c0a364cb948f250c1621045e087ef0702074a08fc47908fa012c01d808527361b1c3688bf90b5a16a45f58c050a4a04ac2538d730522563a08ec273019102eeb848ed0815300241d280050bfe3d147988faf0c0a182c60840a5810a012c01d939b01ee5c240074081907e049a007c12300aa0164002847d08f2222c7d68127077620fa004c0db01ba14446508f51010a5c247aa4005801202ec0408005093a3282002c0bb030e) (q (ReplayFast.packedGroup 6 0x66e50c803d09fa440a0c8c3ef0032005c01e83752a5e18fc48582e113f205bc51c835513ba0e741c0815f2399044e1f7803d033615140c883d3022615944c089dd0bba54bc1ba89f905c20e041cc85e986aa242a1ccc03b007a00fc92292b320ba0e6464e45dd938a1e6c4854565822615141e98069007a00fc035856512d6045c4b6952f06d60c7c4b48307224a48ec16892988acb15943c289da8acb151408b85652a5e17663c289f68acb15141e9806900d60c7c2b285d78f0a27022b2c03d007e0c1c2b2419183361514034806b14ae275c0cb952f03220c7c4dd8979060e23fc01d80a102323fa22b2c1af2475151e01d803d007e48ec82a822524fd151604f853f8f0a285a27ec119121512761e981af24a9066e04f8a1d14ee1b7c1f786fd08761ce4034803b007e01ac4ef819b2a5e271c18f815109fa127482a8fe91caa137426f963c89fb027c034806d0ac2168cc65449d813e287453b819b2a5e05440358069063e271c01f84fd093a00fcc0384410bda4aa227ec09f143a29dc0cd952f02a201ac034831f138e13f4220942b0bce449a27ec03f093b50ac892446993f605844ef43ed807e13142a384fa813f252c3c7809e85c700fc263858b09f90b16263858b0b0d048e2d693ee813f11a404f895112860fbc4e7816113ca54bc4d8812314120ab418386dd149625bca178a048247027c23487851409027e162809f07da1e1451a409f9286254430d82c5093a027c09183ef2a5e27640b08bc0824703f42348069007e01b445f855f09f6131c2cf409f9286254430d82e300d2019c01d803d007e01ac0368123129650bc04f8969137e22fc470855f136a028429c906b0c0a40e224ec069007e01b427b849d0abe22fc518409f92a20b8c4a183ef0dfa547c45b88070c361b7404f88bf12f627640d7835d05630c1c15682d2813f01ac034831f2a3e22dc43e86dd003201b42af812f013e25ac4658972813f189c312803b007a06bc04f8729060e40e405088e6813f06bca8f88b710fa1b7401d8031007a292c81791010e5645bc15682b1013e04dc29c84d1808a51e2091c94300d200ec01e806b14e6271ca17898312220c7c0a8812285c70b14515894312a223dc2638069007600f401f806b00da0b8c521855f285e13ec4ea897701fa02844dc831f035e0c1c81742c5858a2502171c61b117e28fa162c2c506fa0e2417142c5858a0b8c1f7894312a216a426886dd0dfa17dc39c80310a7e1fa4570886b10da21cc452885b113a23249ed85450aca14e43f895c30e56172c44082f9080a189c4e682af0f4514fe4a884bf0aca14fa2a2c545183514fe4a889430c36151428842e38a7e0fbc4a189510b52134421386fd0ec6230c9d4947305c6186c2a2856587de22fc4f4816113a50b8e4fb8a25111e3452162c94312a2186c26883ef128625441718a7300d601b436e86fd0bee01a460d88bf0abe2894a97836b188214e418f82c513810b8e171821709a20fbc2d4842712862544034803f00da230c9d487e90ada12e40ac834b0d8613ec2af861b117e1512171c4d107de16a4034803f00da4f6c2a282e30d861b5427d88bf0abd0b8e10b856305c515163c28a6a8a7f1344292c525285e246a292c97d022629ca268c94307de16a4a8181590cd2254437e86dd1b7e158c268893302c224aa268c37d0e8e11a410b834b0d86167c268446987de1d6c01d803f08d220d43c845118c363454512411f8b4a51c408f44d180d200fc03684d088d301a401d803f00da1bd42cc84f709fa11a426295ea89a313dcb1a84fc895b0ab41838a4a894f00ec01e80a120750fb6263803f0dea0fb224ec069007e01b427b931d0abd124e1ba944c88f306bcbee43ef87de258220fc22724690fbe3be894a87db164427e43afa1f240a40bc91ae874f528ca46411d86d204721d2c66d290d0e6e8f282d123fd0b8e00c801702d20d2a139d0fb30ca46c2089c377022509961ad815f100908fe33e825484033fac879817521bd078e0a2912883a71c64ae241d193ee045c4ed419b93be045c4fd419793ae045c4f9419186e2044a0c3c6670cde25e20b6c61103b505464ef89c7060e29da095c66f15dd048e0d78121814240ba08fc9c9137216a44db411d852660ca089c20d0cf6387205dc4172bd102a62099482814b4df4aae81d6810304e4b6a40579ab62c1a029c5bb28e100562d189f10b39003e00480151d6e003c76580df076a3afa007c0530012005475b800f019600141e486d10d7e015c22d959701e6168c3db84fa80af005476840538012005475b800f000a0f2432c86490be63b2c0698e6f2e8e17ac2334015802a014c2f9800f00a60204be9845b2e4a015c02a4081802a032c3db80a50102014c007800507921b1c36886030d7e13d4b5f81b51f863eb447280bb2b521cd40548a648177005405d80810c92196c12986d30d7e0b942ec40bb875a0052052c01501961edc079800f00a6116c2d1809d8d7e1b44704800481030ecc00a40559eaa03447434053802a003c065808100a6015400283c90da2196c369864900225d1c0888d0107360e9c089834302d5020600283c90cb2192423397471f72034c7434053802a032c00283c90da21afc02984fb02a65dba029c015001e032c32c86d100a6565caed80f30b462c942d0405380a6015e1da801480a7) (ReplayFast.packedGroup 6 0x4c2c47041d1a88622c497d93bb11721fd405e82070cda08c40d789ac823f136400b82d5023e07444b3411f89b202f416a866d0d0e047c4bc89f3040e0d5c256411f85aa047c371937f09fa0d8447444fd8dc64dfca2188b125f64eec4e644d98442047c01d803d09b20d3445044d9832214fc27e868709b202f433694ad0dfa1c1c38489d313ba00fcb8189d08a7f1b8c37389ba89fb136405e8017130e1b9c33b866d007600f444f82a127fe262c12a82af040a1d4226cc01709b20e0c49044d9802e00ec01e84d9113e262a26cc3850a7e273205ec017007600f405e84d909fa149c4c689b112de15941c185448acb28043338017131a00ec01e962d0a8b227c4f2453f807600f444f45258d124a2227ec4d9017a064401f8a17140a27044be867d14a6199c29284fd0dfa1c1c61197031449149600b899b070a276a27ec6e7002e266c343962d295a27dc1a682111c39136605e84d9023f005c16a811f069a0dcc27e818712ce512426dc20b1121047e01d803d11420b8408f896a89b302f401e897d06e6276c170811f8632136a05ec017023e02f44cd8a530dc64dfc16a89f6895b0e0c34740bd802e0b5405e81d1932e262c4c486e3073102f601d803f106a280405e89e4823f19bc0c8801703a21c2408f899b13820e1434386e72941047e3c58017095a136408f9317055a0c1c1ae88b71162201c97d82d3277606bc4cb44d9807600fc41a8a06823f19bc3ad801700d2019c035806d130e26cc4e289b10d0e136408f8d0f2d0d13662ca943e895b1b6c37389c4845b16ac3af4191832208b43c58017007600f44c489dd0d0e1bf426c93950706273444f82d512d626b41ae931711721fd429389cf002e2624103806b0036075c01d88e7095a0284c1582611fc9136601d803f11861e64a4e8835139d08b64ed8191802e06444cd93bb11861e64a698a528323005c3848739045a1e2c4cf81611316005c4cf86e500d200ec01e803f00d6227c4b382d5063e261c98b835d060e22dc0c8952885ab00f407e8d68845b1e2c16a822d2776230c3cc949d007600fc26c883513611366372954109b508b69dd88c326260e1438495650f16230c3cc9317007600f411689f9113e2602116c8c30f325274462887d100e1b9401f830706561cac56e822d11dd0b5600b803b007a0b5426c878b0a4a264c4db8a392776058446189eb0f32227c98b89748a4b1c246b3878f1ab5136616a87090dca005c4cd8a3513820e141568c6e85ab1b9426c84db0cde0b5438486e5002e14941a6836713160e14c5d452581fa1c243728017007a630499582ab131627ac1c28c6e89b703f401d803d09b6058427e932b12da22844fb44fd86e60d9c4b644db807600f4611898106e6228226cc7090dca005c01e942506320aac15b82e1069a0dcc26c896712da25d4a24820b097a18c43a844d980d6005c00d81d70dca1ce4337874b05aa22dc4f589f7097a50f43868bc0895b239c08c89ac892743f48a685c922a10fbe3c685a287331c2462d42d587020d5c59f4197a62e507c985416f85e63fea08ec03d0925027e0228af0802f005c00cc78b1295005e1f7809f002e254436d8019023a05bc4e8816113ce54bc25689b282df047400b895102de065c0e8c9cf0a4e276a0cbcd2b0c36274c45f89d882df006400b806900ce01ac036816f1a1e05bca97801700320d844a883ef02c223a20b7c3ef0e72005c4a886fd023a17dc0b086db288622dc0cb81d1113a12ec0b7952f13d2099645f8d6282df005c4a886db07de1bf408e85f70e72510c45b819703a2227425d801902de058400d806b135e27044da82170d1a0e2414d827f117e076a0e8c9510606047400b83ef288622dc42a87390dfa00642fb816f0db600ec01f86b705560a1c4e088352c7e26c20cbc951023a005c1f79443116e21f439c86fd003217dc0b786db0c361cacc078197113a0aac0e88287137e22fc4da41d180d201ac18f819b81fa0ea4c604197807e136c26c9125075244c20b7d31706ba0c1c1569896823b00641f7801712a21b6c37e809f0e7201a401f806b023a22dc43e816f063e284c4eb89bb060e0d743958191900e0c1c156964105aa137c7af416f92a2027ca9781971425047600b80190cde54e44a8401992a2027c1f7801912e204744f3816113a1006600b8951003254bc08e896911b254b445b8807065625aa089c35f11b1006600c896d285e27da00cc3ef12a205844b5942f13b5005e29280170226282401d803f106a29ca00bc113002e027c52b8a01142600644dd83ef00d2019c035806d13ae065c183821707122e845168787097a328c5074019aa5e065a00bc09f0322005c29f85d70f0a54bc0e84017802e027c01e801931ee046429f4019813e23cc00b8787035e0b0c0c8809f00d201ac18f8069007a01b42b08add22164924166923e802f06441f7836b0032005c474816111cd00661b5837503220fbc0d78018802f0dac1ba819107de005c00cc9af02c226b200bc36b0322027c2ec83ef02c2273c1b586dd0cf2066c13287570076006400b803d007e11bc81d842d02f205bc8dc4265807a09941cc8a0c83370fbc37e8739007a0464392910d0f0a164c51a4191813e00f450c8a070dd206444e281af03360dac48589f90232099451c83998b2644320cdc191138a027c0cd835b1215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f230fc6e71495151e37185468a4f197c29345f7a6e2001210dc093043517a63a28b088bbb052c0cc411b826e046a21fc0fb087d1766201976083a716e40e944cf899e325a260c38d0981175e07e94fa8b2b03f4a6e42e581fa0b922b7c2a106d25faa2b2c0fd2fed151e39b8cc08a8b1cec4f7453f8cea2bd2293c64f29311446376958a89fb1b9c45444e98cb25f32271c0392e6d046e07c811a89b70d841ae8ad689b30d6443744ad8dda5662253c017313a4f62246c04b00a2123425385bf0866012c028848f0d16253a253c96500960144259848d0b4a4c7426c8939127e12b4253895d1b66136a256c93f12720184032871f0dfa136c4ae84ad1276158456e86df2d2a61149b144dba72e4f6c3af89470d02136a256d2f9095a0dac49b44e18dde1d6226dc71b30b5136643d894e8967191c326848e895b058449744a78f02255224dc147028a1caa24cc051009a1334bdc421b802e086cbd74469820e595ca4944458912120c331443f82f63b4a173c0fd05cd0fb628c9516829b053456e8c0b0a662fc20a6cbdb17b214e45f04109829a04b4098852302110f3e00b9340879b0794022813d082a0a2a0e5c0330395029e22080a686f35dc4b8484f6864f0494415838685db021c2ba816885d31cb439895e685c71bc427c42d5806a00cc7f042a9802e62741e6428784ce098c938422da15a428c13090b68457132c9a941d18526557413e937b2f75066e1568307023d05c60138170830f04f409d92ac824319f410980ad04a9047600b86cb0daa0db47c8802e81a7303c5d38381177902f607e82bb05d101b609e812680d713a435484e280d3207c410886d117a15bc319874e80cf19ec1288257007b067c0e0403b873a5582018c017009a507200dc0d3018100661798d06802f019c00b82ab03360a1a00bc031002e07444f0401780da01a400c8357002d006600b806d007a01a41ac80bd11b1005e036803b00d2510c4589339003201ac00b801b03ae1ae415440198032005c4cf86b913b901b6090801913f2005c01889fd00d6006c0eb803b0c3601b201ec121006200f44fe877d13ed00f6033803d05c20dcc1a68069007604740c38017006208ac4d3877d133508aea25837f03a31df44ed418789660c9a01dc12113e6019c01d803d030e0dcc4508a52830f25e40c3806906ae07444eb86f70d71074600b8920830f061c034412185aa019a05ec03b007a0ea41d8825080cf019c4a5406db06e2f02034c0bd12b1019e3c581d1045601a4035822d06d20c7c3be803100d2019c01d803d00d601b453d89e1130a245c52f8527060e06bc0908a0a845b08b40e8822b069a00c417180bd002e296c4cb89f30a4e1ae447f8a01104222f427042e38efa2782116c031002e08b43be89a6855300c400b89a70c3660dc4cc422d83a202f4018877d14fe27f4333944b2c5908ae3c5803104561df453d422b807600f4450803103a21df44c280bd006229fc1ae806900ce00f4035806d13c20c7c1839237035e297a0e8c0310efa2722091c17f02e6403208fc6eb2aad02f63ba80bc823b005c105820912cd044e08c853b229d02f6018878514e900c608f8031017a1e0461140bd822600c408f81d1017a04741b58a53023e048c03580690e3e0c7c01d803d138225f40d78307246e089c817412380ce047c00b806b055201a438f831f138225f41838122817b044c018867b06ee387410880bc83a3047c4ed40bd8dfa047c05e89f71382063c1a889068227047c16a811313b6047608f816113ed044e01882d50226047405e8687130227744fc85e9197d00c6018895883230b441679050831b0b3c829415181fa4caa08fc031023e1e140c8818d138e07443c2803102a202f44888397075a47a41c289de82a31e2c3c28031032206344e3811f02a207460d78a5a82a300c43c28191031a01a401e806b063e054491b419180621e1408f803d069a1e2c53b8191138e03f49958468832300c41618d30831f0abcae9418d817a047c103868700620b544ef964513f5048e01e85470c0a48b208fc11f006200ec01e87851142260a08fc0310f0a260c08f878b14ed047e018803b007a047c44f89fa823f1bf41a680bd0062574c1578373138d044e01e837905da60ca05ec0170062268c3c2899a807f0e0c26d4031822600c44e086e7017a51b445892fb007d0456383822c807f005c4cd93bb13b500c600b811313361a1c0c88a17017a03f401883ed05c6289456c8a348063044c0188c230db61bf400b899b0d0e02f4521946d11624bec3af8a530b561442018c0fd0586005c089899b0d0e234c0c88a17017a19b401d8031003600f401f806b2e06075c4ed8a2527762b6446188c9146a1e643ce84c705c613ec52189070a6216ac2e6874f284e06040c1818f031a0d8424c8fe319f23f92089c191023e14fc26c80bd002e00fc089898712ce263c4cb835d262e06bc45c887f26160f3c08a899302462644b8188bf133e186c4cc4115802e259c4c3931711721fd4423835d119a19b401d8031007a237c050930f094e3f8c11586430b1604540f98445132a126ca41411389b2047c0e8897912d2044ca2188b125f64eec4b541d1823e07444dd931711624bec9dd89d683a301a4033806b00da343c1038687017a1ce4034806700d601b4a218721117221fc0e880a1087e) (ReplayFast.packedGroup 6 0x1d0c2e0873f0b3a13b4781859f0876135c3a083d51e0e146c466427b8e861d0439f85c10c9604fc32985c50b8e09ec7da859d0b3e135c276843b1f3e1bbc773817301f658343e387bd1f521f2432e897d1d9a146c58985a9164119762d585a71651194e32587430e7e17047e5859d1f7e135c06e87430e8a194c0b58eee8ca704fc0b997552c19192e75a85c71d51155620d851b06c7053c2af427b8b8e3eea0d8c391076d052e13d814b0e861b3c35e873f0b820ed41d183b3075a26c47c38fcb0b3e1bbcb3481b084f7052c2e089b1076a09ec0a986530c961a941d183ad1f321554a8983628aab1d0432f86530e8a24dca3088ff13390d8e7c38f991eb2197c329864b2e4601ec735825701c6089c745828304ce30ca13dc7410ca6192c39f85552f321e420a5c14b1366197432985c106c6170c4da815304f526d63a1873f0b3a3f121b1c5c10e861cfc2ce8fca84f709ec2ad41b19cd63d647b78eef1d6a3e6411382cd02820d8a0a5c1b10d9e1b140a581530a5106c632e8653036126ce7df89b18e861d0436786c50cba194c48d89b10a52054c0d8c4910b8206c24d8c5c1029606c432e8653092126be3a087430b7d26b6324865908d526a678d85c31e21244e0238043212123ae475928103d64902475c1ed03e248ca46dc1f303ea07a492d40b5889a02d2413c8db11d60d5c48947c583ea619a1b1c17b30ae0c8c3e2882706c5006609b82f300325d2c1864631897a18c24d3c2bf058d268e6ad8bda9343356c6de499f953602845b2497b92f62e52455c201030622aa3e1c389296617a4b3c87c2933705ec0be8fe08403469c10041e584c607924ccd09b215208947ec4997878e202a4cac1611695264e2d48b12932312f42d48637315d263e1f0802e931b107425b498b86e634f248ac91513122a7c1c08a8693131df454c4915856e2a22476c8ed06ae24524c3c6e7269918a699c92fb05660e04314498581fa63224c1c143028e05248784093811a024c14149818826127a4bec0f92d8925ee5d68307184525e687091a902fe404a4bbd219227a05cc8eb4951804a2542473c8e716b125d60d281da92e705040a290c492e3100c9bb496f82be2f0a4b6cc73179125ae58a85ad164525a638487050e0e34ba4b3c17902ea43d24b2c7790b7d233648d88cd181d258621489598d22123a4a8c0230581248643985cc834306840e146ed8dda24824a5c185030643f242ed13f257241a40c2885c927f039ca49838902d52336c718bf6883f493420f82230452413a20fc41f2079217689f92b924a6217449f4817902e4094905818521e9205e40b81811199250e670838119b52506832913902fe484a49fc2d1154124ee1a7835515ae0e045604939845224ce3028b5e92572eb41c28b7e9243491c112905e9237246c60185a717e9246e2d585a917cd23a65c3838516d5239e47388e8922f00e401b8033206924464888d7b1a860dfc6614911922232641c28d1c92230e0c1c08c8e921b23fc5ce490b96de241e1c08b8491ff0e0c1bf8bb2852f59f40e2829704fd0bf638482fc91f307ac9a748f789da621a0c6c18d206523ce016821e91e3100c9a748ef80f201d42ad48e998960dfc61b48e787060e0461848e58c661aa42b448e18dce0d4c185418f86a2063a40bc817225d237e15c81be91b31b5c27a83c90009234e13781ff05c9233e36f8c60919b43d40c18fec91970c1c381872a9153061481043df87be155427d48a1a74219ec108836b2c9658e41d0932c913f0e2469e489d8eea1e14613489380ee53f2448c66d2c7651ca447cae11161222e62284f891131a0ca9d488193420e041c28c7e90ff03e4769454381da08ecb98977c80db04f42a1941b00d921be1a4961f0da60afc418486581ba1cac24d94da8c6f18ec31b958290c31d842d492fe8fdb16a43b087630eca21b4ab840a983e602a20f2c1e50fd92106219931d0b6e5ef46c7483f842e0e2414147618b5223243b1883f0ec255aa41fc8c9117616a4ab747618ec221043c288c90b521d8c4468707107d1d863c285a911921d844468d4a90831e142d488c92aee22ec420485da0d208a492948498d6e0ca2420c7630eca2234353862d2706354a41fd45d1a691d863418760907b057c26c483b8dea13ea30bc66d06c2185c9874839806600dc01c8035221a3f8c23091068fcf021c0b347c3857e1d1a16bc2ad05ad020606d8080823726f416887e70f86046a00bc0171b0520ce00b97fc9063005c6e343fb802e0fea217c017085d1ad600b86b49057005cc49481f802e5fc2409c0171ba9202e00b97b4900b005cbd8473d802e1cf23f7c01727151fa600b96608fc7005ca6747e1802e53323eec0172c991f0600b95928f6b005ca3147b3802e516a3d7c01728c91e9e00b93868f4b005c9f447a3802e224a3cdc01726351d9e00b93f08ea3005c97b4747802e4eda39dc017274910ae00b842a8e4b005c9de4721802e4e6a386c01721d91bde00b9302805f005c017407b802e01ea377c7450e8605aa376c227044640da375c257042608440b346ad95ee0e141c18d208d1f1b4452380048cd31d04c674645850a57b231fc6d10d921b3c36087aa824b04ec09246318b82328a18ac41113e903fe1d58314810303fc04044078092101a313cd9f00090b1e36a82c68c4b00dc356462399ce)) (q (ReplayFast.packedGroup 6 0x18aa4dfc9bf03dd2fde3a2955097c30bcc178917897b3098c8204b3f881242ea59ac4292f1d2cc62df84332e99226634c88992f9d28be92092a52562181451749c5a452487c51741ed938a478c0f691f484eb09d49b246ad8d5a2cc46c3837f1aa92cc63568cd2941f283c8a34a2f945e57046d18e1a96530ef4ba39725085228f2592c6010bfe19643288dea9327191c327827e92d705cc776465d92d62cd432e8b2092d725ac32e89929647036c06790ae962f4b348f081772451295658b8a5521f605dc8744a55962e060452a4b17a26e48440b991d4962b051409c91809627592c5b8958e96132a745448a8126da2a7a57ccf8502ee3bb257bc7e713ed261e5458a9d150a2a7c4c38a9695eb0cf41c84af1af8a27da577c13f22552b965b7890716d92b6686482f3223527be405837b0bfa27ba4e4c0512e660fe44e44ad785c2071255fd32d29960d1a55dc0e729252a863d3967a94b7167c2d18a3b898e16224becd7906a233fa066c97d019927e651d817502e63fa24f8c9f121ca296c8d649f193e2296c0ba8fee93e327e487b42cb859627c253fc2bd005d29ee043833702cd29dea49848e91e7114447983e48e4302b43908a768347068c0eb4a778cfa08f433142d197322d541ab8b888247048c8d042cb85a2445c16590fe92fb036c4be4a7580965894042872094e705e40bd9062936b19f412b49a9936a26a2538c2cf003129769488a5d01a242fa52eca5d252129ae03280610abd295e12298129483108425b4273948209ca143d6df1d4d08b6143822d14ae4a32534c4c70b61299e0ed980a89d35a04274849094c748948a5817f20dd28865318a211fce060c88c4a63a3ee407c0c290ee94c35fbc9d14a5fabc20b9a52ed199255249d485f81e582760792510c17f0302411a50eca1d1442418c0ba91d4944305dc5104a5994b247f251fca351335048e51f812302ea3f9a52dc17302fe405a4fac9f520fd2966826817f223d2796324865908cd11be324865908dd0b8617082e4931f10ac4c789e491bf087401742e191be0b8252bc26924bd23b62ba859e91bb23b446e47218da61b44390420f841e1c3252ac17b2361294e40582e494a357d424842d193e20b44166922c949f0194030855a83cb0bd40f24a4b9d8a3bfa524c3970ee12636022898c948f0ae41734a43809201148b341ef83ea07cc0f7922c9483515c87481751fe5266e0aa831e9157003cb61800525ea138c51688111f163ca47b18ec9059e5c5a27eca8315122a1427e8a9c840322ac100899b2012435a51fc12321b528ee807817f21b928e61a8835f1a4528d603c960a946316ec2cf4a2d800a3a9474e814509c528ae90e8ef90b2e3a4a512ce0d1c9a389c72381731c9528860c1901a943b4844815817d23612866802817f21a9285e5658b3306a62b92509cb4d15d60d4c5694287850e08b2508d6a70f61283e0bf906c941b02b4057978e8457021c1154a0b828a4dda12cc6490cb6096211bc237048e198a504c6490cb6095a503d78f01652816899817323a1280617281c093ff1934a8d49fd8c8e63c24fbc9fd13ee43ea4fed825030606047f949f7949240aa4dcd22513ee47724cbc9b9132d27ee3a0984e847308e4a7949f982f2409a4fbc173229511b633e846c93eb05fc7ed49f3833e070a4f8d22f24fa0b3c88c49ef857e00ba4f5d17d252e0bec931424d849a5dfa4f4c9510dad279e5ac835316cd27960178725078d278e207840925b90e6e1cd90eb21e20b2c87949db93c6276c89982cf248d165e0a0859693c7276c16682cb2211238e09f88e293b748f489382d1253527060e095e31381036606c89da931b01244c649e1880a102c8ca49df83e207ac8804997932e431409d90f0813f07c404f49dd83c2077446d40d981b603624edc0d901be035c81349d9806a00dc0198fe293af37b47088b5e93ab00141288e531e9224e478f441b883650b2347c6bf0d1d274e4e992a1231a0bd493649d393a645fc178917693a70bcc17d926493a30bcc17d9266939f0bcc17d91ec8e43044439049cd8c0250ca4dec045137927260d2802e936b036c4da49c785e2457a4d4c9a9136926e609f89b8938b07ac0f891e49353037c4d441a18342070c4e0c6030dad26fe17588da936307b416789b087b700dc302840f07b526f60238043210507e602781f900f50e6e1cd82cd059e479a4ddc0352de9192e0fa864a83c7260c0f14997828204fc09b916081b3036406a80dd2095036680f80d923f103364cb9093019a407a4dcc1450272432a4dbc04b01c201ea4dad5bd2b7242aa4cbc0d5019e3f4a241c04b0906121c4cb4973827625ca4d9c1f113611f3e09f87ce93630504b0d83129353034484a497592ea4d24137499d844a2d7a4c6c043210d24ce112893292fb034406b8fce91ff0c643c847cf828604dc8b447c78272051c86947bd8c061b4c0df82e68ca7039c4c6464b882a340a051c7ad000e028a28dc26104ce41da1eac0ed096d09ee33a8c868297192c0a5827b1e363c2c78b89a90e86170439f859d1d2a146c75c84ed1e06102c2cf843b09ae1d0445183d50f9e3c1c4258051083623343a0873f0a9615343c88767093e037c77b464b84f6052c2e087431e361d04325451b829609ec78d87430b821d0428d864b8a02233228dc14b04f63c6c7858f171352) (q (ReplayFast.packedGroup 6 0x326457542b598de38d44138c3b0b4a284c54e8823056a380429d95af229e00d409f80a8954f0c5c46997f913ee0e44b7c8ca091a70c5c15084fd8d165f2218bc4a9197e10cc3458587062e1a7c41543178daa12c425784fd11a601ec18b8cbc89fb1e1452a84fc856b1b9415a8cc31425208e4118aa699871bf429d8dfc9983107420c83c6997f1e2c25895db13ee2c4a65ec3912ce10c1633783049947198cb98826a991f1a2c21986770f353176473835716de24346258a18967b23243ce88c30f3258ac9948c5c834707ec0d14a77898e323c53b8675264a2cf4c4098092cf61cba61cc36118712cf62548a779662323c65e84c731a229dc63784f913ee03f46518a8894ef323c65e8a770f16131cc68878509ee58044fb80bb29562d0c59e861b169929dec18868b187615fc27b83e3017601cc53b4cbd997a2cc2428caed10a22d3265ec4af3062541a65acc9d19462e241ae8b5899470d4c1ab8b5499434b5c96985c924313276a008bc699331b6cab64c978ec655dc3838df68a871d0c2c08c3b0caa150cafa4c8f854219dc3458b31306213dc3978c8e957b2af46ee8c9e902b20546144c8fad461a92643d6ed010e500a483d7f913ed19ce97c86732c96193432389072d260f5263bc22523cd0bbe1778db10a7214cc6e94b158866161a10dcd192f660f8410d4187962a061c8b54c73a59248442e292cc98df4b2490885c9258930ee6378c3b0b8a171c9754c6fa44e48a42e1922498cf17248374c3ba5da17249774b31898e2cc42c145438a8627fa5f2d0712ff2477a5ecc6e32cc92cfe34d844c826f04dc6bc4adf952a2a6c30d8a9687331a6c1cc46858d0a373a50ccc2b17922ecc08b8be493eb19dc9dc499582c2045c6e74815902a2f1a1edc00507b6138c794498f99aa50146c441218242263a478d725016e5f4c0458490896b23c461140f5896a03d24b8c59d0b3e13b441a495b943245aa478cae9132a2b7a056c0ad131d13f6b7c84fc91bf27d484b4883a08a44540bf91f290a3256c5a84137826e38a22ecc161174d14be29785478a8e09841338fd08a8f2f647eb452f8a3605e4297826104ce422a297d08f04c646f228dc51b2226098c83d44dd859e089461d4499822217f446f834a8893103c59f43998d3e198a05ac0ed01690bfe33782fe8617108435242ff84120412154c40508164b7a06ac0d523fa035c81540d581b6035482641cd881e001209bc1611a8101ae3c0878b026e01ac36886cd0d7e152c38a836706d206840e68dbd165e33f4abc81191d2d07360e6931d039a04dc035865b0da61afc38a839706960aa42ba8498839b01ac09b87790a960d9c1d5859d1eaa07342ec87331ed504de3bc8137263a04dc2db830b06e6152c2d1806b0bfe306c0dd8705075604dc36885530e2a15441a684990d620e641d6839705fe1fac05782490a5e01ec1f58bad040654740e38d7110a206e44418381313d0bfe0dd80050cb6192438f87b304aa01c40fb82fe87330c6c1e780af0f650c2e09b85b706f60c6403581bb075604dc002865b0da6180c2a5871f0d620b9c9b781bf00e2544c1cb979505ff602ca498bad2bf25bdc625840f149504de2a8854b00d65e7c1a68531026e36f47118e171aee37fc3728667097a1d2c45b885509ca36f46ff8e17000a0f4c6cb859d165e2794237811902be33f47758373301904de1cc822100d6152c1b983ab0b3a3d5475781cd026e3f243bc80050bfe06ec60d870505fd04de00280390a3214540078ed12d863eb409b88f085ff112418585a905fe13747028cf7055e151a1ccc3ab0731176600280390a0206ec62d8fc90a3214540078ed12d863eb409d84032ee617621ccc06b000a00e42a5871f0ef206ec2ce837b1eaa0b0c18c8f6b03e20e647e485190a2a003c76896c31f5a04ec4b8439988920c2c2d482ff18ce34e4372839898c30afc19a883080d70eac0354adb97860e0c5bf48e58e9e23943a64ad98d1660b4245472f8cea62b2288cae110e50c2e6bb8c611b0901ae3bc878b00d501fe133807e860b199c5af42d9804a2b6a035c5530a9614c41d4872f075a0e5c6398c2706162f7c1b48367069a557c45b8807153201ac67e8d3f055a55e416c406b869a0d9c3a28321175a1b94aaf88b710aa3da445d879d11624bec40387092776332c6b38b95129a265c5fe81190a2206e40358ad9060a173467885ca8617309c639854b069a0c2c1b98c77161a315c6378d608617309c639854b069a0c2c1a68c2718e631deaaf88b1178618a45d64c738f023092288c2ad0a2131be3379631116218a46944c618b5235b2185cceb1ac21b9c1858d2898b716a45fe48459c7a36146e7884518ed31462a4854d2e7d312e264838516dd29060738a40988b1fdc3c84c4189da6142231c463185130de2148dfa96272a6c54f8a8902c22a1a18ac5c90629241e37a8b1283c704fc0f144c986fe241a1efc4c907bd2106420931884eb023c13a4a7b821a29ea508ca110c55278e20989e28f8f04fc3e340178096005a1e6c03707992dce1068d3a839703540e540a981be02a238dc6e716e50fee38d83fa90571d0c415473d8e8a1cf24b5ceb112d63c5a548ca91153e16a45494c338092010c85e4c31955e2a940b08aa28f770f1c4f740c184ce0302311cc0b0c4635d2060c0d101821eec144462b8cb2) (ReplayFast.packedGroup 6 0x5b41748c73073a23fc71a84190707211440142e982da02d43c883190afa1d0c1c142e3816a10cc17487dd0afa245417187d68fbb160436a803a8faf058c0b284330afa11ec23b9399311a0f1c017839d2cf10ba60b680b505d21e444fb80ed1426117625283ce888b48a40c0915285d302d41ce82e9122910663ee92da85d30c643a1841910a2074404682e902cd10663a187dd25b615f41c1c2e90e5a1cc44f48166816b05b405a8383088a106461d857f0f020e8422e83893062181c25a86d98db21f5cc58445d98760e842be87810e860e4419f93ab15321b6422e867926be046a36ccc6f02b25fe44448c550db11f5e48389f72b4e01ccbca47a78fae31341ad8ce08d0b222455646078afa4eaa222c383187615fc05a816d16e21f4c3618607076e558414984448227121408989428c0f57c433d8781147a0e449b0869102362a62089c1132e3912163428c22870712141db816d0706121405a878102da10cc5b887d30d761b0436185812ac211ec23b8611103d12160b68433016a1214303980d13ee2a62303cb710cf61b049b083a108f6150a242c16d086602d4242980d0f0227dc25a448596e219ec36083a10a8611ec40e83908237308c60d8d5f0c0e044c6e140b5816a121465083b702da1e4408d87a711a62bc4428c8511505234ec31948890a30ff454f484592762b0c1ae8aec90072a941c08aa28f4f05b405a848508da3282242c0b502da121408d8a9918de175ca88448582da046c05a8c3b06fa15f461d85a50f2231bc0ac82e316122114612881b06c23132236c8d3184d02d605a816d023610661db838395e22a6211acb5109b62ac205ac16d08661e4411a816d02b2046c24b837d016a0e242d28791070621145d6888d11864c4c6128b3d1ac2315c5598b0c870715f417140b582da1e44219811b046a0e4419f81650f220df43a1847b08ee02d494489f718362ce45a483d1169507566928a3908320e0c63e411b82da075408d8791076e0a4cc319561088b226c6504235ac5e160208dc16d03aa0edc11a811a883328e466b4235a78212940ab87a682371e441db829304421d0c4498a132c1210ccab984192c5e618c2c0956113ee11ec11a9289268e5be408d41d582da07542228c3b0afe19f4233874308da5894aff843b07421e444b495d512c2123cbdd8af505ca0bac1d089a904424f044ee95b1051e200c427898114b911160b681d50f2230ec2d2837d12d2111433284850bae2eb4428888d184d278e0e08250890b07540b6879114ee1ad4637444582da07543c88969187615fc1d082210e862a9c0b185d704224d84bf486eb05d64f0422284852bb626f44cb89a92e36236c4f195b1269e00d401c9142954f2a9c12b820d07212a9ec188c6f010e294c35a4a8b86b20d7c5c446b5aa2a2b445a4835315d107560b687912c5e1d0c0ea867d085a160423d86b52bfe0e420eac9152c5e284c4fb843306fa160423e847b08ee07542eb9289130d07561c881d514ef618c1724a1381da576a4b4c4c705c524560b6879091a72eb41c08bc291372b6c6134889ab6222241138c672055222683882272b5e47ea428c8c5118621543cc8851056a4e0a428cda11b9a37cca3d8e2c904f581c3ec481f9836308c5d689951abe35fa3f7d05720060bd4821457ba516493c2bd822325691f7696b85c52431192e8cf82fb24f5046e92892b7232249c408d913c8c3323a44408cdc8af7463c93792b52276046c927453f8292192a177c2ef0a7614cc65942ef995a14e465342b58dca1b8c3738ce8843722243b241d585260834c69825082db0ad49e281d50a7e0ad49e287512ff227dc15a87510af630ec9e281d50d1631bc3c28a9d043659e41778a832966085c14d882304fe1b2c1db848703f605b2177c619153d086e3c5815907120e84541861905de2ac45f282272525075615a93c50ea21d0c10d82b50ea24f14bfc89f703a91b665f28183244d075615a87510af630ec3ee86d9278a31bc3c281d515391b66a5986c309f107563c58159150618645588b21169e136c29c80fd17ca489ca5782272b5e1a8405d81d48c3330ec2d2878b0d0e2a2c5478a9b0e0e35aa2bdc4a9056a1d440b187430af61fbc21983988af70ad43a893c5120e0ad43a8847d104611dc3c584af0fba4f142bf85a50af6125c0b181650f0a2a0c54e86d90d0e1864b3c802f07d20f1a30cc68b06fa207c3b2866519322cf4587457b89520ad49e287512ff227dc15a950108fa208c23b878b0d16169424b857b0c321b62411c21707125e7236ccb0116422d3c29c940f2a3d186634f8a830d0e1d442bf85a5098e1d0c35a86632ce20c0c0d184f92c02186436c89690ebe2314461887d0f3251b457e953f15e515ee3c28a9c856b29dc15a88d30a7d0c96603967a862f06048a742b5856a29543c2831718de30ec15a8325191e38d4346829b0b4a1e2c58a88510d9215ec411882b2d06121ca558ade864b0ad452a82b5062e29dc647878518de38d461d85a50f162c5425c83250722317465043258e722d345768b1f1622327464b86fd0a721b7c4618fc123be0c9444d42b5862e30ec53b87430afe2a9cbf197f913ee30ec2bf87432fc60a6c12e878b0f0a0ad43c28c6f1c6a1a3414d8c3b0b4a1e2c4288823194257cc049891502ce09bc01481be90470df4618866f06ae)))) (q (q (ReplayFast.packedGroup 6 0x252c81681811fe914ce28d817f0a8d13d6a3895db0166022c51d41e581a20792134c26704d24982061d37d01850cc62c88330862b0c5494144d5a39a44bc0bc905a82db16440b644b7885a161a25ad051224205e48e3446fad96302a22bc34b06f510b63a1864d0caa10b4c0b443f8f8e1f3c87c443d806a53b421f435398022eec1a98b8c883b03f43d54419800a0f244d643fd8fd2161a1f4d20721f60b3c8f543c1806a00cc7f543838d7e1b4c36888d8869f07fc0de4341873617244ed41919fd6064481841718bae05c4529432f841a5a5a18bc6bf0d8e1cd218ac8712486267482d408381060e52188c04500864222174c64d0caa1a92168c11b05a10b8e27b841d2a0d0b6e22d814b2c4108d614d97c2841f27f4be441fd8c9e195c35241f98e8610cc10789f4824b0bcc09241a39982581208dc9e7069e0d745e340cf8102033c46685bf1f91033e04084a7019e1afc324875903fa3e0a067c08127b200141e480cf02362794c06846e82373e0c25386bf0da219243ac98d113ee068c3c5811a83471b4c35f86d10d9a1b1c46c81a31f85033e00283c90d7e19243ac86c7019e2794237827b015e12943c883cf0e69033e9ec86bf0d8e19243ac8c87019e10f43c840cf8cb619243288ddf0542284c35240818102033c11a81f9119a1e046058ce706622f6a11ac1f9119a0204067823503f20b8c0b281632fde00bc21982bd28de268c5499321181a2f6cc0e8b8e83f3033c04092cd088a2a4a0c1c18305b607e2126c2111bbd08d60678235049a0b8ec3688cc849b020411a80cf162e2a4a11ac16b0102033c219858109aa0932067c081019e08d417482e2846b020406787810f0a08d4188831518d62cbc6bb8dff06aa057c8ea431582da188a188c081019e0ba62df87810c0e268a11ac7810c5e188a067c5bf010208d417180cf0e86589450e8a9285c71d442df40cf846a02042df8b31162a13540998c0f181a2fa45de8bdb03fa20dc0674235a78208d40408c0d15262fa45ae8361259248448c48509257e11dc18a92c485b7060c1af83611885093657b8a92846b02042d282350b7e4f14604423582b202040698c0f181a2a4c40d8bbc83fb303454983591779065650b81fd12f9033e9649211028e48448c490b5019e209c0ca41fd942e0d641af8cde83f32b2c1ae8aa8830731b4599835b19fd02d61f483e700f25c62040c0b501021e043c281f91876060c11a8a1d0cba07f437a824d09ea1f8425a423598761e04339891b03fb2c5c97781a3834614ec2998b1c830707e404080b5046a0b6c171818313ee19720c1cc730f024b9491492ef030613dc0fe42e398761e1420e824d27460f92126c41d2c964be425b80bb0782191cb13423583f230ec63980810f0a1e0405a969d0ce6246c22292e525de07f68a984df03472c3c29c8b0281b7093404fc0ed03465f4a040c0b5013e07e404083a107621064639891b162e4784958915306460b345448bb71509020604f81f9016a0204b2d891b162e31cc17191e12452454c95880db01f60b342e84187830e4302040c09f016a02040fc83a10762106448d8b17233e4ac41798a868347532c2264081813e02d40fc8c730346106448d8b1705c64784914919f153e0c8c0408a89070a55f454141a383f2027c05a839d05c6246c58b922925de467c9588a8f11aa036c29b81f12e75044e57c8f16813f4f0405a81f9013e27dc16d865d233e48a4977915302724dcc3ec87db0f921efc45185332bc9027e0fc8c3b18e602d4509845701da027c0d18112813f30ec639839d074224fc04f81a39236111204fc2e30cba068c8cf922925de454c9588b230a7614f404f41f9816a16fa0c3d0bf0b92425a0abc317244d044e20c8c3b18e612a425281130f220ec438f818702ae01ec0fc81e103fa28bc4e28be1062220343df82350b8a454c43f919e822712a408983b685c74a5494985c523f90b6e83990710b8a40aa11ad2ad229e21fc8cd41a3a52a4bbc958915325ca0b3426f89b282db0cbcba6411b95d22d241ab8aac822711743c840b5816a29540b68a98816b02d411a81a30226046c61d839d0afe0b6c0b281632cf200bc17489f685b7046c1d88781187615fcc1886070db1046ec0689f68227068c11a8781016a05b43a18b710cf61f4caf886c10d860ec41ce8543007627dcb12811b18de32840e881130d59046e3e9847716e21aecaf8878108f6184408d41a385b6058c0b2823505c602d40b683b1073a59e439d802f034631bc34282e98e865894bfc86791742119c32b8cba8347058c0b2839d2cf200bcbf7836f09a64eac39d966b076228a444e878108f611f423b9393029a0f1c541988d1742068c1fe857a85b70b6c11a42e3816a08d45b886c300760b6e3c08b12846b02d40b6874305c631bc3c883b1073a23fc18d823513ee589435a951103a259e40eb822d199e0d7c642423585c630ec2be874302da1e4405a872d0e621b5c1ce8ca1063623fc1d88c6f05b608d4b3c834110a21a6413f939303b6121c3084235870608d216dc2e3187615f43a1816d0f2202d439687310dae0e7465083b110a20744b1282db04a10b8e05a82e3301a27dc17487d712291176255845c8faf0c640b1816508660ec41ce872d2cf200bc26997ef198211f423d83cf08ee4e4c255861110a2261a174c2e3016a) (ReplayFast.packedGroup 6 0x1ec45f824907560e5c39782032e8e02cc9f6802503bd093e3c8868b06f6093c56f82e301da5f22171c7910d161cbc35280b3004e0b8a56fc791103f1cbc3ca413782d604dc2de85490a9a1e442bd8767156104de2de816b0b4a1e4456f86a30d4203ac150829b01721cdc09b8c6f103e37841924adf82d61e44558c72f0b3e2952362c57b0d161cbc05c80b30cee5f24012802301125afc23b88310d8a14aa48ac88112290c9e1338261064d250e4c98ab4879b08b4946927124a2464485b92d701a20f3249fc93f128527ae10894ca87d30fa44f5918305ea49a24f4d13320be05fc90643afa02a438c0bf91aa872b27a41d7409b930e026c11283952101261e7e680831fed24464788ab1130e05e47ff8fd503ca40fa167c911059e42648b881e524552446867907b03ca444a09bc911026d1ade868817322b904de605813711624bec35b95771af5297652e817d030a437252ecfe902f6403a1f4c9eb05e60bc48b9418794ba061c1f44adba3fa425c060921893a327445f09180959701fc57147e9a2a60614839453387520ecc4fb407fa53e4a1c85a906303e201fa0a0c141028a2bba0a0d207028243ea193c533212100360f883210fd2256c46f96d705e600341934187ab62061c2e4919b24ee0794956499b933607fc45441fb83f6029255ec96b2f652ace34d809e915319dcc264803900660544544ab1a19a444483c81e522312aa6865910f05f6448a49fc93f03026082454c8a923fd2606a4180d701a23f5209bcc0b2b0e04da3ebc9110fae173a440c26113010756356888103a9263e934928304c642ca439c27d18d25c923ebc873131e1ab497d86db0fad1af604e84fb0d7a5cc2440c30711012a8e1af8abc829305240a0913492830504551488fa58625044474aa784c2260a4f0c72f0b3d115e1cb8456806f40fc888817f23dd000601a8037000243fc882839520e9228e3a298948f8f0a3c9a787fd080a102c4f087cd1146450209ec7c70279263e43a88730f324bec3a687d7992a1f5c4c793bb193d2a961339482954704ec8664aa195420eda4c1c98320392a3e11e824f0cc5248689b929f1afa248241bc22d106d241e831890723a929de94f912b02f6472a538d5d51669285e5b881c1142d006e4dc8c33030e099c00d8a518b921e5e8a7817323bd006e87d9227003600d43cb4a3d8cf619e4bfc4a39a29e4ab492b8a71233528be208840525cd28a64ad8405143b0bccae44a17abea569a3e7d14702e647621f4d09723e645ac90381e523f900668b583e9240e43ec00c9218887f021c9a597f92c9620ba09ec7cf087e04f48624a0f8826105420792e0814f0ea43cf8abf2f2a0844ba04007808e0114003916d1ffa45dc053917493d327a47f8817521cd27a60bf81732031260e4c18fe502ea43624c1c17f02e6402a4b4c969234525864b089e883c7078c4c18a0e93cf5eec528484993ce483a3eec035006e440a39bc7370fba21224d6c9ad22c5283e9028141028a43e2085c10b2135259e4b3920e940b011402190849407482c8e68173225d27e68e9906102f244d24f4ca052419279ec6191d2938f271c8b049dba19a45640bc8ffe853f576c14f97f8938b0d9477d48a9915243c24d9c7290d5926b6866817f1ffd26768118c7723ed261e8ac908d03ca46ea49fd0dd02ee43c2165c37b13de12620c8c2cb096a46dc0c8893e9303099c84e497dabaa14aa4bcd1d1226605e482f4191832208948db496982f643ba4b3d13502fe41824b0c96102ee06048724961a35a05ec87b4445888a4b32379c6f31b99209e6058ce719511fa64fb87e911be0eac413494b8092010c8584943a38e44840b991fe928317142e1920c927f0b3c5af8605226124eeb3c8d2c9243280c6498c8092374b2c284918a922b4974853490782f244da177d227212e099c17748f1a232411c0bc91be91b305542ad48d5ae620de2469c68d316923465708920919714e446548a1a29e489c0bf9070911f4b1c2e49212911306bc30b487f835215ba2a2c4bf0b4e1512438c6e11195181e30384bf111d21a643e886490930d6461c48458d0e157241bcabd06be0d6463f46078c0e21a239bc7dd0e6e338a3eec35b06a20d7c62744db8fba136c1af8c48904f099c52c45058a0a142c8c3481f9dfa3b747bf81750b92396c22d8f78903b481cc20912a903744ac903817f20b12036361988890074144bed91fe8fd309cc19994588fc71a2cb92945511e11f6638387d88e3719b438d47dd9a360d6c63d47db8d260a0a14fc29f1935184e0eb86128fb31bf43848d328faf50044c7473786a20d5462347018db61c0415787372a591f2612a837a8f7f4b0495e850723091d2e1c0870905660d6437c47379162219c45b8737097e30fa37cc6292faa1be235cc5070a0a465a35bd33910ce1ae4321c15f10926122082c15f020a18cc2b6456ba9861f8c2ca41058e9622c4433815f0ada15ac32186b702091ae665b86b91a6d1eaeb3c856487071b1c1c14583802a160a2a1c9f90a85114605c934b013e588422886750116119a36cca0f24411ad6ab088a129a2578a342c8d11e2919ceb7f8efa8cab09cc3ab820086e30dc4ace462f86e22dc2311c7812ec5181e316874e8ba33c64759817f1cd115ee43d96948a8f25e44b3902502e63fb22a1d0f1204205e48d245379282)) (q (ReplayFast.packedGroup 6 0x19e00583a9076614cc8aa8200801700042dd800a807b1dbc1db400b8002002ca89808f0182036c991803d01d2565c059867b011100f60058001007a023c06080db02da0294033824f18461e9c39489f880cf544c03340db807a1e42052c82f0f6d023e01e800b278e544c00098310aea0b6404797972eb603040528a170f2102960008743011e002cbcb951301823904b12822101d21edc2ee975b010e0b642ba857f007a5a741bc847b2bfe036c1d180a512420f34116861906a22dba047c001007a002c06083a30aea11b4571403d80164f1c0008743025e00f407485dd033229d4030808f029215cc0bc959729961d0c1218db72f6505e6000812f007a002c04784fc82931d0c9ec842d0b0e1a2c664867530f61e6ca65408f81d2544c1d6808f036e5c2433b8089804a0224b75408f8e864f6434584a9199100f63c2812f00164f1ca8980010182093c01e873711e20f040f8820f12f2037c0a480e30bba1edc4a089f90822023c12e9483008a276a047c1790192023c01281bc82f329b476d408f8192023c013868b049e147c1f1872903222e5a0a4c73711e225e406f824f03e20f040bc823b008605244fc8411154a0e8c26a423b8e6e05e448388f112f2037c12781f107824f1cafe825b0a3213b44a08a050746135455280830816473a0bcd0791faa05e4846420f807a0304097800b08fa1cdca20815313f2093c9e395131026250447881f1078228141d18415041e09744c0403d8182002ca898251007a377a107c24f09aa26cc4fc412f825e002cbcb80010afe544c3a183ad1c82083c11d89f4841f002c0979797075a22a4005812f09525d6a097c2d9000215d4c18800b278e544c09780c10f0a1cdc94f81bd041e08e41f1924b226e4a1c83192bb258a110426e42398cea6202107c00b018204bc00085750f0a1cdc23e83a3159504be005812f075a083a097c00b000215fc3a195130f665f8cb3786770aea062c2d2849701821e1437583a32cbe2b8c3eb8619045a2a8a060c3ad001700040058575025e03044bd881a818300040058575025e27dc060812f0002002c2ba868b08661d0c27e847d08ee1b6452c881b03e203344fb867708125a6c11098f50472041c4ec8997021504be000800b0afa15d4c1885b70fce007c0979795301a5fe40398285019e0dec33c93ab07ca4f4a097c001001604bc3f3801f0aea16dc1cd80cf0f221f4c2ac412f8fce007c2ba85b706ee04bcbca82850f0a0dec040412f86ee1a2c2198743151e04ba1bbc575000a0f2413d95db14265d1c0398db70f6104be34587e7003e021c2ba85b7076e033c2ac82850d1e40441c8400b825e002c32a8790801704bc1008001001603063c2837a80171a2c0918273144a080421985b70e8608841bb823909fa12a4257847d08ee168c066854303e20a3c3fe87e5001627641398201072e151cbc983950abe13b409a810b018211221cdc3770f2104be0c780010b6e1d0c345812f095212bc23e84b108ee5f4c0598cc904421e1433b802500461b4400293d908623c4c25b86bd007228d42af971f038204d400789bf039a042a097c785000216dc27e972506f61cdc4d4893f0e4625840f8872f127e5c9405b80b9004a008c0378285038604bc42487dd140a14fcae3839a8a2f60444be44eb8a2e13aa25bc0ed061e4f6425b47238e4625a40bb818121b5042e147934f0ffa1f94005c0490086002c4a5810b20f907b60f681f113be07ac0b991b48e4747dc88c8173237d1c062e491c32239001e48b80d9051a520c3fd87ad000d061e116818716f11b1634586a4896b167c056859c893f267c5e942cfa3820b3c2978b6a89032d645b48b5702c22d92123c0e91a0107967a18ed11d0e07947b5407f848e03ac4d79817085208da000c0010b7e1df43ba807f184510c674d8ef502e63b5a03fcbef00fe309218ac3950e52308a101c09d0b3a1a120eac725005e5e0cb34407f972a2f0c3808bfc800316f400081d50f6e038c07880e90a2a0ecc1d183b5075a05ac44c831504061e144b8873700fe4ada0eac5bd03a91016197967c862b27f44ff848e849f297425a42039136093a0eac20303a90b8e44d87a70629093e3d384d483ab00041d983a3076a4f1ca8983ad02d61e4412781d50bba148440980e3048610a44ff859f0e6e241a0eac16b05c6167453b8907305e2b8c39b88d303a90b8e0b5809d0e5e167ca848a77120e08f457184310e6e5f8c0ea424f8f221a2c00083b501d21774127869f2d7e12a436286cf302d093e345872f2f92565a11eceb11dda05ec7c2400180021dd4101c785031d006e61187230035063e6118bad184e05845e1401b984e2dfc5ca818f178500060b580010b3a09cc101801b1889006600c8a390b92268a00dc0010b3a080c1d583a906f60924475823d072e05ac34591c502821a144b589772c4a2a3cbd9848108e633244d1882f0035080e000859d02d62952000c16b0002080c1d48200840700040b5820307560802101c00102d609cc0b5800104020dec1108c450b3e10ec4b884a901b2150c1ca812313e207c4208828f026f213424f4001800216f43c8400180020ea41d8816b1561000609b87f7026e0dec124822107560e5c0b58791049e145428c881f04060384076898d11d6265c8e289b900022b6cb6084050f9d080e2a4854d0af6) (q (ReplayFast.packedGroup 6 0x5265b68bb3176221145ab41318a1e472203ac3ad000609cc00083970bfa0dac3a280752632167c2ce883510f619d426284cf09e6318424c85230dad01d61d483ad0006150c1d58123072e151c13980010bfa0dac1b485bf0ae201d432786750d3e0d2c0e189f10d860afc4ec8133132e04c412e88230152121c02480450d6e290a098c9f1082609cc2d181c3024607c4003839509f61ca41e48b9718e2052463c4007824609cc51a88f703ae2a9c00340758b7e10cc34583a9075a000c2a183ab02460e5c2a380010bfa1d1455a81a102620fb403a806f026a0e540eb8091032e260c066832705e2323429c8ab6834300042df84330d161d143318335043a2ad41d6800304e615c41d48543072e0dac1b481a1072a151c3948c71185506865358559059613bc27686d716360f1a0cbc729181506461858362829338c40cb8e3e825f2e046158b65108a30a2060d6e71c9a3bec0c28e92812b02542bf81688007000400186d30cb603041a183ad0182000c369865b00020d0c1b58745025e23b420c847d0ca21b1c2ba9763000a0f2441a879107560a0c35f86d12ac206841d481ef289e033423e84d7087600141e486d10d7e16f423b84ab094a052451a84fa829301ec0ec81352dee0f6a097c3ad2d35030600180010f72000400186bf0d8e1b443a283332806068400283c90c425b9c4eb40b3874627da001c0b30aea00040a48775025e4f1c00180c10b7e22fc9d193c3113a062ca2785a50ea61d543e1817911921e740c88599311e125c2e789a2832315d42df88bf031616942cd84c509f614c42e6846e82f324ac10d40c1a78e15d4bf093a3289e1d1434580c10cea1df4bdb802f106a10a43e182bf2cde01fc1f2414181aa0302097c0b30aea513c0018001025e05040a4889d0eaa1f0c49588168293000c00080b3025e1e443b688ed00024eb401a4141873a000400180b3025e25ec401412f8aea5f849d1944f0e8a1a2c06086752f6e00bc15f80d50686198439782350efa01fc25488350486105c1f2407f8b7e12a441a807f048503563a2833f2f6503063c288ec8167000c05980c1076a00041d1951301aa121cb378489042e04bca4440d580020e8ca8980d5042e522413e87db2601035606a889d074624ac57140d580020e8c3c880d52cde0234a4485bb112d0356a898001074659e43c880d5037a0eccbd18ae32a224a7c943913720c642d49258d7d044a099c61740d5aac2578c12840c181660ed406080b32a26000c00080d50d1a208c10b9489090e04be13f86cb29564c0206dc35f06c22d5206ad66f00021df41d996790f0a0934a8981d71596136c571822d11d20d6c1af8c3481830e8c059c9f700070eb4001407f89e61472001c00300020dac1b48035972a304c5b18c25175a25ec156861e8067116422588a2801b099c5bf400380020ccc19c836b0e8a000cbb1945900fe0eac1d4877d14b2035440d81410b7e07c4280803314c60034ac88487020e28a436c400d80020dacbb183ab01aa29641d48333001a5c9c0838521145e00d203fc00300020ccc1b5976306720da43a2857f02c60eac1d4839914b2036440d823914c6104c01a80b300fe228439485c9093e40aa03fcc0b0e52228201ac81b03e25164000882311be003402182672e3e209c0f188a1154a172416a400380020ccc19b833906d61d1400193a30d160eac1d4877d0b7e5ecc476945914b2206c06a814103e200cc531803509ee542405d810705d2564424740358a025c9c289851512b613c436c82a9143900ce239839880070004199833906d21d142ba857f02ca058c1d583a90732296406c823914c601fc05981e309ee580405d86d92f1a0124001803304ba1a3414b89d9015100ce064806f2dd1000e36c804903c6206c0f8945901820a3405487fd006a00cc00187cd024a3f72060d45904ba0984064807103ba220a059c57514b2206c0f88a6301b20004199945902ca0c84b938997011e097470c868d13260a3420287fd0ff227643e28829124a254c1838386811f03242db828480ff08e4006971f09ee02ec121400da8b2206c4cb800c8063480417a91f08037009400e8023042620c2005c5bb0f21000600583b5000216ec000800b0062019c03f808f14aa006c5da981280370004005803100ce01fc04782930762006c49f408f94aa1d0c15098130b2619d439b8673064901fe00580010062019c07598310afe15d42be87e72f8a576c00f810704820a841d8808f0b721db44bf807e811f0a843a187910fa603cc5b882370d7611ec50698110a2e033a033c2010aea27da018c3ab0017002c033824700ce002c00087430b4a023c3cf80310172532c9d383a914aa4c8c39b86732c421a043b680778902286440a866f0aba5a1c55c4031800216ec005879f011e019c000874307522954018879126461d5407980b3302e0094b4697ba80630004047800b075229542b98723073a088403b879f00ce1d0c3c2867701b60ef40608961135222a40ff95e103e6104c18f8031026a26f49a780350a36247a060c743061e1a6c06085b7147d036e10686771c2a5f8a03bc07700f20c7a060c09d11a9023e00085bb031e019c005879f2f2a0e741d4829f010e0b6400085750afe1d0c3c284a9140e0f2400296252fc607ec4cd8837256e31bc06940898792001414284eb105d) (ReplayFast.packedGroup 6 0x34e32b864f000203f4139876b13f502fe0f8828d28160c32041c14900ff312c2648bc8805700041b3802b22aa195c327837500060b0c3c883970a8e0ea41d58543024607c403f827513060984041828d0ffa203c119897303c602d628c8190810711f406c407f80020d9c015915506ea0e5c1d581230752150c0f885470f22197c16180cd00fe097410a821904fa0a3402787fd101e025405a80830ae21ed42df40b58246150c0f886570c9e00041618523032202ae1ca81e3017d020e1618123101e0254066854303e20d9c07e8985083a5ce44ec80d30a420e540f1840706260ebc29e80831332042a04ac54303e2265c9ac82f31ff2261c0ba817f218501fe0008367005645541ba83970756048c1d485430a8e1e44330865f0006169404a85bf0b3e167407a84a900fe131429386cb0a4200d204ac00106ce00ac8aa83a90cbe000c04a809b0d96148c173826b004604ca053c8110ffe0a3204dd31908390256015857100020d9c8aa8375072e0eac09183a90a86151c32f8003069a169401a86cb0df60b9c0979319012a1ca41ca4095833e28d40df403583e20d9c1ba834d130a0684473814905e6026a015c2730cae197c327800106ce0dd400197b705b2059c10f80f7020e09743c8829b072e0ea440d802b08fa07f2015ca5903e25164066828d0ffa1f34092895a80070dcc000c001000600ac30186490da6196c328803506920d0c04a81c32f8a6034352839d12fd0256015865b0da6000401a8343069203cc643876f07421cbc3c84081800a0f24bfc980d13c900d6000836b010200d4040802b0ca2196c369864900060004310879108ae6034352408186d20002015c001000600ac04a8081021e02d4b0f8157014e1e14055415781d60e8455f410f8002025401580812b3a0e8c3c2839d015725ec49f409581020dac0004081812a00ac001800101020e2c9968abf01565922040c0810f2102d607483a3157d029e1ce834f014d020604080b5021e000c000874508ca0c94397410f8f2200041088081000602d4229810e816b02540158001279a587c04080030e8a58942d2859f0b4602d42b8837d02ae320c0db9597017202dcc0986c3057e26a44b0872300e601c4037879f004e06f40eb812d127e07b44cb89bd07c613ec142841b0a0256dc3e381a1032e0d840bcc35b1731055e3c88001042202042cf8573021f1d144fa4095800202541b480358efa00d206ad22323b605cc8a4409580021d143c880952f660204001809508b61e441d581fc812b00ac001800106d202dc10e84570d86000c01580b9016e02042cf802700e615c42d183e309f64c641424081810200ac0018001012a03541c58abf015701cc02f806f015603a43cf8aa081ab0254040802b000600043a287912f6615ec21489eb0f4659cc1538ab0812b02040158003000202d41c583a1012902d69969648812b0004015808100065a543a887450f221a2c66480e91561020604083a90efa0eb4015897b1039020600083690056000c3a29625075a1e441d4839707562acc63a848d0bfa208c05c80b700e201bc011808b07fa075c09685bf030e01d628a82428057000c04380010e8a00aca8980e92eb65e5c4f5836900ea02542ba82ed2c425f8415f8081271902561b48b7107462032040c1c1073e230203ac001000600acbcb83692eb619f407489eb0802018404380750716537c08687a50eda4da203ac7910002000c01580e913d6314cbad402b800600042d2807506d61dd444e8785012a5fe4bca980d0cf2592c038805f038a00ac2ba85bf0f8622fc3cf8179118a21f44d08c23175a09c41a08870805701d4000836b00060254bfc964b2f2a01bc02f80730cf210fcc0687750eb2020435d86c127a60f94aea802b18c9025603a8785000222743ba836b00061d142d282110cf602542ba82ed0ea6513c9d197e10b7e0afc08785130f8622fcab081790742231412988070352070403c93c31076308c5d6827117be25ec370811905ad025603a867b000208443c2877506d6000c0438b71195e1b0cab0803b29660e8412995e11342025408393c10b6e05a204ac67b000208441298021195e2dc436086bb0442000c04387452c4a265c4de80d5135202d40578095010229c42954095810e5484b78802d0052604404a8a06816b576c05a882f141e236c63795b102ae308c9a78add14290356509847b089901d600180010e8a589403a879107161db406a97c52f2a4e4c038806f0f3e4d5c1db820f2ea21d14bfc83392c425e54b1297c5272660341428186841f075c2dd89ec81ab0da4a6f829f021a02549cc40758006000403a820f2ff25f14bca879f01aa0eda107c00300021d14150821109fa2cfc50940758002000c3a2833906d25eccbfc400380ea1b4c00180010cb6596203ac0750006083c10d950f12f6093a10dc3ad041f000c107820083b3076417982f11ffa455c0ba915e83b3076417a904123e205d48de4213829a16e42ce420f80ea0ea4001897b0a8501d63be8001000601d4b0f8745049a4f343c2820f2a260e8ca8783b503ae06f41a28347057e193c32b9885049e53c4167891109b623a41af835b16cd083e03a8003040107ee9e785be83b34594800817522b506860d087030e1230aa0d0cbaf0dfa2eca0cbc12f02920c1c5aa8b9117362e6433586dd271d))))) (q (q (q (ReplayFast.packedGroup 6 0x15c49d3868b199203b41428243017613ea04fc0eb0542532c34584508117000c52a80078116001a04dcc0b19ce177a045c003000200ee0a885d703fe0adc1ce803b2cf206fa003c067010e000c00080fd0dde45540b58167306258942be801f057602f452981ff000e026c2b38975073a022c1208af0811721cc045409b8ab2033a003c4f91116055400340958c16288a047c35506c22f1a045c22d16da2dbc5c281611701019e0018001040227dc033808b1276023c15080fe811f000c4fb82010f0a1cbc476408b82824552001c3ad00050226b4d87eb0d09020e3288649016901deb4d8ced0d0900d62ff860303be11f42d7400b80163be409d8eb6801704e40a28ec08007002c000836706e60dd400183a90f2216f42dd816b040628d43de400b801600041b38375000616dc0b580350a32080a01ac3ab00060e5c00585b70752194432486a50ca2196c2ff860308fa12a4141879503be07947aa400b80060ea4000800b06e61b4c30182e72e5a06fa005c3ab00060e5c3be81bb00021f642df836706e60dd4328865b0c9217fc301834d075201dc9ec86a50b4a11f40db8283001604c40ef803480ef000c32886490d4a000c1cb877d0b7e0ddc000836722aa0ea400780050072194432d85ff036a11f40e6898d0506277446f945914b2265c552407581e2177423b87b70a55000e1d68002806b07640a4402b884e0f5a00cc0470086244c84f85c92141002e3a48082800f144c2af40038006001c0058741005600643b6962080330004001800b06ea28c2001c3ab072e00ac00180072e4a002c00080190efa1db41b38283025e25da00cc00b0e82001c000836701fa1f9c3b595e680170eac005400d935e07ea005c3a90006001cb92802b00020d9c1ba834d01fa1e4400581b7001a114c00c859d0b7e131403a9668803345543c885a50a3e4e9c3408076801b455400080fd0b3e168c05c80b70ae2009c98c8073050a5a82005c00106ea1e44015800b157a00041ba83970f22002c33a802b0006001cb92874906ce5e54c0687e714f61bbc9e98071020e597c044818680170e5c0158003000e5c9400083750f221d2407e97f9017202dcbe991c5103a022c4dc81f1001616fc121896b12ee145428e85212a0a0b7400c400b9372161cba6973d099a268c6508a5105dd001e015800106ce0dd40068397000e1e441d483ab0eda00d4005859d011e09fc04a804b0daa0b9c0ce80c70e490256000837506ce00341cb8007011e002c2cf802b0f220eac3b6876b006a012c3a080fd0dae0ae415d842b0cc6117c0638482811f00041cb8367001a45540038156801700041ba8007001500d68aa828302ad001e000800d06ea001c3a18c750b3d001e3be800106ce00348aa83970a8e00ac1ba800301fa0b0c1d483ab0a86048c0f880950ae600d41cc80d9000e0974346827f051a1ff4407936f13b20b9c365808f2e7202aa047c80f0a8607c44cb93592bee0bcc7fc84870d6d001e000800701361b2c29180bf05cd001e2a18547132e1ab4bd9931913e2048c0f884130e520e540478a35004a06fc0034095af66167a01ac00106ea0d9c0069155005603f42b88573073200d404d852303f619d425985a30176155427d403580020d9c0069155072e0eac066802b0e92048c1d485430a8e000c16185a5012a00d429786cb14bd0036015800106ce0dd400180fd04e61bbc1cb945907520eac52c809f0f221db43b595e702ce0234049800d11bd027e139881b013e05ac2bf86ef3062000407e82c30efa0e6406c848d014e02340b3880b2bce0b9c2db80bf83f61c74323848726de1852053ca5928b21d2446f8267121602fa04fc9732e4e078a015c0030056532c037805f0cbe193c32b973100020dd407e80d3024a027c084810f057604b204fc00106ea00ac05380030cae197c327987501a6118409280f5029a532c02f809f0a6a5cc406a83a9021f1dac0c840d5827a5c94000836706ea03f436a82b905ba59a410f88390426268c12e831101aa02a408741918cbe03f417386d7033e15c4392859c829b000ca65806f00be01cc32b864f0cbe5cc4330800101fa157cb9e841b0f76144a092c0030056000432b865f0c9e027c29a837503fa1e42087c70123f5034e05380030056532c037865f00020d9c07e80d3021e1dac457410f800600041ba865f0cae193c0159731299661d4053809f0cc2119c1b3853501a603d4087805f00e25c941d4876b024a0ae44f7821f077e0e9a092c6570cbe027c4dc864f0cc261d423394cb00be5cc407e86d705ce0f0c0cf81d50f6a268c0a68a51244d043e02f882f01120f844f740f58cae193c32f97310cc20d9c1c9838d194603d2069c64f0cae197c04f866130ea119ca65805f00e65c94b98800101fa123c65d880b0a3a16fcba6882b11e5029e001802b299601c432b865f0c9e027cb9285352e6200041b380fd05b2059c10f95e70cc2195c1cb827d291a183c4ac402b875600041b380030056034c8aa810f0a8e04941d48543014e09d44c182f11759029e00083670056034c8aa81250752150c3b5865f01fa029cb9c831482eb308c29c8bee814f033400083670056034c8aa810f024a0ea409185470586055c12e80958a8607c4053809482af151c097cbad11fa2f0a092c77d0055043e3b7802a821709ac07aca47043d) (ReplayFast.packedGroup 6 0x135c45540df8756037a070c13f01c1037e3bc80df0ca201b406985e30cb60e5c07281f704fe01b4035800507925c0407189a50bfe18040368de9168a00d438f951710a2292a072c6c70da21b3430186bf1b92270206fc77901be01b42f1806b19e62c9206fc7790da6034c32d82e70eae115c03685e300d600d438f86590da2037c26b80e50b1219747b68f3113623aca072c06d0cb6192412a806b01c65d1c9d385be81c7284403640e1828a3a7206fc65b0c92095432886590d9a293c2d195170e41034e399806d80da0c5a05dc5ff159a2b3c1e88ad481633bc46f68e2116bd025e12c80bb000901b605886c70da21b3432486bf0752138403680e1012e0ec44ea409784b21b4c137809d006a196c06c878b073a034a036c06d012e0ea436386d10d9a1afcc0680df01c307fc18c89c081bf196c3248d8c81631e0405840d9800a39644998f2281630ec4036809707525ef432d864904ae1b4c05e826f013a00d432d878b073a02c4069c3432e56189c586409780da00d40698fc31e2a3abc04b86a30bed025e004809d006a00147e18eaf1dd6103426f809711ea238a06ac0091dea035c72640d38f0202743c6806d019a00d432d86d30b4610ec18c83a906920214a0188dd08b90346b8280050792194432d89d704fe32d472e81cb1dbd02160028efb1efa3a7c76d8e5909be1502036c06d2d6e01b400283c913ca02743c6803501a101b604e878d00da1e0404297632dc9021618c87810752027401a88fb01a25d8c2ce84190156110c0ca80f7010901b61d8806c81a30014c668b0680db3c74328865b0da6192470980b50f020c6471783a9073a1de4b6896ef069209fc0dd825300da378465a8a7880db1e34522806c817b180cae640b580123c2406f8ef481633df42fb8e9e810b00d438f80051efa505c74f406d80ee00d438f800500724bd4a0888631e1e01b4a0a4081816a382c0f58f2080fb01240218e8080ef20949b5406d800a0f24b5840358f1a01b401a8153288201b439986d300ee0b94324865100da00d41da86a500ee1e3400283c90cb61b4c30195130f6e0e8c3bc81c101c603a4077834305060b8a03bc3ad006b02c401a80c101165ef47c18f1503023aba01ac6590da201f401a858100da1e3403586510d0a03447e4403580da1e34035896500da1e34058842100d601f434788d92d3603b4342935101020884527807708fa00142ff86011bd23eb4201855b029e5b0c007813500720e5c0f780352916034a03ec78100fa02142e88a2500da1e340358651017a0346a7c8d09119902f6036873300fa021451280b10da602f417381e70bfe1804036878d00d637a432886590cb6125455d8373072e4dbc13f40bd8bfe1804036878d00d637a432886590c9212540258abb01560dec1d58397065e2dca042c07d144a01b43c6806b0aea259203ec5ff00da1e3403580b10842001401c86512f7a5c2422d80cd01da295c00e802300fa02142ab843500f610c405e81cd03c2010c06887332e3e002cb7d40b1800a0f24b80806d0f1a1c7c01c865b0c9202c403585510aa6030404587eb001e28441de80e12e4a26dc12e8291044207849b39741013e07fc00589ab0516272c9bc40b181622c9403640b180da1e3400283c90da61ccc06a80b10a9601ac04582e501b22794643808081b35d8c5948a1081ab00141e486590c920304b4d8a2508d6029a058c06d0f1a00141e486590162021c06a806d0e6602c4b93800b2d4e00141e497010f1a00e4369857522aa16fc50887730eee1dbc07097252e8e5d8ca6f9351048a10ec26b8c1303de22ac6f640b1850e022c036800507925c0450883bd2e4a5d1c058825d044210ec21880df03e604dc14440d5940e1a3c99d40bfae8e284205dcef11df624e472640a78eae23b2036c317076602743c680050d8e1b4403680bb014e5a6c7e187eb0a523abc7e48f151da2137c2e285071b4d029e05380c10d8e1afca7040a7817601b404e878d0e3e1b1c36886d30d9a17fc35f80cd0fd65b94294813d1b560f1439a862b00e62ca41de97252e8e10ec05f80d52a8a09e407280a6817f194432481b280db01b405f969b0d0a1de436386bf0e6a03b404080f30f1a1e2c06ac65b11fe5b441d483b12e81034e328865b05023d542dd84a7072208b4144406d817e5a6c34280810fd600147e1840d0e3e0f2432c8a0d2b5603dc06985011e2a3b44b5a806c81a702fcb4d8685010200141e480870cb2281c0758f5500e608843f5813d001e3f0c20680390d8e1b4c36685ff0d7e0f14b618735012e4d3a066c30f01e606da05fc09d0f1a188c05d40bd9ce239cc0b98e6c81770c5c1d4808a816b382c7a340ab8cb2180c30081651009029e04f800f000a0f24b80803927ee3eccad99870813f011c0228ebc811719ccb7f8ed502f63a4a033c365138a39340be8ed4801b28f43ac40078efa001c001809f001a1cfc3a1859d02250036033809f0f0a022c2d1800d01d60a84055400d8f0a027c045859d0b6e022c0338785013e168c33a830f03fa003204fc0670002022c053809f0e7e1d0c4d7859f0d9e03ac07e82a1054a59ec6289668813f029c04f80668157532cbd940a78116029c39f874313c1029e033808b01561e1405385b70b3e19d436240ab8d3603b422d8cc8814f000407e80672c4a022c00385bf0ae6)) (q (ReplayFast.packedGroup 6 0x180c02082e5007a26fc35280832d86003c0e181c1141228d422d85b70b3d0106008805900165a9c0e680210ca219240aa804100da0c2c0418e2f2dde003c05e96d103fe0a8a007c00f0c9219443528021000a00e432d86d304de094c00081b7012e037c9e8406d80421e443b78b470da6196c1a191550115004e01086d304de00045a3400b80b25a9c0e680110042000c00280390bfe0ea403680a72ec65c9c21d84d7001e002cb61807726925bbca4d84e300263d8c2cb8ea480ef5b0c005800f01020f6a036c01100b20ea401080030d8e194436886d30d9a192435f807700da1a9404180eb08fa1eba03bc0110042000c02c96a70a62169432886d10cb61b4c32482e708ae095403686a50106125c066845b0222167c03b85bb01de06ea03bc0110ca2196c324860304aa12d40908840807b00f43c8405980b2027400880210da6180c03b808501e60ecc04f408580ee016404e801100421b4c2d183b305ca0004397806c80ef016404e801100421b4c301807701e6021404fc2e50002070cafd8ac70c4e2b32042c07701e6016400880210da602f413780010e4d01de02c809d00220084328865b0da619243019763011601dc1db82e506fa1dbc0dd879101761a94afd80cd04ae070a03bc01100b20274bb1808b0cb61b4c1a485a3087601dc32886490bfe180c1ce806d0d4a1df423b80cd0376322c0208257010a02f4b3f826f01a101b60108b4680b31d5c04e80110b461674bb18059019a0eb402c8477191610ec0108003000a00e4328865b0da601dc06a83a9072e0d2c03580e503c207dc5a2827f0f421eb4036877d10a23a8472e975f1dbd01b601086c7317a1e42035c65b0da6192407f40598042000c02c40118bce178c0084017817a0b92008c7870bd617540088419002e1964368809d018216842c480ab013e01ac71283b100d901ae060806a813f10643698a09190e0ec41724011802e1b4c30180110fd6022c04f95a904de0ec4afd878f15a1027e3f5808b00d7008402cc6510c921a945a3401180ee005c78e85c1000a00e432d86490bfe180c007801100b256a457397c5087608841d895fb2de6027c035805d109e128c79f86251e55016636886c7002e175429486510cb21b4c36685ff0c061afc05682e5016a070403c8058816b1b4c17286490ca21a94010897e815b005c00885d5010e1b4c039826f017a0e74ab0816b0ca21b1c35f858d2e8e13a2039c0210cb65b44039407d804217fc6e240738f3e2302008c6d10da6044400885d50c5501b6369826f004257ec5618ac71582045c569401780da10642ea86590da202742d0858900e6005c315407387561b4436385290ca2196432d86d30d9a17fc30186bf072e18ac24583c500e601e4533949280db01b403e858d0baa18acb92836902d501f62ea97470c5501b6010865b0da60e5c3bf878f0696063a01ac3570255008601080ad02a600d42f79440806b00841da80350d1e01f201ac06d015a00843c585e50e661b4c1728021006a180c56884712bf502b618b83b3004101f600283c913ca0382036c3ad004101ae0fa81e91e690086069802103ce01acafd86d305ce00d43c58ad0804301ac36980d305ca0084069806b0f1603d4071402180d61b4c06982e50f16034c301806b0cb6192403e802108b6095c0e18112804301f421d806b00da00d400283c90ca21b4c32485ff0c06180405a8419021e135cb818de9020e034c17286a5137e038cafd81c300420bac0568b4501ee28ac2fd8a2c821f034c08786d300d60b92087c06b006a194432485ff0c06034c352810f038603cc5a48b4116720edc3bc82b50cce0df49da81ba821f034c32486510d4a01ac08940e3806a2b4203ec0e300fa1a3a071c07d0f1a0384035806d0e661b4c172878b01c503d67c18f6b059a3aba071c4212bda0f5403896a9038a043c7c140e18c921944352803501e901f6036873300d61b4c17280e30842180c03e81c314121e2cb86407d800a0f24036873300d61b4c09182e5137e17fc30097031bd2135c071878d0f1601b4399806b2bf6073421080350e3e001401c95ed14820f54065807d012e282c07089bb1d39048e3c083ee81c71e0403680050792192432886a5016a01ac39980350da617fc301860105ca26fc1f797031bd2048c0e081f7168a1b4c172800507925c04568970f000a00e4071412380da1ccc03586d305ca192432886a5022700d4afd8ad0821f001479789391ccd042611182271c9d041e002840308163e9a06fc13f02723a3a035c0df0bfe1804036806b1bd200d400280391e2a3eb4004804908061ccc7b581f5028a4f4207fc2e70f9103d60028b0d16720f4c57d406b8a9e01aa06fc3ab01bd038e07093d081bf1d5c03685ff0c02037c2f0806b1bd2108424b834d006a194432c80e301ea169407f865d0f160394b14858f11dd03fe01a8777153103d6298803501de06ec3bb8b2f16722d242e588b3288503be07785ff27b62cdc5968b191686172c38386e3297d03be46188c90f321e742e598a481d709240db40e38bfe180403680df0bc201ac6f481cd0eae10840698035000a0f2432886590cb61b4c32482e703de1e2c3bc83972e1a095406a845713ae0dec07080e32c5210ec07584d70b1e138c32e8fae81d7293c055859c81c703843ab80050072029cb9397630876) (q (ReplayFast.packedGroup 6 0x20e002962481030014048407d800a22b203dc005059101de002901080db001436b40598efe1e3c02c806d1ab21e3440c407596fe4eec5d6406d80b21e340364073914a2192036c58d0f1e309c6128bfd1846221c5f7406b81b605e45b34027804e00b421b870c80cf10ccc21405d86c20d645ac40598f1e016200bc6770422005a02ccc2500b2162c5fe877f0f1a308c02c8c27110e2fbc26285b52c9e206202cca990f1a1684611877f00b2016c24286f32a4a1bf45d6846d132a06e4aa68d5c80b31e345d68c2517be2f445ca897b00b1010e05c981300e2010a02dc36700750166156811906be1c6a02ac42f072e20ca024cb9b18560c1c5d94043ae8e02dc05c827d004a030a020c43326620af408e403d86d2093201cc6f107bd004600898ae804327cc14b40178e8a21ba008c6390c6d003e5788a5480171b2c4e4400986d2227a002c0050022002c347800900420292002c017001600141e4827b001d005e008800b000a3f0c20686cd0706002401080391d5e003c26f8143007a005c73384411f7203c435183b31eaa016cb6680d714362c3c62c95751412140400181b50bba109200bc00b0d9a0e0c7e180051d5e137c01e8143001e00842ff809b081a002401c95972eb65d1c07993d91dd63a1c02180170d460ecc7aa80552d9a3dac0f98dd11b6a10f44489574802f0024acb86510c9204a2008c00b000a0f2432480172c6e002c0088e6700163f0c36683830012001475784df007a11042f98fb88023004400740178be20022008c00500163f0c20686cd07061e0c2e0800900425d6c75793d91dd6137c07d801102f6217c5828b0f1622221c3bd81ba8023002cba38e8700863f0c0048eaf02860014acb8221081a00e47c18a5704923d5402a88f91e5d0026004806100ca005c00580210d1e1584020400980161a3c0058f150012012400b8021000a0f242ac882f2a42140402e805900f610844f2800b1f720014008806704be110405f8e6680b30014005840f007217fc301813502aa053c7578f6b1da203e40fa84d105ea1872008c017004220bc0088021000a016457e40678042005c417801080bb002c00283c900fa09ec0248067002e0084417801100b9019e0248017004220bc0108011161d01762ff8b0a80b30f4c59d404980163f0c0028059000a002c00b80210bfe1b341c1809b2d6e3c547e185c51f9211dc7d683bb0092051c004840f007201f43518f5503e60174421882d07b2019c28095750c360fc2033c00b002e00842ff86cd0706026cb5b8f151f8617147e4847714ca2bfc29c8089161d016626f8eae808316cc028804f009a002c2ff8f431f5a2bfc04a4017802e17b400580050792279400b85c11e2a3ee400485db1b5617e47688a11027201040c997472d350106002840b00121f7c42584a0807b00842ff8d8a802f1e3c007401180161a14aed969a801f1b340058383000a3f0c75784df00f9002e00780110016004e030805f03310046005800f00220084028804d0d8e1b442ff836d14d610945138a1f0c36288a008c013001600740089709002d004e009800a802f003c00580210006019c2ba944e802700842ff890f1202186c48140118016012c1f9400f8ca2002c025865900a2175424a400b80260ed40098017001603cc008800f13aa036408486d301e6003c13783b32bf62d52008c64901e6008432886d30c0606dc1d982e5038657ec039400b802e004c32d86490016095c00789d501b20424369800f04de196c01e873707460d0a005c0130016004401086c70ca2192402086a5116a1e4200bc3ad0027016400b80c10026008436985ff00d6079c172806c80d70ec400940598026180cad480170da609bc01085ff00b25f14045807480b30044005801301e60a8401086c70ca253d43c840178756004e00280390cb61924009805904ae030406a800f002e275406c810916be103c02d86051c9e3a5c147813f0ff6028cb60403d96be00842ff803c80b31b4c009806b05ca01dc00780f305d6002c00880210ca2192402086a50f22130402c407780d61b4c00982e52bf6196c3248253004219440db80738d4a0b7a035c0130016004436386510c9201ac00796d101e6010435288ff073a1dc2035c0130042194432d86d30c92094c13781b70d4a01ac0458b4680d7021c03940138022002c3ab80770c0601ac3be808303860d9c009860300d6020c0e18367072e03940fb865b0ca209fc00580110eae01dc3be86490d4a0104040408380d60e5c07281f70cb6194413f800b00221d5c03b877d0c921a94020802106d22c4c040c1bb004217fca1a86ad1896372c5d4406b8eae19243288011001601dc35280410cb61b4c12a83a905ce01ac22b80ab13c101de01086c70ca229243c8404181da010202cc3bd0c550106005801108b6033427a859e8017002c1da80110016010402c83b103cd016602c80210da617fc1378075876201b6afd96c880b30084369860300020304ad4826e80830eac005403d955e186c55540178cb619241298005079202c2009c0211625002e0058011002e03cc3c2800f0025005e3ab800b80b2002c00880210d8e19443688649002e0c2cafe80750d49005e00b805900160044009800f141203a43db4017875a002a007c6d30c06005c0e1400b80b25a9c0e6800b0022008432886d30c92) (ReplayFast.packedGroup 6 0x214c4528f6909ca219408c82e51385015e07a87870876007444e878100ae1e146118b0d164e242448286fd0a761b7c2d484bd00e603aa07ac78706d60074bf380f50aca1e043c2889d01ca042c44e878501ca0dac00e859b01ea5f9c2b281c30f024c9cb2493a307ce044c00087e92599042e4d0859b06fa0e8c08580010889042e5868b2710c22bea07ac36b2fce007433d82110f0e166c31788590d8658e4c4496f1074201c45ee401d803a1e1407a8c1b0f021e146af40f58f0a304a072c09d18b637fa04ec5a901f5007645f836b0dea1e1c3c08775003a027497c864701ca5e94b0f9327279a1b2c1d180cf146a184a072c7750f0e16fc46686f50c5e0dac3c2800d2fce070c92c92cd20e608a45b1409d86d65f9c04e812d06d6027407a801d2fce1d5437a873f021601b419d82bf00c9027600e875506d61bd439f93a3013a04e41d0810b067a01b4042822b0dd6039204ed4b30d26027400941398eea1e1c1b5964b02725924466813e825b0dac1a283470d960afc10e812d005d04fe1b597e70272070c3c28787113a1dd42df892b10b9042e365836b2fce1d54b2583a1073a039410886f7027e0d22072c7750f0e16fc466836b2fce592c3c281c31906107c5b1401d8dea0dac39f80e50f0e03ec1b5964b0f0a22743c08c632a5e0adc37d85a9028200740ac981f2a6a0d241ce821d0215050e1fc802e828316a4435886d10b623243b0875f0d0e308c6628c9119621b7429c84bf00220be43f840e5856e01b4066839d01c904fe19e8bdd00e2280209cc67b06d6592c35a837100e20a745ee407395c201cc09240f782ca03da09bcb8902c22e1a09ad1a902f643d2098c20d012d04b6348843882571abc2b4404b8096481490185c32411048e98f88c510d2048a089cb3915a22ab4586849d15f5002654c8989153e0024541812d153a04ac45892fb022500260048a81025a2a7409588b12672262454f8a870c822a2445b88072a5e2a1454a878b06ba066c54d4009825a2a7409588b125f6262454f8a8700124eec5414009931204d454c8677162600241068789026104d63a2812d153a04ac45892fb13122a7c1b48a8727762a0c07cc3892a5e0a4c0e8808301f1044e9dd8a86801300240898a9a801304b454e8989153e04ac45892fb0e3e1bf43af8a990d021a1c33b8a831626028c00441319312025c54840598baa179c2f585e300b104b63c28a988257534c54a410da74e0594b3b80138026043200dc0130035036600980d8804f004c01340178026005a02ac01300a9033600980cc8253004c0b8412180261172067c013019d047e0098a52815b004c0564103802620ca07bc013100903d600987e080cb004c3e0406380261d9a030c0130ea1017e009874680a3004c39d404f80261c32017c013005d013600983ce806301344e78030809b271c8b2404b81ea03dc955401f803e4b642e492d4803f1714081401dad5a15b42138bcc8027253c3c78013009a513c00e805100961a2c2198494803b1e3c026804f0252014446b80070a4a169400f801d02ce251c04887050d06538c48e404f8efa018402f806300ca5d0a026c77d009e01343c78a4c809f24bc09488d70096013c48e83612b4222c497d8629277624dc4118922809f04a409089232776230c3cc94d3128901363be812911ae018402f806300ca04ac026837d0f165d0c497895527621b6c0b088c3276a24dc3cc866f2a5a2474c0f8926809b1e2c025892f00c2018c02f80650efa5d0c2e088d700a2001c4aa8161126e01344d397c1069501364aa85c100c2013c0268065127a157c2d58539023e467417d9278825701440278d95128d04a63c2895c824b14442e54123a66a1d7a090c20d052a1a34a30411f80a2013496791930a124b6208ed40f0e9d044e3c58a98821b043453f816682232e4c30d8b908217175c085410f95921d32084c359159258c2083c70f0a89030e99e8455186d006e33b87430036030a07fc699107d03ee07d8c0f0efa302207dcc090f1603fc6048c0b01f617645de40fb980a2e9c07d810716562de2083ca93020e0d7c087410798161b74a2188b7100e54bc5c78307055a21fc16940ff98122a4c5ae80ff177a04246058785181a0d8436d947d116e201c602810716f22e9c0cd810faa5e2e3a083cb5d15260d8436d810728f904263c58c08820f22c497d93bb174d03fe5ae80ff181a2a4c1aa8ba72fbe208445e959e81ff1e042ec8c0a81f71e1460640f984a227f419740f78b924aba07ac5c70b8a4a9a079cbc102be2a5a078c5e30e663102001c2c5000628ea077c35d023d016602c85f481db0e1438498ba81d712f42d488d081d31c5437884c500d9039636a82e481c7174c02c40e19bd2019a06fc15907ad03663a383f7005d0356384868701a9035e04a847527d903561c28c3c80b31e1c02c40d38f7e141448d4033812a0e42013d831004d0016002803281a300144a1401b800a006a003c005000d0336002856a818700140fc40c1800a0b6a05fc00504d902f60028398817700144fa40b9800a59d205ac00531e902c60028bf6815b00143e140ab800a17a2053c0050cd102960028cca814700149d6409f800a2ad204ec0052f6d026e00295fe812f00140e44095800a5f8a048c0052789022e00297b2811300142ca4087800a11fa042c0052bcd)))) (q (q (ReplayFast.packedGroup 6 0x36c1a68005020600641828025092e05d408e802d8b4e2ff2012c6cb06960e3ca2986610c9e1c5c38c83bd018611aa002c0db06ce0e2c3be86cb030a1c5c38887190e820ce41d683a9004a1a5c1d5828304fe00140188a3503b600b407089ec806325ec02540058672001400f8086804b036c38c93c1075a0e2c3be86cb030a1c5c38887690756009401880e70b8e274cc0680050c8a05fc09640e7830e039c5bf418782ea0ef4a49828522a205fe004817502fe1fba012c1dd03be01e4038802d004a27b406483ff0af2125206dc38b0efa1b2c0c281410e2e1c4438c94b30686549c184818701b60ecc1f4806b0011036e004817501b60fa451f879f2996259a0c3c6cb071606143d541418efa1c5c3888140830b0e2cab041838e2e1c645f681830efa1c6456241838e221c645f841818e16358a00ac0150e690496092919b0d72467a092c12525de142c97341258d724ba2047c5fd068e0d1432b821d057e0fea02ec05d011d005618c83a900290036006812482170034085406b801a01aa09ac00d0269023e006808e82fb003452d417b801a0d4a0bcc00d05a10536006881482830034231411b801a046a09fc00d125104f600686b082430034a2f4117801a2fca07ac00d170503c60068bb081a7003461440cf801a300205cc00d17c502de0068c2c815f003460f40a5801a3092031c00d1731014600685a2809b00345ea402f801a2d9a00fc00d0cfd00760068c16803300342cf40158e861cb439887330f160e741d983b10ef21e3418e831b002a02942198117019e15d42b880b9027a007cb3c8e032a624f34996834703ae00bca54865701f605e40d183bd091e0064b9a95b7001a05e400e80b6803f0c743a180a5022e033c00f80088073003453e401f8aea11b407a401d8012050407a872300d6220405440158e860c7439880a50e661cb4ae28015098e0ecc3c68779019e15dc3c683b301f61ccc0bc8779019e0034004830f0039005600683b30e661e343bc872d0e860c7439880a52b8a033c1ce80b9002a007c02a967901ee014401c85a307ba0fd409f40158e8602e4396873106360ec41ce804d002a03143a1827d034a05342198023058100563a180b90636578c006874301720ecc399878d0ef21cb418e8731014a5714067878b002a007c03185a301f60484447406386360e74b3c81d72a62380c399872d0e860c7439880a52b8a1e341d883b328e213ec39e80d300c6194c44780fa80c703c45ba401f801a05ec4a8801314d2160a00ac3b30e661e343bc872d0e860c7439880a52b8a033c1ce83b1009a0c6c00a947109f6007c0bd83e2803f0ecc399878d0ef21cb43a1831d0e620294ae280cf06360ec41ce80552cf205f4bfc97bd0106279a00ac00d0b460054031817d2f7a02bc0c1801f00d621420bec00d13c601ac004417b8e86134c4e6417984020022079c0f317f505de9e0863f0b6105ce5cd835d16d105c6a698bf8828f00346008c031776051c5d2416d82da05c48248223206505c61148227246105b69219283044a416a006c7870019037e21180de82c32194a22414182e2295208bc5b730d5002e0058610810b1ce497d950b0f5100a608b8bac804700a40118085009d045e5e1811717bd04661af800881fb016498e40698e9a1d3c35486ab0c6a01a419640f1922a263a073c161028102ce0068790803b223c4b080e7030205ec8d785c32365003644e817702e600743c0800d00120c841b580011ade0cc43c28bd1000206e45ca897b18262f7c08c83d315ba454c896915101e24512006c179001200743c283752a5e03f4c588321037222740b9892b2aee2f44462817d17be16440b6836f001a02ca0bec87d02e622741ba87850dfa1f444674179913a05de3c287810eb6063a0b9c7810f0a308a0b8c20108b62582073c4970926171c2e190f8813f19c498240818e8a11d4073809f0101059e5af861b18bd058613490a504c242ba0abc8bf1839029e26280a682ab20f40044153800200220a8c8b7118a52f20a7c85310aa4bec45b94bc829b075c9be883e821701643c84063acf20b62007c3b50542018c1d5800e80c70a84152878b076a038c3be8785029a042c1d583b10f1e1a8c29b859d05c201ac46680fb111e15342a4806282170ed43c580e30536042cbe1869d0d465a02085c10b029b0a9c15094cb30260ed43c580e30f1e1a7406080fa81c7038c003401f803e485c693921a829319ac5ec414787020acc38486f8828b1c1c303410d821a01f2040c68b01010506939928f04c642e209fc4d3078d03d607a8a02816b1bbc05a41398dc20ac207bc05101ed01b63a2806c81e30554078410586b2041209acbb1173a0d5c5ab412d955204b488982f5219d04b617982f1218d044e4e88112811f023c5b341239516002204cc0990106048c1d6896a824b38643c84123813208f40414113a4e227448c882f5254502661398099075a241c539817d1fe50266874901b0132061448383ad04e5042e1d583b5040103d609a817703024382075c895150503361c580cc80e70a5410698ee80db132c15f806c80af10a4055401d8f0200743c389a300ae03d433c878708760dac00e889d0f021e1461180ad17be039429d86df0dfa01cc51b8a3319721a1c091875e80e714ec36f86fd0e7212f44c8863101d6049457082ab0606) (q (ReplayFast.packedGroup 6 0x62a446388c30fea1f5400b802f0ce2081c0098009014210cc015834d07520e5c1b380030462018c0ac97f9035206340c4402b816e03c402380f5070a009c00b802f00260194007843b0056587c01995972a260e8c0df816c8057011c07a80b701e20e1400b802f0012028421d802b2ff2416c02d806a802702dc0678121002500ce030805501660022015c3a3073a02dc078804701ea0e14384802700ca003c3a2810d02b20cfc015843300120244003803300e100ae05b80cf024200aa00bc0b701e2011c07a83850e12009c3a28369042201ec00b808f019e048406f4047804600240178389042e011c007827f2a5e59f404f843b2b1e03c403280d300c60c1c00e80a1035e11e41d4902e802302e419080b701e21c2439c801d0022009c07d806501a6186c56e80af0e16045c25d947b10ae214c15692fb00c64eec09f4011817200743748321016e033c00880270241004625e80b701e21c2406a8011027e0ab40314005810e0012059c0e300090206040800480e701cc002401b80360012007c00f000902c606b8004802f005c00240a981a20012003c0070009029e3f18004814b0ba4002409f9046001204ac0bf0009024605e8004811f02ec002408d95b20012045c72f000902262b7800480fb0254002407b8122001203ac08b000901c6be8800480df5f24002406da7da0012034c07b000901963c5800480b31a8400240538d3e0012023c68d00090116345800480831a24002403d8cee001201bc675000900c63be8004804f1e3c00240258d4a0012005c6cb0015008e3a2803c803f053405b4013884e1a1c3b288c3275215a435986af013d0016002877f000a1e34611802517be004c5f781cf19f5004e05280050f1a308c36d8c270a1a004a00ac5a92a5600b445888c310ce04ac3af4005802a004c2b1800501ca5d441be85a50e320294a77838b0ef22dfc5e18c2304161b6c0aa4005814a004c002802d1186005400f8023184e4f6c60d88bf0029008e01184e71785008e05280130e9a22c44338036800b03ec00a80271162008c61380a5000a00a45e14005804a2f7c052800502322e52013cd1f0149008e1a680a50026219c97d88770fda4f6c0ac832306fa306c0478bc2803f008c052401597de03ec00f800917860294009896f06b2005200fc0a5002603ec5f7801f184e2464011c6e31825007e004802517be1de4002838b18460004400401580d25aba009c01f17fa029400a8c23175a004c0118009178604242dd8b7f29de1c5c67d4023802600540c74013803e029400a8c230db6004c5d68023004e4e0c45b88b110fa4bec5f78c27119601d4a978b94804f00c45fe4023804603ea00fc0a50cda2f4401180150166007c0298bfc800b0014066402397fa1fcc00fc02517bd00565fe8015175a00940528bdf098e1de4613801f2a5e02245bf8713070a306c1e88c12803f2e54052802517be00241af8779184e1bc419081b90e860494a96871301ce22c4036807d25f60af403a8217007a007c03240158ef22f0c6138bad01c20292009cbfd004a2f7c5d680130046063c38a86f10a960052011d319002603f426680b30e2a1bc403e80b10081004e98e80fd0b720114a38871929de10cc98c86950026074c9ab846911261242009d655008a03f43bc8c232632056434a8433014a03ec2dc80270db61c64a77812f0e8614c427780a700460aac00980b5011a19942489383092e22c445d93390f3a172c0dc94a506b203aa022c0fd0b721de402281590279011605295252caa00946b085b90e3253bc655837f041613645864025808a02940128c2701c22eb2022c0a510f2009461380a5008a2eb43848d6717fa170402386e5029e2f0c9ed8075183654bc5ca80090e1612b45f7404783720392020c2bf0e2a13342db82c726621cf40204025808a170405286e509ae25344a48bad0ef2308c0128add0e060e2c09680312ea216945fe8bef28d6523c27f8875114e0582022c00901f6135c022878d0049011607d878d01f61dfc0528c23008a2e541af952b116e201c1958bac808b309c052952f10f201d201ec36901f100de0828008801f003c0044033810602344fb880300b2042c0a0800f0a6e28840f880330782011c01b80c9157601c403780cb13d202a401e9357135a265c56b8413008a4d3ca1085c7133902a600781b0808f15e400c844f106900ce04189f7011a042c007803313fe15e4094806a8067020c4fb810b001e0edc01985d7007a01aa019c08d3062047c019806a806f003c1db808307822884046825d04f20e2413b803728ea02f40238997015227a20a0c0010aea04a2096c0052a8901fe03f890d15c9049660d8c2727b6230c3cc9443182503960728c26816f043405b411386ae0bfa062c299018a03fa086c77d0149039e389810c81c31d2c00440db8e9a1d3c35394ba8187057c6528069a70201a2043d747010612a40a540798b5a0512018c5bb0061012e0be858480630014296402da7521e64472402986b20022012c029184500163bf80fb151a0e2c0c187170e221c6436480050ed61df401293c114c253dc4f680312cfe00b432592da8063044c0ed8079146a0ffc092402587161df400286cb0e2e1c4438c838f068a17f40ef83ad0752002408981752a2e1e5c91340058ed61b2c0c2838b0282060c38887190efa) (ReplayFast.packedGroup 6 0x56c1be81a9035a06ac3c9800300861bb43fc822f05190006003800b000201945d78ba90e16372a000c0070002002c0088013007a00a40088ba90cce00fc0988b6c802703ec0008321000e01943ec8011060a003c5d1813516ae2ea42d594430412052445c863b108e022c5cf80090142185c3028446800f000407080108003000402d806500162f140038181177d001e5e280fb177214e42d580110db6003c0058b9d0e1224c449a8151297e004c2e5887d0b9a2f0424b872b0936062c06e8041082607d401280a500de4f44332803700ba001c64c80ed00960bcc6eb93c122f5004e00893db11861e64a698bbe80170054009800101f6004400b809d00f200b400588c311621fb49ed886706fa21dc0ac8bb712ad005e0088bbb174a54bc5bb93bb11861e64a218bf8802b004400a80e11749005600980fb003e0042009c01100520194000801100262eec5d2952f16ee4eec461879902e1004e1a680010022004c01d8bc5110e2ee2009c34d00762f141328bbe8017027401688c301b500063ad800b002a00040bd8146800303ec00b800b003a008400886e70e9a22dc43e8001173a1c2c5dc88cb00ca2f12000c017055e004407d88e100160074010801b0dce1d34458933925f610cc3858ba30e0e16ac08a80850c7a12e400981590b1200240328000803700743858011002e00ac4708ba300ca03ec008801700560abc37380210e9a22c499c92fb022a18f4196815902a6006a015c011002e1b9c07d80210e9a22c497d8743003a002c219870b00fa2ee45b78687022900860088119002d0076005802102f2007400880170dce1d6c3a688b125f64ec403f80fb0022005c005801d004205e434186e70e9a22c497d811527b600ac01784330e864ec41be85a511722214019809100cd00ce34c87050d060fac30681c7001e09fa017c43300221b9c3a688b125f64ec49ed85a5267222e444287050d06081410a8219009e05640098b59177200bc1f5860d173a0bc417b861f177d00be00886e70e9a22c497d93db0b4a10cc10a8219009e00bc38a8bc50c362efa017c4cd3202594a015c00b004205e400a875b028d008600a800b0022005c0108bbb11c22e92010c4330e8600740058011002e1d6c004952d11624bec9d8807d00fd00760058011002e2f044708baa802b03ec00b800b013a007400886e7002a4e0c45892fb27b6219c43b89190ac6002407980c3117e2ee200fc0c30011007608c8010802b0044316863302320052005c00b0022005c37380fb0eb60024a9688b7116221f443392fb003e4eec01088cd0b7e22341be801d17ce232c0328bfe803b00243a280fb0022246443b8b7502b2085c04f93cd00ea00741a540218022005c004952d11624bec00f93bb10ce002c3a280210056027443b81591aca085c04f807500320262015c8bf17f5008607d8011002e0024a9688b125f6002c9ed809d00ca0044a9688b125f64f6c3ad8bcb0c362fe200fc00b174a004400b80fb001254b445892fb0dce027448c93db0dfe2e8a005c07b01f6002c00f85ab00422ea430d8065175d007e0058011002e03ec004952d11624bec00f8217012a00ac31e801116ae2e7c4448ba880574f6c08a802197461c2c5d5401f803e004400b80092a5a22c497d93db00421a1cab1875f0dfa0194638401f8022005c07d80092a5a22c497d800b022a1a1c5b6400b8022005c004952d11624bec9dd800b00564f6c1be801101f654b445b88070e8a00bc10b80c5012a01a4019801f057e058c1a54033855a004407d952d116e21f437388cb0066011c30f80651829011e0328b648067140417980650002127c0bb9006805f0044a9688b710fa1b9c01088cb005d00ae0088017001254b445892fb277622dc403835f00562d4c5bd819b005f01945c0402b81f610cc005837d0b4a1d740088017001254b438488b9110a085c055802b001e602c0e3860d07d6014c033402b818a0df42d2810302ca1a6403b821702c616ac008952d116e201c00fc37d00220d7c0078095301659f400f870b18222d840cd806502ad007e1568011179a04cc5ad8beb014203bc0d7816e801703ec0088017001254b445892fb27761c2415688b710120d7c37393950ec64ec45e786810b4a16ac25c84330b6216040b181650042085c1c4809500a2002c19b801e804336745be401f89ae003c38482ad0ac61d140548021038e0c0417e813b02020c1c09387cb09860ee407b81a717da03a460e400b814e003c3a28065125a085c1c494b301520244b3c905b2cfa0364005849f02da059a00bc011002e2dac5c393bb11861e64a698b90802f005c0088123002e0024011806a802f005c0328b96802f04dc5c380110012561c45892fb27762dac00b83ab01fe031c1c482170e8a1c7c00086db00ea2e2c00e834b02b2007c0b18b8d013a0e9200fc169012e014c0468b910c362e4cb118142803b0af415f833700be05f404c40178022561c45892fb27762dac34c8389015a52cc9e68059057e024c005811080270abc08d832c80230044032801e8023004402d8062802303c4008804d0026231443e880900ca034c01b800f016e0ab43708307004e007407d861b119602bc08b8041275e00940e3808105fa027c1c280f4802700dc05b93bb00ae03d2008c43b016e03c438480650022009c02380f5070a))) (q (ReplayFast.packedGroup 4 0x2e1434c8001176600441b48bc9069a000c5cd86e7021e2e1410683ab191200045d9801106d22f241a6800317361b9c0878b85000a1d0c0418072800b000c0008b9b17660ab400886e701f6300c002834d0756002c1b48bc9001205ac4b6874d021e22c40838b8510ce4ce45fa8699041a54cc32185a506fa22fc2d7827f01324d2400c80c1047d002e002834d00022da4008800317364c5c45b8807000f00045d9800317360194615819b18310016008800100062e6c5d982ad00ca30ac0d08049000a2da430f8c18800b00440008b9b0dce00145eb804501462f2401c810f000e2e12002c0fb0022000460182ad0dce547c2a28bf5117e0012003c09b0dde25b476e40059842186c60c4003800200c4001805b1791000e00880010062019461586db064228645d982b3001e03ec00483592b0e043c4588b8510ce4ce40018007180625b40828643065a044c2d2837d040a2da40368373131600144da400781f60044004800100ca30ac1ac958711624ce436d8743001a125c0038159274e4c645eb8bf50cda14e408e85a514d1001e008832902260df40588b68800700440328c2b00120d64ac388b90fea211c5d986db021e2e141908a190566257c4b1864d0cca00f401b805316d22f5c60c8209022600d40508617079660ac0ac896d02ba) (q (ReplayFast.packedGroup 2 0x2f240878b85007a140a002c005000600045d981a9001a01ec0008b8500062e6c0088bc900fe18240328048801b06a40008b9b002200240118a8b2a5a22dc403813914dd002e002800300022e6c5d980110dce0d341b48bc9021e2e14106800b0496025a005c011000600045cd8bb306d22f241a686e7021e) (ReplayFast.packedGroup 1 0x27006200440018001173600145b49317116e201c0b98006800b00045d980031736002c00280110dce0004004835f0112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36647 : (runProg 6 (evenMask 217) (s36647,get4 s36647 0) p36647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h46 h52 h56 h64 h74 h78 h79 h91 h96 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z6755,(R u1 Z4 1)⟩,⟨(R u68 Z1013 68),(R Z4490 u114 114),Z7435,(R u68 Z1013 68)⟩,⟨Z1818,(R (R Z5034 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5821,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3784,Z6903,(R u1 Z180 1)⟩,⟨Z1178,(R (R (R Z4733 u15 15) u78 78) u79 79),(R Z7639 u46 46),Z1178⟩,⟨(R u103 Z2014 103),Z5198,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2806,Z6074,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4028 u78 78) u114 114),(R Z7084 u74 74),(R u1 Z402 1)⟩,⟨Z1367,(R Z4848 u78 78),Z1367,Z1367⟩,⟨Z2189,Z5402,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z6318,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z664,Z4178,(R Z7244 u46 46),Z664⟩,⟨Z1566,(R (R Z4934 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2342,(R Z5576 u114 114),Z2342,Z2342⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z6553 u46 46),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,Z6782,(R u65 Z26 65)⟩,⟨Z1076,Z4602,(R Z7470 u46 46),Z1076⟩,⟨(R u68 Z1862 68),(R (R Z5050 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u52 Z2674 52),Z5846,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z248,Z3841,Z6966,Z248⟩,⟨(R u96 Z1223 96),(R Z4752 u78 78),Z7699,(R u96 Z1223 96)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5234,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u128 Z2900 128),(R Z6134 u74 74),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z466,(R (R Z4054 u15 15) u79 79),(R Z7118 u74 74),Z466⟩,⟨Z1447,(R Z4875 u78 78),Z1447,Z1447⟩,⟨Z2233,(R Z5428 u91 91),Z2233,Z2233⟩,⟨(R u52 Z3060 52),Z6358,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u65 Z845 65),Z4245,Z7294,(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z4956 u15 15) u79 79) u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2399 u78 78),(R Z5703 u56 56),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3351,Z6610,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z6809,Z88⟩,⟨Z1114,(R Z4657 u56 56),(R Z7518 u46 46),Z1114⟩,⟨Z1937,Z5080,Z1937,Z1937⟩,⟨(R u53 Z2732 53),Z5895,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3881,(R Z7027 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1282 u91 91),(R (R Z4784 u78 78) u91 91),Z7751,(R Z1282 u91 91)⟩,⟨(R u57 Z2100 57),Z5296,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),Z6190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4094 u15 15) u79 79),(R Z7145 u74 74),(R u4 Z560 4)⟩,⟨Z1490,(R (R Z4894 u56 56) u78 78),Z1490,Z1490⟩,⟨Z2266,(R Z5492 u91 91),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6430,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4298 u56 56),Z7334,(R Z914 u114 114)⟩,⟨(R u65 Z1692 65),(R (R Z4974 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5773,Z2454,Z2454⟩,⟨Z3415,(R Z6673 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,Z6843,(R u68 Z161 68)⟩,⟨Z1134,(R Z4691 u114 114),Z7575,Z1134⟩,⟨Z1968,Z5162,Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z6002,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3986 u78 78),(R Z7059 u74 74),(R u68 Z361 68)⟩,⟨(R Z1335 u74 74),(R (R Z4811 u78 78) u91 91),Z7803,(R Z1335 u74 74)⟩,⟨(R Z2157 u46 46),(R Z5336 u56 56),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2950 57),Z6262,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R (R Z4118 u15 15) u79 79),Z7191,Z619⟩,⟨Z1520,(R (R Z4916 u15 15) u79 79),Z1520,Z1520⟩,⟨Z2294,(R Z5547 u56 56),Z2294,Z2294⟩,⟨(R Z3233 u64 64),Z6502,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,(R Z4366 u91 91),(R Z7392 u46 46),Z970⟩,⟨Z1743,(R (R Z5018 u15 15) u79 79),Z1743,Z1743⟩,⟨Z2491,Z5801,Z2491,Z2491⟩,⟨Z3488,(R Z6733 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z6764,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),Z4506,Z7441,(R u53 Z1032 53)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R (R Z5038 u15 15) u56 56) u79 79),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2613,(R Z5828 u56 56),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3794,Z6912,(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z4737 u15 15) u78 78) u79 79),Z7649,(R Z1203 u32 32)⟩,⟨(R u103 Z2023 103),Z5207,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2833 117),Z6090,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4035 u56 56) u78 78),(R Z7089 u74 74),(R u65 Z427 65)⟩,⟨Z1403,(R (R Z4862 u78 78) u114 114),Z1403,Z1403⟩,⟨Z2198,(R Z5406 u114 114),Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z6326,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4194 u91 91),(R Z7253 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1581 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2347,Z5586,Z2347,Z2347⟩,⟨(R u128 Z3307 128),Z6570,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,Z6788,(R u65 Z31 65)⟩,⟨Z1093,Z4619,(R Z7483 u46 46),Z1093⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5054 u15 15) u79 79),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R u52 Z2689 52) u56 56),Z5852,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨Z254,Z3860,Z6975,Z254⟩,⟨Z1231,(R Z4761 u78 78),(R Z7719 u46 46),Z1231⟩,⟨(R u103 Z2059 103),Z5270,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2917 57),(R Z6148 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7123 u74 74),Z517⟩,⟨Z1470,(R Z4882 u78 78),Z1470,Z1470⟩,⟨Z2238,(R (R Z5469 u56 56) u91 91),Z2238,Z2238⟩,⟨(R u52 Z3072 52),Z6374,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z864,Z4251,Z7298,Z864⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2404,(R Z5755 u114 114),Z2404,Z2404⟩,⟨Z3357,Z6632,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,Z6820,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,Z4667,Z7526,Z1119⟩,⟨(R Z1950 u46 46),Z5087,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2738 117),Z5962,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z7041 u74 74),(R Z328 u79 79)⟩,⟨Z1294,(R Z4791 u78 78),(R Z7759 u46 46),Z1294⟩,⟨(R u121 Z2117 121),(R Z5303 u56 56),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2937 121),Z6206,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4105 u15 15) u56 56) u79 79),(R Z7158 u74 74),(R u4 Z566 4)⟩,⟨Z1498,(R (R Z4899 u56 56) u78 78),Z1498,Z1498⟩,⟨Z2270,(R Z5500 u91 91),Z2270,Z2270⟩,⟨(R (R Z3179 u46 46) u64 64),Z6454,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z928,Z4310,Z7344,Z928⟩,⟨Z1712,(R (R Z4978 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2472,Z5782,Z2472,Z2472⟩,⟨Z3422,(R Z6690 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,Z6853,(R u68 Z165 68)⟩,⟨Z1146,Z4699,Z7588,Z1146⟩,⟨Z1972,Z5170,Z1972,Z1972⟩,⟨(R u53 Z2759 53),Z6018,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3994 u78 78),(R (R Z7064 u46 46) u74 74),(R u68 Z371 68)⟩,⟨(R Z1339 u74 74),(R (R Z4822 u56 56) u78 78),(R Z7827 u46 46),(R Z1339 u74 74)⟩,⟨(R Z2162 u46 46),(R Z5376 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2954 57),Z6274,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4126,Z7197,(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),(R (R Z4920 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2316 u46 46),(R Z5555 u56 56),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3242 128),(R Z6517 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u52 (R u4 Z980 4) 52),Z4386,Z7402,(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1764 u114 114),(R (R Z5022 u15 15) u79 79),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2495,(R Z5805 u114 114),Z2495,Z2495⟩,⟨Z3495,(R Z6737 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z6769,(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R Z4565 u114 114),(R Z7449 u46 46),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u116 116),(R Z5834 u56 56),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z214 65),Z3803,Z6933,(R u65 Z214 65)⟩,⟨Z1209,(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z7674 u46 46),Z1209⟩,⟨(R u103 Z2027 103),(R (R Z5218 u56 56) u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6106 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4042 u78 78),(R Z7097 u74 74),(R Z436 u74 74)⟩,⟨(R Z1419 u32 32),(R Z4866 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2213,Z5411,Z2213,Z2213⟩,⟨(R u121 Z3026 121),Z6332,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4218,(R Z7261 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z4946 u15 15) u79 79) u114 114),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2380,Z5675,Z2380,Z2380⟩,⟨(R u128 Z3311 128),Z6582,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z6796,Z35⟩,⟨Z1101,Z4630,Z7503,Z1101⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5058 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2723 53),(R Z5861 u114 114),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,Z6985,(R Z275 u78 78)⟩,⟨(R u57 Z1245 57),(R Z4767 u78 78),(R Z7727 u46 46),(R u57 Z1245 57)⟩,⟨(R u103 Z2066 103),(R Z5281 u56 56),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2922 57),(R (R Z6156 u46 46) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4065 u15 15) u79 79),(R Z7129 u74 74),(R (R Z544 u79 79) u91 91)⟩,⟨Z1475,(R Z4886 u78 78),Z1475,Z1475⟩,⟨Z2242,(R (R Z5477 u56 56) u91 91),Z2242,Z2242⟩,⟨(R u128 Z3091 128),Z6390,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z885,Z4266,(R Z7303 u46 46),Z885⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u103 Z2429 103),Z5760,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3376,Z6653,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3699,Z6829,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R Z4676 u114 114),(R Z7535 u46 46),Z1123⟩,⟨Z1957,Z5114,Z1957,Z1957⟩,⟨(R u117 Z2742 117),Z5978,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3954,(R Z7046 u74 74),(R u4 Z340 4)⟩,⟨Z1305,(R (R Z4795 u56 56) u78 78),Z7782,Z1305⟩,⟨(R u121 Z2125 121),(R Z5309 u56 56),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z6218 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4110 u15 15) u79 79),(R Z7164 u74 74),(R u68 Z589 68)⟩,⟨Z1506,(R Z4903 u78 78),Z1506,Z1506⟩,⟨Z2276,(R (R Z5505 u56 56) u91 91),Z2276,Z2276⟩,⟨(R Z3183 u46 46),Z6470,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z941,(R Z4330 u91 91),Z7356,Z941⟩,⟨Z1726,(R (R (R Z4998 u15 15) u56 56) u79 79),Z1726,Z1726⟩,⟨(R (R Z2480 u46 46) u64 64),Z5786,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3428,Z6718,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R Z6874 u46 46),(R u68 Z169 68)⟩,⟨Z1161,Z4708,(R Z7601 u46 46),Z1161⟩,⟨Z1976,(R (R Z5179 u56 56) u114 114),Z1976,Z1976⟩,⟨(R u53 Z2763 53),Z6038,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4004 u78 78),(R Z7071 u74 74),(R u68 Z378 68)⟩,⟨Z1346,(R Z4839 u78 78),Z1346,Z1346⟩,⟨Z2176,Z5388,Z2176,Z2176⟩,⟨(R u121 Z2975 121),Z6294,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4150,Z7206,(R Z651 u79 79)⟩,⟨Z1535,(R (R Z4925 u15 15) u79 79),Z1535,Z1535⟩,⟨Z2322,Z5565,Z2322,Z2322⟩,⟨Z3263,Z6534,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z987 4),(R Z4397 u114 114),Z7414,(R u4 Z987 4)⟩,⟨Z1789,(R (R Z5026 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u128 Z2499 128),Z5810,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3527,(R Z6743 u74 74),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z6774,(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),Z4578,(R Z7457 u46 46),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z5841 u114 114),Z2665,Z2665⟩⟩,⟨⟨Z228,Z3833,Z6950,Z228⟩,⟨(R u96 Z1216 96),(R (R (R (R Z4747 u15 15) u56 56) u78 78) u79 79),Z7689,(R u96 Z1216 96)⟩,⟨Z2041,Z5228,Z2041,Z2041⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6118 u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z459,(R Z4047 u78 78),(R Z7108 u74 74),Z459⟩,⟨(R u96 Z1433 96),(R Z4871 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2222,Z5416,Z2222,Z2222⟩,⟨(R u121 Z3037 121),Z6338,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4234,(R Z7279 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),(R (R Z4950 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2391,Z5691,Z2391,Z2391⟩,⟨Z3331,Z6592,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z6801,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,Z4638,Z7513,Z1107⟩,⟨(R u117 Z1917 117),Z5074,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z5867,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,Z7006,(R Z280 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z4778 u78 78) u114 114),Z7738,(R u121 Z1270 121)⟩,⟨Z2083,(R Z5288 u56 56),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z6176,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4076 u15 15) u79 79),(R Z7134 u74 74),(R u4 Z551 4)⟩,⟨Z1481,(R (R (R Z4890 u56 56) u78 78) u114 114),Z1481,Z1481⟩,⟨Z2248,(R (R Z5484 u56 56) u91 91),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6414,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,Z4286,(R Z7316 u46 46),Z895⟩,⟨Z1659,(R (R Z4970 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2439,(R Z5768 u114 114),Z2439,Z2439⟩,⟨Z3386,(R Z6658 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R Z6835 u46 46),(R u4 Z154 4)⟩,⟨Z1127,(R Z4683 u114 114),(R Z7561 u46 46),Z1127⟩,⟨Z1964,Z5154,Z1964,Z1964⟩,⟨(R u117 Z2747 117),Z5990,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3978 u78 78),(R Z7055 u74 74),(R u4 Z347 4)⟩,⟨Z1313,(R (R Z4803 u78 78) u91 91),Z7788,Z1313⟩,⟨Z2138,(R Z5317 u91 91),Z2138,Z2138⟩,⟨Z2946,Z6250,Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R Z4114 u15 15) u79 79),Z7178,Z599⟩,⟨Z1510,(R (R Z4907 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2289,Z5525,Z2289,Z2289⟩,⟨Z3209,Z6484,Z3209,Z3209⟩⟩,⟨⟨Z966,(R Z4350 u91 91),(R Z7379 u46 46),Z966⟩,⟨Z1736,(R (R Z5012 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2485,Z5795,Z2485,Z2485⟩,⟨Z3469,Z6724,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3763,(R Z6891 u74 74),(R u68 Z173 68)⟩,⟨Z1172,Z4725,Z7624,Z1172⟩,⟨(R u103 Z2010 103),Z5191,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2787 117),Z6054,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4023 u78 78),(R Z7077 u74 74),(R u1 Z389 1)⟩,⟨Z1353,(R Z4844 u78 78),Z1353,Z1353⟩,⟨(R Z2185 u74 74),Z5395,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z2982 121),Z6306,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z657,(R Z4166 u114 114),(R Z7223 u46 46),Z657⟩,⟨Z1544,(R (R Z4930 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2330,Z5570,Z2330,Z2330⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6548,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u68 Z1002 68),Z4410,Z7428,(R u68 Z1002 68)⟩,⟨(R u103 Z1803 103),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5815,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3545,Z6749,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,Z6759,(R u1 Z5 1)⟩,⟨(R Z1018 u116 116),(R Z4492 u114 114),Z7438,(R Z1018 u116 116)⟩,⟨(R u4 Z1822 4),(R (R Z5035 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5822,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3787,Z6904,(R u1 Z186 1)⟩,⟨Z1179,(R (R (R Z4734 u15 15) u78 78) u79 79),Z7643,Z1179⟩,⟨(R u103 Z2018 103),Z5201,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),Z6078,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4032 u78 78),(R Z7085 u74 74),(R u1 Z404 1)⟩,⟨Z1394,(R Z4859 u78 78),Z1394,Z1394⟩,⟨Z2193,(R Z5403 u114 114),Z2193,Z2193⟩,⟨(R u57 Z3003 57),Z6320,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z666,Z4182,Z7248,Z666⟩,⟨Z1568,(R (R Z4935 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2344,(R Z5582 u56 56),Z2344,Z2344⟩,⟨(R u128 Z3304 128),(R Z6554 u46 46),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,Z6783,(R u65 Z28 65)⟩,⟨Z1087,Z4604,Z7474,Z1087⟩,⟨Z1871,(R (R (R Z5051 u15 15) u56 56) u79 79),Z1871,Z1871⟩,⟨(R u52 Z2675 52),(R Z5848 u56 56),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z249,Z3854,(R Z6967 u46 46),Z249⟩,⟨Z1224,(R (R Z4753 u78 78) u91 91),(R Z7701 u46 46),Z1224⟩,⟨(R Z2056 u56 56),Z5251,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u128 Z2905 128),(R Z6138 u74 74),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z493,(R (R Z4056 u15 15) u79 79),(R Z7119 u74 74),Z493⟩,⟨Z1450,(R Z4876 u78 78),Z1450,Z1450⟩,⟨Z2234,(R Z5429 u91 91),Z2234,Z2234⟩,⟨(R u52 Z3061 52),Z6362,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u65 Z849 65),Z4246,Z7295,(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2400 u78 78),(R Z5704 u56 56),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3352,(R Z6614 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,Z6813,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R Z4658 u56 56),Z7522,Z1115⟩,⟨(R Z1945 u46 46),Z5081,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),Z5923,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z310,Z3882,(R Z7037 u74 74),Z310⟩,⟨Z1288,(R Z4785 u78 78),Z7754,Z1288⟩,⟨Z2105,Z5297,Z2105,Z2105⟩,⟨(R u121 Z2934 121),Z6194,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4098 u15 15) u79 79) u114 114),(R (R Z7148 u46 46) u74 74),(R u4 Z561 4)⟩,⟨Z1495,(R Z4896 u78 78),Z1495,Z1495⟩,⟨Z2267,(R Z5493 u91 91),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6434 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4299 u56 56),Z7338,(R Z915 u114 114)⟩,⟨(R u65 Z1694 65),(R (R (R Z4975 u15 15) u56 56) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R (R Z5775 u56 56) u114 114),Z2459,Z2459⟩,⟨Z3417,(R Z6674 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R Z6844 u46 46),(R u68 Z162 68)⟩,⟨Z1135,(R Z4692 u114 114),Z7578,Z1135⟩,⟨Z1969,Z5163,Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z6006,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3987 u78 78),(R Z7061 u74 74),(R u68 Z365 68)⟩,⟨Z1336,(R Z4816 u78 78),(R Z7808 u46 46),Z1336⟩,⟨(R Z2158 u46 46),Z5338,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2951 57),Z6266,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z644,(R (R Z4119 u15 15) u79 79),Z7192,Z644⟩,⟨(R Z1521 u32 32),(R (R (R Z4917 u15 15) u56 56) u79 79),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2295,Z5549,Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z6506,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4368 u91 91),Z7399,(R u4 Z973 4)⟩,⟨(R Z1761 u114 114),(R (R Z5019 u15 15) u79 79),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u128 Z2492 128),(R Z5802 u114 114),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3489,(R Z6734 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3581,Z6766,(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),Z4510,Z7444,(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),(R (R Z5039 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u52 Z2623 52),Z5830,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u65 Z208 65),Z3799,Z6919,(R u65 Z208 65)⟩,⟨(R Z1205 u56 56),(R (R (R Z4739 u15 15) u78 78) u79 79),Z7655,(R Z1205 u56 56)⟩,⟨(R u103 Z2024 103),(R Z5212 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6092,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4038 u78 78),(R Z7090 u74 74),(R u65 Z428 65)⟩,⟨Z1404,(R Z4863 u78 78),Z1404,Z1404⟩,⟨Z2207,(R Z5407 u114 114),Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z6328,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4198,Z7254,Z758⟩,⟨(R u96 Z1583 96),(R (R Z4940 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2375,(R Z5666 u114 114),Z2375,Z2375⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6574,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R Z6789 u46 46),(R u65 Z32 65)⟩,⟨Z1097,Z4622,Z7492,Z1097⟩,⟨(R u117 Z1903 117),(R (R Z5055 u15 15) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u52 Z2691 52) u56 56),(R Z5856 u114 114),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨Z258,Z3861,Z6976,Z258⟩,⟨Z1235,(R Z4763 u78 78),Z7720,Z1235⟩,⟨(R u103 Z2060 103),(R Z5273 u56 56),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2918 57),(R Z6150 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,(R (R (R Z4062 u15 15) u79 79) u91 91),(R (R Z7124 u46 46) u74 74),Z523⟩,⟨Z1471,(R (R Z4883 u78 78) u114 114),Z1471,Z1471⟩,⟨Z2239,(R Z5471 u91 91),Z2239,Z2239⟩,⟨(R Z3075 u64 64),Z6378,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z871,Z4252,Z7300,Z871⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2407,Z5756,Z2407,Z2407⟩,⟨Z3359,Z6634,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,Z6823,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,Z4670,(R Z7527 u46 46),Z1120⟩,⟨Z1952,(R Z5101 u91 91),Z1952,Z1952⟩,⟨(R u117 Z2739 117),Z5966,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z3886,(R Z7042 u74 74),Z334⟩,⟨Z1299,(R Z4792 u78 78),Z7760,Z1299⟩,⟨(R u121 Z2119 121),Z5305,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2938 121),Z6210,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4106 u15 15) u56 56) u79 79),(R (R Z7159 u46 46) u74 74),(R u68 Z577 68)⟩,⟨Z1499,(R (R Z4900 u56 56) u78 78),Z1499,Z1499⟩,⟨Z2271,(R Z5501 u91 91),Z2271,Z2271⟩,⟨(R Z3180 u64 64),Z6458,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z935,Z4311,(R Z7349 u46 46),Z935⟩,⟨Z1718,(R (R Z4992 u15 15) u79 79),Z1718,Z1718⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5783 u56 56),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3424,(R Z6692 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,Z6858,(R u68 Z166 68)⟩,⟨Z1151,Z4702,(R Z7593 u46 46),Z1151⟩,⟨Z1973,(R Z5174 u56 56),Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z6020,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3995 u78 78),(R Z7068 u74 74),(R u68 Z372 68)⟩,⟨(R Z1340 u74 74),(R Z4823 u78 78),(R Z7833 u46 46),(R Z1340 u74 74)⟩,⟨Z2164,(R Z5378 u56 56),Z2164,Z2164⟩,⟨(R u57 Z2955 57),(R Z6278 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4130 u91 91),(R Z7198 u46 46),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),(R (R Z4921 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2318 u46 46),Z5559,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3243 128),(R Z6518 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4390,(R Z7407 u46 46),(R u4 Z982 4)⟩,⟨Z1765,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1765,Z1765⟩,⟨(R u128 Z2496 128),(R Z5806 u114 114),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3498,(R Z6738 u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,Z6770,(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R Z4566 u114 114),Z7450,(R u117 Z1059 117)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R (R (R Z5043 u15 15) u56 56) u79 79) u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R Z2661 u116 116),Z5837,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z218 65),Z3806,Z6934,(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z4744 u15 15) u78 78) u79 79),(R Z7678 u46 46),(R u96 Z1210 96)⟩,⟨(R u103 Z2028 103),(R Z5219 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2845 117),(R Z6110 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z447,(R Z4043 u78 78),(R Z7098 u74 74),Z447⟩,⟨(R Z1420 u32 32),(R Z4868 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2216,(R Z5412 u56 56),Z2216,Z2216⟩,⟨(R u121 Z3027 121),(R Z6333 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4222,Z7262,(R Z780 u15 15)⟩,⟨(R u96 Z1633 96),(R (R Z4947 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2382,Z5682,Z2382,Z2382⟩,⟨Z3317,(R Z6585 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,Z6797,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,(R Z4633 u56 56),(R Z7508 u46 46),Z1102⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5069 u56 56),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2724 53),(R Z5862 u114 114),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3874,Z6992,(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),(R Z4772 u78 78),Z7733,(R u57 Z1248 57)⟩,⟨Z2070,Z5282,Z2070,Z2070⟩,⟨(R u57 Z2926 57),(R Z6158 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4066 u15 15) u79 79),(R Z7131 u74 74),(R (R Z545 u79 79) u91 91)⟩,⟨Z1476,(R Z4887 u78 78),Z1476,Z1476⟩,⟨Z2243,(R Z5478 u91 91),Z2243,Z2243⟩,⟨(R u128 Z3097 128),Z6402,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z887,Z4274,Z7304,Z887⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2430,(R Z5764 u56 56),Z2430,Z2430⟩,⟨Z3382,Z6654,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3707,Z6830,(R u4 Z144 4)⟩,⟨Z1124,(R (R Z4678 u56 56) u114 114),Z7536,Z1124⟩,⟨Z1959,Z5131,Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z5982,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3959 u56 56),(R Z7048 u74 74),(R u4 Z341 4)⟩,⟨Z1310,(R Z4796 u78 78),(R Z7783 u46 46),Z1310⟩,⟨(R u121 Z2126 121),Z5311,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z6222,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4111 u15 15) u79 79),(R (R Z7167 u46 46) u74 74),(R u68 Z590 68)⟩,⟨Z1507,(R (R Z4904 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2278,(R Z5506 u91 91),Z2278,Z2278⟩,⟨(R u128 Z3196 128),Z6474,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z942,(R Z4334 u91 91),Z7357,Z942⟩,⟨Z1729,(R (R Z4999 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2481,Z5787,Z2481,Z2481⟩,⟨Z3430,Z6719,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,(R Z6878 u46 46),(R u68 Z170 68)⟩,⟨Z1163,(R Z4714 u56 56),Z7602,Z1163⟩,⟨(R u103 Z2005 103),Z5186,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2781 117),Z6042,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4010 u78 78),(R Z7072 u74 74),(R u68 Z379 68)⟩,⟨Z1347,(R Z4840 u78 78),Z1347,Z1347⟩,⟨Z2179,Z5390,Z2179,Z2179⟩,⟨(R u121 Z2976 121),Z6298,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z653,Z4154,Z7217,Z653⟩,⟨(R u96 Z1537 96),(R (R Z4927 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2323,(R Z5566 u114 114),Z2323,Z2323⟩,⟨(R u128 Z3291 128),Z6538,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u52 (R u4 Z989 4) 52),(R Z4398 u114 114),(R Z7419 u46 46),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1790 u39 39),(R (R Z5027 u15 15) u79 79),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u128 Z2500 128),(R Z5812 u56 56),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3530,(R (R Z6744 u46 46) u74 74),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z6775 u46 46),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z4579,Z7458,(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R (R (R Z5047 u15 15) u56 56) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2668 52),(R Z5842 u114 114),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z236,Z3835,Z6952,Z236⟩,⟨(R u96 Z1217 96),(R (R (R Z4748 u15 15) u78 78) u79 79),Z7691,(R u96 Z1217 96)⟩,⟨Z2045,(R Z5231 u56 56),Z2045,Z2045⟩,⟨(R u128 Z2893 128),(R Z6122 u74 74),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z461,(R (R Z4050 u15 15) u79 79),(R Z7109 u74 74),Z461⟩,⟨(R u96 Z1438 96),(R (R Z4872 u56 56) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2224,Z5417,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z6340,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4238 u56 56),(R Z7283 u46 46),(R u1 Z814 1)⟩,⟨(R u96 Z1638 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2396 u78 78),Z5692,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3333,Z6602,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z6802 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R Z4649 u114 114),Z7514,Z1108⟩,⟨Z1924,Z5076,Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z5868,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3878,Z7009,Z281⟩,⟨(R u121 Z1271 121),(R (R Z4780 u56 56) u78 78),(R Z7744 u46 46),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5291,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z6178,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4084 u15 15) u79 79),(R Z7140 u74 74),(R u4 Z554 4)⟩,⟨Z1484,(R (R Z4891 u78 78) u114 114),Z1484,Z1484⟩,⟨Z2254,(R Z5487 u91 91),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6418,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z901,(R Z4290 u114 114),Z7322,Z901⟩,⟨(R u1 Z1663 1),(R (R Z4971 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2441 103),Z5769,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3388,(R Z6660 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,Z6839,(R u4 Z155 4)⟩,⟨Z1128,(R Z4686 u114 114),Z7567,Z1128⟩,⟨Z1965,Z5158,Z1965,Z1965⟩,⟨(R u117 Z2748 117),Z5992,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3979 u78 78),(R Z7056 u74 74),(R u4 Z351 4)⟩,⟨Z1316,(R (R Z4806 u78 78) u91 91),(R Z7791 u46 46),Z1316⟩,⟨Z2140,(R (R Z5323 u56 56) u91 91),Z2140,Z2140⟩,⟨(R u57 Z2947 57),Z6254,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,(R (R Z4115 u15 15) u79 79),Z7179,Z605⟩,⟨Z1517,(R (R Z4912 u15 15) u79 79),Z1517,Z1517⟩,⟨Z2290,(R Z5526 u114 114),Z2290,Z2290⟩,⟨Z3211,Z6494,Z3211,Z3211⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4354 u56 56) u91 91),Z7383,(R Z967 u91 91)⟩,⟨Z1738,(R (R Z5014 u15 15) u79 79),Z1738,Z1738⟩,⟨(R u128 Z2486 128),(R Z5796 u114 114),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3470,(R Z6727 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3775,(R Z6892 u74 74),(R u68 Z174 68)⟩,⟨Z1174,Z4726,(R Z7627 u46 46),Z1174⟩,⟨(R u103 Z2011 103),Z5192,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2788 117),Z6058,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4024 u78 78),(R (R Z7078 u46 46) u74 74),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z4845 u56 56) u78 78),Z1358,Z1358⟩,⟨(R Z2186 u74 74),(R Z5397 u114 114),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2999,Z6310,Z2999,Z2999⟩⟩,⟨⟨Z658,Z4170,Z7235,Z658⟩,⟨(R Z1551 u78 78),(R (R (R Z4931 u15 15) u79 79) u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2332,Z5571,Z2332,Z2332⟩,⟨(R u128 Z3298 128),Z6549,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u68 Z1004 68),Z4414,Z7429,(R u68 Z1004 68)⟩,⟨Z1805,(R (R Z5031 u15 15) u79 79),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5816,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3546,Z6750,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R Z6760 u46 46),(R u1 Z7 1)⟩,⟨Z1023,(R Z4498 u56 56),Z7439,Z1023⟩,⟨(R u4 Z1825 4),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u52 Z2576 52),(R (R Z5824 u56 56) u114 114),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3789,Z6907,(R u65 Z202 65)⟩,⟨Z1180,(R (R (R Z4735 u15 15) u78 78) u79 79),Z7644,Z1180⟩,⟨(R u103 Z2020 103),(R Z5204 u56 56),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2819 53),Z6082,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4033 u56 56) u78 78),(R Z7086 u74 74),(R u1 Z405 1)⟩,⟨Z1396,(R Z4860 u78 78),Z1396,Z1396⟩,⟨Z2194,(R (R Z5404 u56 56) u114 114),Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z6322,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z669,Z4186,Z7250,Z669⟩,⟨Z1571,(R (R Z4936 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2345,(R Z5583 u56 56),Z2345,Z2345⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6556 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,Z6784,(R u65 Z29 65)⟩,⟨Z1088,(R Z4606 u56 56),(R Z7475 u46 46),Z1088⟩,⟨(R u53 Z1877 53),(R (R (R Z5052 u15 15) u56 56) u79 79),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u52 Z2680 52),(R Z5849 u56 56),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z250,Z3858,Z6968,Z250⟩,⟨(R u96 Z1226 96),(R Z4754 u78 78),(R Z7708 u46 46),(R u96 Z1226 96)⟩,⟨(R u103 Z2057 103),(R Z5252 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2908 u116 116),(R Z6142 u74 74),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4059 u15 15) u79 79),(R Z7120 u74 74),(R Z514 u15 15)⟩,⟨Z1453,(R (R Z4877 u78 78) u114 114),Z1453,Z1453⟩,⟨Z2236,(R Z5430 u91 91),Z2236,Z2236⟩,⟨Z3062,Z6366,Z3062,Z3062⟩⟩,⟨⟨(R u65 Z851 65),Z4249,Z7296,(R u65 Z851 65)⟩,⟨(R u96 Z1643 96),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z5707,Z2401,Z2401⟩,⟨Z3353,Z6618,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R Z6814 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,(R Z4659 u56 56),Z7523,Z1116⟩,⟨(R Z1948 u46 46),(R Z5084 u56 56),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),Z5954,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3883,(R Z7038 u74 74),(R u103 Z317 103)⟩,⟨Z1289,(R Z4787 u78 78),(R Z7755 u46 46),Z1289⟩,⟨(R u121 Z2112 121),(R (R Z5299 u56 56) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2935 121),Z6198,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7149 u74 74),(R u4 Z563 4)⟩,⟨Z1496,(R Z4897 u78 78),Z1496,Z1496⟩,⟨Z2268,(R (R (R Z5495 u56 56) u91 91) u114 114),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6438,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z916 u114 114),Z4302,(R Z7339 u46 46),(R Z916 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z4976 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z5779 u56 56),Z2461,Z2461⟩,⟨Z3418,(R Z6676 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,Z6845,(R u68 Z163 68)⟩,⟨Z1136,(R Z4693 u56 56),Z7582,Z1136⟩,⟨Z1970,Z5165,Z1970,Z1970⟩,⟨Z2753,Z6010,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R Z3988 u78 78),(R Z7062 u74 74),(R u68 Z366 68)⟩,⟨(R Z1337 u74 74),(R Z4819 u78 78),(R Z7812 u46 46),(R Z1337 u74 74)⟩,⟨(R Z2159 u46 46),Z5339,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),Z6270,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,(R (R Z4120 u15 15) u79 79),Z7193,Z645⟩,⟨(R Z1526 u32 32),(R (R Z4918 u15 15) u79 79),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2308,Z5551,Z2308,Z2308⟩,⟨(R Z3235 u64 64),Z6510,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4374,Z7400,(R u4 Z976 4)⟩,⟨(R Z1762 u114 114),(R (R Z5020 u15 15) u79 79),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2493,(R (R Z5803 u56 56) u114 114),Z2493,Z2493⟩,⟨Z3491,(R Z6735 u74 74),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,Z6767,(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z4558,Z7447,(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),(R (R Z5040 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z5831,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3800,Z6922,(R u65 Z212 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z4741 u15 15) u78 78) u79 79),(R Z7656 u46 46),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u103 Z2025 103),(R Z5213 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2836 117),(R Z6101 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4039 u78 78),(R (R Z7091 u46 46) u74 74),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),(R (R Z4864 u56 56) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2210,(R Z5408 u56 56),Z2210,Z2210⟩,⟨(R u57 Z3014 57),Z6329,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z771,Z4206,Z7259,Z771⟩,⟨(R u96 Z1588 96),(R (R Z4944 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2376,Z5667,Z2376,Z2376⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6578,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z6790,(R u65 Z33 65)⟩,⟨Z1099,(R Z4626 u114 114),Z7501,Z1099⟩,⟨(R u117 Z1905 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),(R (R Z5858 u56 56) u114 114),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z264,Z3866,(R Z6978 u46 46),Z264⟩,⟨(R u57 Z1239 57),(R (R Z4764 u56 56) u78 78),(R Z7723 u46 46),(R u57 Z1239 57)⟩,⟨(R u103 Z2061 103),Z5274,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2920 57),(R (R Z6153 u46 46) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7125 u74 74),(R (R Z540 u79 79) u91 91)⟩,⟨Z1472,(R Z4884 u78 78),Z1472,Z1472⟩,⟨Z2240,(R Z5474 u91 91),Z2240,Z2240⟩,⟨(R u128 Z3085 128),Z6382,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z877,(R Z4254 u91 91),Z7301,Z877⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R (R Z4962 u15 15) u56 56) u79 79) u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2413,(R Z5757 u56 56),Z2413,Z2413⟩,⟨Z3373,(R Z6638 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3694,(R Z6825 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z4672,Z7528,Z1121⟩,⟨Z1954,(R Z5111 u56 56),Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z5970,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3907,(R Z7043 u74 74),(R u4 Z335 4)⟩,⟨Z1300,(R (R Z4793 u78 78) u114 114),(R Z7763 u46 46),Z1300⟩,⟨(R u121 Z2121 121),Z5306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6212,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4107 u15 15) u56 56) u79 79),(R Z7160 u74 74),(R u68 Z580 68)⟩,⟨Z1500,(R Z4901 u78 78),Z1500,Z1500⟩,⟨Z2272,(R Z5502 u91 91),Z2272,Z2272⟩,⟨(R (R Z3181 u46 46) u64 64),Z6462,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z938,(R Z4314 u91 91),Z7353,Z938⟩,⟨Z1720,(R (R Z4993 u15 15) u79 79),Z1720,Z1720⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5784 u56 56),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3425,Z6714,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R Z6865 u46 46),(R u68 Z167 68)⟩,⟨Z1155,Z4705,Z7599,Z1155⟩,⟨Z1974,Z5176,Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R Z6030 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3996 u78 78),(R Z7069 u74 74),(R u68 Z373 68)⟩,⟨Z1342,(R Z4824 u78 78),(R Z7837 u46 46),Z1342⟩,⟨Z2173,(R Z5386 u56 56),Z2173,Z2173⟩,⟨(R u57 Z2956 57),(R Z6280 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4134,Z7202,(R (R Z649 u78 78) u79 79)⟩,⟨Z1531,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1531,Z1531⟩,⟨(R Z2319 u46 46),(R Z5562 u56 56),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 Z3245 128),Z6522,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4393,Z7412,(R u4 Z984 4)⟩,⟨(R Z1787 u39 39),(R (R Z5024 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2497 128),(R Z5807 u56 56),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3501,(R Z6739 u74 74),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,Z6772,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z4573 u56 56),Z7455,(R u117 Z1062 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R Z2662 u116 116),(R Z5838 u114 114),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3823,Z6940,(R u65 Z219 65)⟩,⟨Z1212,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R Z7682 u46 46),Z1212⟩,⟨(R u103 Z2029 103),(R Z5220 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6112 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z452,(R Z4044 u78 78),(R (R Z7103 u46 46) u74 74),Z452⟩,⟨(R u96 Z1431 96),(R Z4869 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2220,(R Z5413 u56 56),Z2220,Z2220⟩,⟨(R u121 Z3028 121),(R Z6334 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4226,Z7265,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1635 96),(R (R (R Z4948 u15 15) u56 56) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2385,(R Z5687 u114 114),Z2385,Z2385⟩,⟨Z3323,(R Z6586 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,Z6798,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R Z4634 u56 56),Z7509,Z1103⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5071,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2725 53),(R Z5864 u56 56),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,Z3875,(R Z6997 u46 46),Z277⟩,⟨(R u57 Z1250 57),(R Z4776 u78 78),Z7736,(R u57 Z1250 57)⟩,⟨Z2072,Z5283,Z2072,Z2072⟩,⟨(R u57 Z2927 57),(R Z6160 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R (R Z4067 u15 15) u79 79),(R Z7132 u74 74),Z546⟩,⟨Z1478,(R Z4888 u78 78),Z1478,Z1478⟩,⟨Z2245,(R Z5479 u91 91),Z2245,Z2245⟩,⟨(R Z3102 u116 116),Z6406,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z888,Z4278,Z7309,Z888⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z4967 u15 15) u79 79),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u103 Z2432 103),Z5765,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3384,Z6656,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,Z6831,(R u4 Z152 4)⟩,⟨Z1125,(R Z4681 u114 114),(R Z7542 u46 46),Z1125⟩,⟨Z1961,Z5148,Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z5985,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R (R Z7049 u46 46) u74 74),(R u4 Z345 4)⟩,⟨Z1311,(R Z4797 u78 78),Z7784,Z1311⟩,⟨(R u121 Z2128 121),Z5312,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z6234,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4112 u15 15) u79 79),Z7173,(R u68 Z592 68)⟩,⟨Z1508,(R (R Z4905 u15 15) u79 79),Z1508,Z1508⟩,⟨Z2282,(R Z5507 u91 91),Z2282,Z2282⟩,⟨(R u128 Z3198 128),(R Z6478 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z956,(R Z4342 u91 91),(R Z7358 u46 46),Z956⟩,⟨Z1734,(R (R Z5000 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u128 Z2483 128),(R Z5790 u114 114),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3452,Z6721,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3759,(R Z6887 u74 74),(R u68 Z171 68)⟩,⟨Z1167,(R Z4718 u56 56),(R Z7619 u46 46),Z1167⟩,⟨(R u103 Z2007 103),(R Z5188 u56 56),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2782 117),Z6046,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z384,(R Z4011 u78 78),(R Z7073 u74 74),Z384⟩,⟨Z1349,(R Z4842 u78 78),Z1349,Z1349⟩,⟨Z2183,(R Z5391 u114 114),Z2183,Z2183⟩,⟨(R u121 Z2978 121),Z6302,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z654,Z4158,Z7219,Z654⟩,⟨(R u96 Z1539 96),(R (R Z4928 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2325,Z5567,Z2325,Z2325⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6542,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u52 (R u4 Z990 4) 52),(R Z4399 u114 114),Z7423,(R u52 (R u4 Z990 4) 52)⟩,⟨(R u103 Z1792 103),(R (R Z5028 u15 15) u79 79),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2502,(R Z5813 u56 56),Z2502,Z2502⟩,⟨Z3531,(R Z6745 u74 74),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,Z6780,(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z4582,Z7461,(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2669 52),(R Z5843 u56 56),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z243,Z3837,Z6961,Z243⟩,⟨(R u96 Z1219 96),(R (R (R Z4749 u15 15) u78 78) u79 79),Z7692,(R u96 Z1219 96)⟩,⟨(R Z2052 u39 39),Z5232,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2894 128),(R Z6126 u74 74),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z462,(R (R Z4052 u15 15) u79 79),(R Z7113 u74 74),Z462⟩,⟨(R u96 Z1439 96),(R Z4873 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2226,(R Z5424 u91 91),Z2226,Z2226⟩,⟨(R Z3050 u91 91),Z6350,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4240 u56 56),Z7284,(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2397 u78 78),(R (R Z5694 u56 56) u114 114),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3337,Z6606,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,Z6803,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,(R Z4652 u114 114),Z7516,Z1110⟩,⟨Z1928,Z5078,Z1928,Z1928⟩,⟨(R u53 Z2729 53),(R Z5871 u56 56),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3879,(R Z7018 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),(R Z4782 u78 78),Z7749,(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z5292 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),Z6182,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4088 u15 15) u79 79),(R (R Z7141 u46 46) u74 74),(R u4 Z555 4)⟩,⟨Z1485,(R (R Z4892 u78 78) u114 114),Z1485,Z1485⟩,⟨Z2259,(R Z5489 u91 91),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6422,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z911,(R Z4291 u114 114),Z7323,Z911⟩,⟨(R u1 Z1666 1),(R (R Z4972 u15 15) u79 79),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u103 Z2444 103),(R Z5770 u56 56),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3412,Z6662,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z6840,(R u4 Z158 4)⟩,⟨Z1129,(R Z4689 u114 114),Z7568,Z1129⟩,⟨Z1966,(R Z5159 u114 114),Z1966,Z1966⟩,⟨(R u117 Z2749 117),Z5994,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3980 u78 78),(R Z7057 u74 74),(R u4 Z352 4)⟩,⟨Z1319,(R (R (R Z4807 u78 78) u91 91) u114 114),Z7797,Z1319⟩,⟨Z2145,(R Z5326 u91 91),Z2145,Z2145⟩,⟨(R u57 Z2948 57),Z6256,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z607,(R (R Z4116 u15 15) u79 79),Z7181,Z607⟩,⟨Z1518,(R (R Z4914 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2291,(R Z5528 u56 56),Z2291,Z2291⟩,⟨Z3231,Z6498,Z3231,Z3231⟩⟩,⟨⟨(R Z968 u91 91),(R Z4358 u91 91),(R Z7384 u46 46),(R Z968 u91 91)⟩,⟨Z1739,(R (R (R Z5015 u15 15) u79 79) u114 114),Z1739,Z1739⟩,⟨Z2489,(R Z5798 u56 56),Z2489,Z2489⟩,⟨Z3471,(R Z6731 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z175,Z3778,(R Z6894 u74 74),Z175⟩,⟨Z1176,Z4727,Z7633,Z1176⟩,⟨(R u103 Z2012 103),(R Z5193 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2789 117),Z6062,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4025 u78 78) u114 114),(R Z7079 u74 74),(R u1 Z395 1)⟩,⟨Z1363,(R Z4846 u78 78),Z1363,Z1363⟩,⟨(R Z2187 u74 74),(R Z5399 u56 56),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u57 Z3000 57),Z6312,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z660,(R Z4174 u56 56),Z7238,Z660⟩,⟨Z1553,(R (R Z4932 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2334,(R Z5572 u114 114),Z2334,Z2334⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6550,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u68 Z1008 68),Z4418,(R Z7430 u46 46),(R u68 Z1008 68)⟩,⟨(R u103 Z1808 103),(R (R (R Z5032 u15 15) u56 56) u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5817 u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3547,Z6751,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z6761,(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),Z4502,(R Z7440 u46 46),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R (R Z5037 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R Z5827 u114 114),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3793,Z6910,(R u65 Z206 65)⟩,⟨Z1182,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z7648 u46 46),Z1182⟩,⟨(R u103 Z2021 103),Z5206,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),(R Z6086 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4034 u56 56) u78 78),(R Z7087 u74 74),(R u65 Z424 65)⟩,⟨Z1398,(R Z4861 u78 78),Z1398,Z1398⟩,⟨Z2196,(R Z5405 u114 114),Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6324,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4190,Z7252,(R Z676 u46 46)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z4937 u15 15) u79 79) u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2346,Z5585,Z2346,Z2346⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6560,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,Z6787,(R u65 Z30 65)⟩,⟨Z1090,Z4612,(R Z7479 u46 46),Z1090⟩,⟨(R u53 Z1879 53),(R (R (R Z5053 u15 15) u56 56) u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u52 Z2681 52),Z5851,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z251,Z3859,Z6972,Z251⟩,⟨(R u96 Z1228 96),(R Z4758 u78 78),Z7718,(R u96 Z1228 96)⟩,⟨(R u103 Z2058 103),Z5268,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2914 57),(R Z6146 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4060 u15 15) u79 79),(R Z7122 u74 74),(R Z515 u15 15)⟩,⟨Z1469,(R (R Z4879 u56 56) u78 78),Z1469,Z1469⟩,⟨Z2237,(R Z5466 u91 91),Z2237,Z2237⟩,⟨(R u52 Z3067 52),Z6370,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z859,Z4250,Z7297,Z859⟩,⟨(R u96 Z1644 96),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2402,Z5754,Z2402,Z2402⟩,⟨Z3355,Z6630,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z6819,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z4665,Z7525,Z1118⟩,⟨(R Z1949 u46 46),Z5086,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2737 117),(R Z5958 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3884,(R Z7040 u74 74),(R u103 Z323 103)⟩,⟨Z1291,(R Z4789 u78 78),Z7756,Z1291⟩,⟨(R u121 Z2115 121),(R Z5302 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2936 121),Z6202,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4104 u15 15) u79 79),(R (R Z7154 u46 46) u74 74),(R u4 Z564 4)⟩,⟨Z1497,(R (R Z4898 u56 56) u78 78),Z1497,Z1497⟩,⟨Z2269,(R (R Z5498 u91 91) u114 114),Z2269,Z2269⟩,⟨Z3158,Z6450,Z3158,Z3158⟩⟩,⟨⟨Z917,Z4306,Z7343,Z917⟩,⟨Z1706,(R (R Z4977 u15 15) u79 79),Z1706,Z1706⟩,⟨Z2463,Z5781,Z2463,Z2463⟩,⟨Z3420,Z6678,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R Z6852 u46 46),(R u68 Z164 68)⟩,⟨Z1137,Z4697,(R Z7584 u46 46),Z1137⟩,⟨Z1971,(R Z5168 u56 56),Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R Z6014 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3990 u78 78) u91 91),(R Z7063 u74 74),(R u68 Z367 68)⟩,⟨(R Z1338 u74 74),(R (R Z4820 u78 78) u114 114),(R Z7823 u46 46),(R Z1338 u74 74)⟩,⟨(R Z2161 u46 46),Z5356,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2953 57),Z6272,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4122,Z7195,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),(R (R Z4919 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2310,Z5552,Z2310,Z2310⟩,⟨Z3237,Z6514,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z978 4),Z4382,Z7401,(R u4 Z978 4)⟩,⟨(R Z1763 u114 114),(R (R Z5021 u15 15) u79 79),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u128 Z2494 128),(R Z5804 u114 114),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3493,(R Z6736 u74 74),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,Z6768,(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),Z4562,Z7448,(R u117 Z1056 117)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5041 u15 15) u79 79),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨Z2659,(R Z5833 u56 56),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z213 65),Z3801,Z6923,(R u65 Z213 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z4742 u15 15) u78 78) u79 79),Z7657,(R (R Z1208 u32 32) u56 56)⟩,⟨(R u103 Z2026 103),(R Z5215 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2843 117),(R Z6102 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4040 u78 78),(R Z7096 u74 74),(R u65 Z431 65)⟩,⟨Z1418,(R Z4865 u78 78),Z1418,Z1418⟩,⟨Z2212,Z5410,Z2212,Z2212⟩,⟨(R u57 Z3015 57),Z6330,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z773,Z4214,Z7260,Z773⟩,⟨Z1594,(R (R Z4945 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2379,Z5669,Z2379,Z2379⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6581,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z6795,(R u65 Z34 65)⟩,⟨Z1100,(R Z4628 u114 114),Z7502,Z1100⟩,⟨(R u117 Z1907 117),Z5057,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R (R Z5859 u56 56) u114 114),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z270,Z3868,Z6979,Z270⟩,⟨(R u57 Z1242 57),(R Z4765 u78 78),Z7724,(R u57 Z1242 57)⟩,⟨(R u103 Z2062 103),Z5278,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2921 57),(R (R Z6154 u46 46) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7128 u74 74),(R Z543 u91 91)⟩,⟨Z1473,(R (R Z4885 u56 56) u78 78),Z1473,Z1473⟩,⟨Z2241,(R Z5476 u91 91),Z2241,Z2241⟩,⟨(R u128 Z3090 128),(R Z6386 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z882,Z4258,Z7302,Z882⟩,⟨(R u96 Z1649 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z5758,Z2428,Z2428⟩,⟨Z3375,Z6642,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z6826,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,(R Z4674 u114 114),Z7534,Z1122⟩,⟨Z1955,Z5113,Z1955,Z1955⟩,⟨(R u117 Z2741 117),Z5974,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3950 u114 114),(R Z7044 u74 74),(R u4 Z339 4)⟩,⟨Z1302,(R Z4794 u78 78),Z7779,Z1302⟩,⟨(R u121 Z2123 121),(R Z5308 u56 56),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6214,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4108 u15 15) u56 56) u79 79),(R (R Z7163 u46 46) u74 74),(R u68 Z581 68)⟩,⟨Z1505,(R Z4902 u78 78),Z1505,Z1505⟩,⟨Z2274,(R (R Z5504 u56 56) u91 91),Z2274,Z2274⟩,⟨(R (R Z3182 u46 46) u64 64),Z6466,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z940,(R Z4322 u91 91),Z7354,Z940⟩,⟨Z1724,(R (R Z4995 u15 15) u79 79),Z1724,Z1724⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5785 u56 56),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3427,Z6716,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R Z6870 u46 46),(R u68 Z168 68)⟩,⟨Z1156,Z4707,Z7600,Z1156⟩,⟨Z1975,Z5177,Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z6034,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4002 u78 78),(R Z7070 u74 74),(R u68 Z377 68)⟩,⟨Z1344,(R Z4825 u78 78),(R Z7843 u46 46),Z1344⟩,⟨Z2174,Z5387,Z2174,Z2174⟩,⟨(R u121 Z2973 121),Z6284,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4142,Z7204,(R Z650 u78 78)⟩,⟨Z1533,(R (R Z4923 u15 15) u79 79),Z1533,Z1533⟩,⟨(R Z2320 u46 46),Z5564,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3247 128),Z6524,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u52 (R u4 Z986 4) 52),Z4395,Z7413,(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1788 u39 39),(R (R (R Z5025 u15 15) u56 56) u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2498,Z5808,Z2498,Z2498⟩,⟨Z3505,(R Z6742 u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z6773,(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z4574 u56 56),Z7456,(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2663 u116 116),(R (R Z5839 u56 56) u114 114),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z225,Z3830,(R Z6942 u46 46),Z225⟩,⟨(R u96 Z1213 96),(R (R (R Z4746 u15 15) u78 78) u79 79),Z7688,(R u96 Z1213 96)⟩,⟨Z2030,Z5226,Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R Z6114 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z453,(R Z4046 u78 78),(R Z7107 u74 74),Z453⟩,⟨(R u96 Z1432 96),(R (R Z4870 u78 78) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2221,(R Z5414 u56 56),Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R Z6336 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4230 u114 114),(R Z7274 u46 46),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z4949 u15 15) u79 79),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2388,(R Z5689 u56 56),Z2388,Z2388⟩,⟨Z3327,(R Z6588 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,Z6800,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R Z4635 u56 56),Z7512,Z1105⟩,⟨(R u117 Z1914 117),Z5072,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z5865 u56 56),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z7005 u46 46),(R Z279 u78 78)⟩,⟨(R u121 Z1268 121),(R Z4777 u78 78),(R Z7737 u46 46),(R u121 Z1268 121)⟩,⟨Z2082,Z5285,Z2082,Z2082⟩,⟨(R u57 Z2928 57),Z6174,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4068 u15 15) u79 79),(R (R Z7133 u46 46) u74 74),(R u4 Z548 4)⟩,⟨Z1479,(R (R Z4889 u78 78) u114 114),Z1479,Z1479⟩,⟨Z2247,(R Z5481 u91 91),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6410,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z890,Z4282,Z7310,Z890⟩,⟨(R u96 Z1653 96),(R (R Z4969 u15 15) u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u103 Z2438 103),Z5767,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3385,(R Z6657 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,Z6834,(R u4 Z153 4)⟩,⟨Z1126,(R Z4682 u114 114),(R Z7557 u46 46),Z1126⟩,⟨Z1963,(R Z5153 u56 56),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z5986,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7053 u74 74),(R u4 Z346 4)⟩,⟨Z1312,(R Z4798 u78 78),(R Z7787 u46 46),Z1312⟩,⟨Z2136,(R Z5313 u91 91),Z2136,Z2136⟩,⟨(R u121 Z2945 121),Z6246,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4113 u15 15) u79 79),Z7175,(R Z595 u74 74)⟩,⟨Z1509,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1509,Z1509⟩,⟨Z2284,(R Z5508 u91 91),Z2284,Z2284⟩,⟨(R u128 Z3200 128),Z6482,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4346 u91 91) u114 114),(R Z7366 u46 46),(R Z964 u91 91)⟩,⟨Z1735,(R (R Z5001 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2484,Z5794,Z2484,Z2484⟩,⟨Z3456,Z6722,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3762,(R Z6888 u74 74),(R u68 Z172 68)⟩,⟨Z1169,Z4722,(R Z7623 u46 46),Z1169⟩,⟨(R u103 Z2008 103),(R Z5189 u56 56),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2783 117),Z6050,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,(R Z4022 u78 78),(R Z7076 u74 74),Z387⟩,⟨Z1352,(R (R Z4843 u78 78) u114 114),Z1352,Z1352⟩,⟨(R Z2184 u74 74),(R Z5393 u56 56),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u121 Z2979 121),Z6304,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z655,Z4162,Z7221,Z655⟩,⟨(R u96 Z1541 96),(R (R Z4929 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2328,(R Z5568 u56 56),Z2328,Z2328⟩,⟨(R u128 Z3295 128),Z6546,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4406 u56 56),Z7424,(R u68 Z999 68)⟩,⟨(R u103 Z1802 103),(R (R Z5029 u15 15) u79 79),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5814,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,Z6748,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z6781,(R u65 Z25 65)⟩,⟨Z1070,(R Z4600 u114 114),(R Z7464 u46 46),Z1070⟩,⟨(R u68 Z1859 68),(R (R Z5049 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u52 Z2670 52),Z5845,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z244,Z3840,Z6965,Z244⟩,⟨(R u96 Z1222 96),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z7693 u46 46),(R u96 Z1222 96)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5233,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u128 Z2899 128),(R Z6130 u74 74),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z464,(R (R Z4053 u15 15) u79 79),(R (R Z7114 u46 46) u74 74),Z464⟩,⟨(R Z1444 u91 91),(R Z4874 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2232,(R (R Z5425 u91 91) u114 114),Z2232,Z2232⟩,⟨Z3052,Z6354,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),Z4242,(R Z7287 u46 46),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2398 u78 78),Z5701,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3341,Z6608,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,Z6808,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z4654,Z7517,Z1113⟩,⟨Z1931,Z5079,Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z5872,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3880,(R Z7023 u46 46),(R Z304 u39 39)⟩,⟨(R u121 Z1280 121),(R Z4783 u78 78),(R Z7750 u46 46),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z5294 u56 56),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z6186,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4092 u15 15) u79 79),(R Z7142 u74 74),(R u4 Z557 4)⟩,⟨Z1487,(R (R Z4893 u78 78) u114 114),Z1487,Z1487⟩,⟨Z2264,(R (R Z5490 u56 56) u91 91),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6426,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4294,Z7333,(R Z913 u114 114)⟩,⟨(R u65 Z1689 65),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z5772,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3413,Z6664,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,Z6842,(R u68 Z160 68)⟩,⟨Z1130,(R Z4690 u114 114),(R Z7574 u46 46),Z1130⟩,⟨Z1967,Z5160,Z1967,Z1967⟩,⟨(R u117 Z2750 117),Z5998,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3982 u78 78),(R Z7058 u74 74),(R u4 Z353 4)⟩,⟨Z1325,(R (R (R Z4809 u56 56) u78 78) u91 91),(R Z7799 u46 46),Z1325⟩,⟨Z2151,Z5333,Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z6258,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z609,(R (R Z4117 u15 15) u79 79),Z7189,Z609⟩,⟨Z1519,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1519,Z1519⟩,⟨Z2293,Z5544,Z2293,Z2293⟩,⟨(R Z3232 u64 64),Z6501,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4362 u91 91),(R Z7388 u46 46),(R Z969 u91 91)⟩,⟨Z1740,(R (R (R Z5017 u15 15) u56 56) u79 79),Z1740,Z1740⟩,⟨(R u128 Z2490 128),Z5800,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3472,(R Z6732 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3780,(R (R Z6897 u46 46) u74 74),(R u1 Z176 1)⟩,⟨Z1177,Z4730,Z7635,Z1177⟩,⟨(R u103 Z2013 103),Z5194,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2805 u114 114),Z6070,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4026 u78 78) u114 114),(R Z7083 u74 74),(R u1 Z398 1)⟩,⟨Z1364,(R Z4847 u78 78),Z1364,Z1364⟩,⟨(R Z2188 u74 74),Z5401,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u57 Z3001 57),Z6314,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z663,(R Z4175 u56 56),Z7242,Z663⟩,⟨Z1564,(R (R (R Z4933 u15 15) u56 56) u79 79),Z1564,Z1564⟩,⟨Z2336,(R (R Z5573 u56 56) u114 114),Z2336,Z2336⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6552,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4489 u114 114),Z7434,(R u68 Z1010 68)⟩,⟨Z1815,(R (R Z5033 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5819 u56 56),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3548,Z6754,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36647 ok36647)
