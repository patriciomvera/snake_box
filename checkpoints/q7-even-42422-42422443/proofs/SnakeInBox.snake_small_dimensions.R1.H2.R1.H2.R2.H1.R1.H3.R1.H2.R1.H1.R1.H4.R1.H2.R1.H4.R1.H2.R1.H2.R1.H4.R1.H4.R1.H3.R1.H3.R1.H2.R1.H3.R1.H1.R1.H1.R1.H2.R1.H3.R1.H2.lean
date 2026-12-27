import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36012 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 13959299132) (lf 90117)) (node (lf 56628540203047) (lf 1117004866700378188) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 9371954891426951331886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 118753900298300) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3375461) (lf 1646761) (lf 1646761)) (node (lf 1062946280693907596) (lf 102266124582956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 1035951066443415606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 6124994650483552600078) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 13691314252) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 136353133035596) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907479) (lf 8412697199984778100822) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023603) (lf 7969822184643240591382) (lf 2023603) (lf 2023603))) (node (node (lf 10805797005) (lf 1116988374025961518) (lf 10805797005) (lf 10805797005)) (node (lf 11584825526706189451290) (lf 7896125292435443646508) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9408965512754617893054) (lf 91270471270436) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3195197) (lf 122058944790596) (lf 1204363)) (node (lf 3825541157) (lf 139647037456462) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 7896125296833490157620) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 13288366150) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 117659421818926) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434569) (lf 8265105217603160948794) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 9529950222) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147957909) (lf 16107233392) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 139652339056726) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 8855464095949909688410) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 122055857782806) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455625232) (lf 1035926879268028468) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 8855446056262632734764) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 124805307662368) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195149) (lf 104464745218086) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 1035947769988956250) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 8855446060660679245876) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664420122824) (lf 1859804) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9961448974183116652550) (lf 3473785) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 126455917625396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898653896) (lf 8265105227498765598796) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718439) (lf 7674566191972782178324) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 981879282806915077) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 131956831289446) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901705) (lf 124803965485068) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264353848) (lf 8191102054232423186464) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 87650737709102135901454371) (lf 123154362794038) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104465954111648) (lf 981880382318624814) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690018337) (lf 11006664740) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 990906279042613296) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3227993) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 1035953267681312868) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 119852807864374) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164704931299370) (lf 747674507984289804) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 12482887738) (lf 16174686383) (lf 16174686383)) (node (lf 5973368901) (lf 9372026965513663807564) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367919390896) (lf 108861583835156) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 8264952087519248678956) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 15234875406) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3113020) (lf 7674728328156437577760) (lf 3113020) (lf 3113020))) (node (node (lf 125905692565667) (lf 1026922978548154426) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 1008901980485697582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 1022435874480783408) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 990910677626060856) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3473719) (lf 14898937916) (lf 286731)) (node (lf 96218610196643) (lf 119855693643854) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035945575395639430) (lf 9371981913024715604014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 811068) (lf 15906676933) (lf 15906676933))) (node (node (lf 1812045835) (lf 3506533) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 119858310889516) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784583) (lf 1035953265466703926) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 6493974567954688507918) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 14362001415) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 15033172046) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110882003) (lf 8486511197877514797142) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 10066821142) (lf 1859763) (lf 1859763))) (node (node (lf 14832328845) (lf 837768495663366196) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998078634) (lf 8855355984270085161004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977997) (lf 124809334931478) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 101166076067876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3547567) (lf 14765572166) (lf 1597587)) (node (lf 12416524455) (lf 1026938371845161046) (lf 12416524455) (lf 12416524455)) (node (lf 1712329) (lf 981883680853704756) (lf 1712329) (lf 1712329)) (node (lf 16711999717) (lf 124809335406672) (lf 16711999717) (lf 16711999717))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 126455514972206) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 8412724206189379584058) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 990906276760911886) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 17046741118) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 131956025983066) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 8855464099248444571744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 96767358402586) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455625232) (lf 1144013270325116980) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195735) (lf 124809335013408) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3260753) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 1144034161180262490) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 918836583665713206) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664419893416) (lf 6124958620587021942796) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 79174434898054) (lf 3375485) (lf 79174434898054) (lf 79174434898054)) (node (lf 62125695672361) (lf 12482723894) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898621072) (lf 8412697194487219961932) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 90169885884436) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 1008900880973791237) (lf 3825475609) (lf 3825475609)) (node (lf 65424633159703) (lf 139654083887216) (lf 65424633159703) (lf 65424633159703)) (node (lf 103972048137830297584074776) (lf 9396051980) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130745) (lf 7305739403486046912544) (lf 16712130745) (lf 16712130745))) (node (node (lf 11476983971) (lf 131950321729590) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 7527109347266800336942) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 1022425978204897318) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326231) (lf 14765391920) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3359067) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1117018060974129252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 139646433083446) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941707) (lf 9395732492) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 117656804573189) (lf 11879456911) (lf 11879456911)) (node (lf 16174686381) (lf 125356808634426) (lf 16174686381) (lf 16174686381)) (node (lf 186922882973764) (lf 1144031961552699470) (lf 186922882973764) (lf 186922882973764)) (node (lf 811091) (lf 122055723565076) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 837765197128482862) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614280857) (lf 9371756731943835041836) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224275530) (lf 1022413882368851988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 7674737335355692335136) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 1116994971095728186) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 1144009971320078382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 15235153968) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 14765457464) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 990906279982137406) (lf 1138821)) (node (lf 1035920284480454790) (lf 125353251864654) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1144013269854765108) (lf 5973286983) (lf 5973286983)) (node (lf 15369543845) (lf 1022435875420307518) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 3457383) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 131952938975276) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 8043699252721969889338) (lf 52232104501263) (lf 52232104501263)) (node (lf 893005) (lf 7969714093854136991758) (lf 893005) (lf 893005))) (node (node (lf 14161207443) (lf 15033475168) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 16643981390) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 9371972927815693402198) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 107762206408726) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832279693) (lf 98965106835508) (lf 14832279693) (lf 14832279693)) (node (lf 9224227823600260169882) (lf 1116987273641574444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 1022405086678351898) (lf 123160135155916) (lf 123160135155916)) (node (lf 3383707) (lf 114360215797796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3260743) (lf 999920077514719312) (lf 106501)) (node (lf 1384613) (lf 1117010364258517078) (lf 1384613) (lf 1384613)) (node (lf 6107537483) (lf 8486466143189543338036) (lf 6107537483) (lf 6107537483)) (node (lf 16175128745) (lf 16846028880) (lf 16175128745) (lf 16175128745))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 12080037940) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 9371954898024021098554) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 14765113358) (lf 7449927759) (lf 7449927759))) (node (node (lf 83573018345606) (lf 810742499852582956) (lf 83573018345606) (lf 83573018345606)) (node (lf 1098979476296319124) (lf 126458870415456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 9150666047623862812768) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 114359544709146) (lf 16712130775) (lf 16712130775))) (node (node (lf 15100813457) (lf 8926117942) (lf 15100813457) (lf 15100813457)) (node (lf 12819308721) (lf 810743595673223214) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479638) (lf 16845635616) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260687) (lf 999920074696146982) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 1035951068658057312) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 112155421147190) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 82472767504396) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 14630469686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745555) (lf 8486511192379956658252) (lf 745555) (lf 745555)) (node (lf 13577312605488510795824) (lf 7674674278363839266836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 1026915282100977708) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813353) (lf 8043564137036567134252) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043081) (lf 1022405085873045518) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 8191183119025716002848) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 24741763391523) (lf 918836587491065914) (lf 24741763391523) (lf 24741763391523)) (node (lf 14161600707) (lf 918829986730311726) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 1130525563401519142) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277083) (lf 104465953177656) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3490139) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 1117019160485757030) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1080981565829988406) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 114358605185036) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 11678031918) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 1144034160575987790) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 7674566193072293806102) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 963865986829303854) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 1026915279751790636) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 1130511268542185492) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1720444884026638398) (lf 114359947362336) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 8412526037914533249156) (lf 981896877879017548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 8265123225404600696878) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1130512370469748792) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 120959030247484) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 14765506622) (lf 1138823)) (node (lf 2751782949) (lf 136348368306254) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 8412553066105004310580) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219142) (lf 15235317828) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11476787339) (lf 3441003) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 11677384750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1008908577555464250) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 7674638246268285353998) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 15436128358) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782372) (lf 125358687682646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804250415255) (lf 8855446081551400173658) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 114359276273686) (lf 8523817079) (lf 8523817079))) (node (node (lf 120956615032972) (lf 1008905281503756340) (lf 120956615032972) (lf 120956615032972)) (node (lf 4094074925) (lf 8265123224305089069100) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 15234973722) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 101166210285606) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155205) (lf 3440973) (lf 14765719640) (lf 1155205)) (node (lf 1400875) (lf 1008926172224684122) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 8855419039062914973748) (lf 13758980291) (lf 13758980291)) (node (lf 16711983305) (lf 15235481688) (lf 16711983305) (lf 16711983305))) (node (node (lf 13758734477) (lf 3375481) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 1080976068271784012) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 82473304375316) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 918828890909671468) (lf 1253401) (lf 1253401)) (node (lf 34638441930803) (lf 126459138850916) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526963769431) (lf 1022405085738827788) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144050661371723990) (lf 90170691190816) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1335331) (lf 119855693643830) (lf 1335331) (lf 1335331)) (node (lf 104465954111648) (lf 837765192095285294) (lf 104465954111648) (lf 104465954111648)) (node (lf 139653010940118) (lf 1022424878559035428) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227925) (lf 11811651632) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204817) (lf 3473751) (lf 204817) (lf 204817)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531337228) (lf 1026932871938015286) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909355) (lf 7674566187574735667212) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 16107044918) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 936830091722719252) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 1116987274514333740) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119897) (lf 6862999537914772619308) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454570696) (lf 1130512367651176462) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056411) (lf 936836688792485920) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 963872580610506759) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167947843) (lf 9150503890549486485550) (lf 5167947843) (lf 5167947843)) (node (lf 123710025179297) (lf 96763667513392) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 8191246182614638837816) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3408225) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 1144050653720461432) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 1035947767908483126) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 122055186694156) (lf 2056395) (lf 2056395))) (node (node (lf 7674638256168252850316) (lf 1089590) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1144039658134208590) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 90170020102166) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868947) (lf 1008901983103090734) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8264979109117012951084) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 16845537300) (lf 121510733439131) (lf 121510733439131)) (node (lf 1148555360443678942) (lf 14765260832) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 30239321546787) (lf 1026932874152804428) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630687948871) (lf 9371927869829187059758) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 16845832248) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 936857579513495612) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 14496235580) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1144026464464650316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 8855464071760653877294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1603340847750594628) (lf 124809065988156) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 112161729380396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 1080987063388209206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 82472901722126) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 1105998) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 139651667968076) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8855419057754612645974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 8191183113528157863958) (lf 2056403) (lf 2056403))) (node (node (lf 14832378011) (lf 1144009971790233646) (lf 14832378011) (lf 14832378011)) (node (lf 11584834533905444192282) (lf 8043699245025388494892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029609626) (lf 1130512368188047382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3244349) (lf 114362497499206) (lf 1335435)) (node (lf 3825606697) (lf 981902375571374166) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 8265060178308352278580) (lf 14564270277) (lf 14564270277)) (node (lf 15503777959) (lf 15235334214) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 119858445107246) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192783) (lf 8855401027962940342330) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994217999302828) (lf 104463134605326) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 810731505810817156) (lf 16644087928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 123159932829786) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 9371972930014716657754) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 87971265249306) (lf 8523800663) (lf 8523800663))) (node (node (lf 158336117121048) (lf 1035926879402246196) (lf 158336117121048) (lf 158336117121048)) (node (lf 69823216705583) (lf 9371954890327439704108) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1022431475360464928) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 990899681301659686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3457359) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 1035947770123173978) (lf 11745468587) (lf 11745468587)) (node (lf 981896882577490058) (lf 9371954894725486215220) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117024664420122792) (lf 2056412) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 8412679180088710447180) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 7969714097152671875092) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797333) (lf 981879285692973100) (lf 2214797333) (lf 2214797333)) (node (lf 65424767508503) (lf 136354877866086) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120901657) (lf 1130511268005314572) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988264353848) (lf 91270202834976) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11208532131) (lf 125353251864630) (lf 11208532131) (lf 11208532131)) (node (lf 12349472928) (lf 1008901980485500974) (lf 12349472928) (lf 12349472928)) (node (lf 53332689952801) (lf 15235055652) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 114361021104176) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1080989263820882020) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 123151745400886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 91268860657676) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 1105925) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 117660227125306) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973368853) (lf 981902372551442510) (lf 5973368853) (lf 5973368853)) (node (lf 974947) (lf 114359142055956) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 810743599498428462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 8412526040109193527340) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454455960) (lf 16845488142) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 25502253116) (lf 7969876233336327274528) (lf 25502253116) (lf 25502253116))) (node (node (lf 125906229436579) (lf 1026922978682372154) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 1035923578652573742) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709622460577) (lf 124809335144496) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260709) (lf 8191327247407931654200) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 7969885257028256448574) (lf 548875)) (node (lf 127005338427555) (lf 119855827861582) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 837768490630168628) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1859644) (lf 15906676901) (lf 15906676901))) (node (node (lf 1812062219) (lf 3359079) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 123156845821996) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 1144039658134208566) (lf 44535523106831) (lf 44535523106831)) (node (lf 893029) (lf 6789122473134578204686) (lf 893029) (lf 893029))) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 15301640270) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 8855446079352376918102) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 990896381692985366) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 918833288956182580) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998078618) (lf 9371864818334892130348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 1022439171270885398) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 936838887815741476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3260741) (lf 122059079008326) (lf 1597603)) (node (lf 1384615) (lf 1035945571099918422) (lf 1384615) (lf 1384615)) (node (lf 1777865) (lf 1116991671688085556) (lf 1777865) (lf 1777865)) (node (lf 15504023753) (lf 1022439175163199568) (lf 15504023753) (lf 15504023753))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458762415) (lf 131953073193006) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 8486511182484352008250) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 114358739402766) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 17046683655) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 136354072559706) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 9371972933313251541088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 101165404979226) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319065) (lf 1144013270459334708) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 1022439171941974048) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 990906278371524646) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3342673) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 1026943869269082208) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 981886979388424246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664285675688) (lf 7674485122781442850828) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 95667176464518) (lf 3391869) (lf 95667176464518) (lf 95667176464518)) (node (lf 62125695672337) (lf 13690830902) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609772716176) (lf 8486484170782192386124) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792662171728) (lf 747678906030800916) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5972959257) (lf 1008900883457245228) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 139654620758136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 15234859020) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 7674674284960909033504) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013854883) (lf 136348368306230) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 7896044228741662457902) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 1130512369261789222) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162395) (lf 122057602613296) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3391835) (lf 1384583) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 1144039658604183652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 981902372551442486) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 104463000387596) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 11543085061) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833297) (lf 126456320278586) (lf 132503030833297) (lf 132503030833297)) (node (lf 186922882973716) (lf 1008926169741606990) (lf 186922882973716) (lf 186922882973716)) (node (lf 811059) (lf 84672461881366) (lf 811059) (lf 811059))) (node (node (lf 1270046982567772170) (lf 918829990421299246) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16711622825) (lf 837764092583657516) (lf 16711622825) (lf 16711622825)) (node (lf 1558297154224275482) (lf 1022418280415428628) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640414) (lf 108862389141536) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 125906229502117) (lf 1144016568860000314) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8043744282121173909550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 16845766704) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 122058139484216) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 114361960628286) (lf 1204357)) (node (lf 1035923583082487942) (lf 125353386082382) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 7896044232040197341236) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 120959030550590) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476770955) (lf 3539303) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 136350985551916) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 8412634134196832010298) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892973) (lf 87970459942926) (lf 892973) (lf 892973))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 17046683726) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 8855473100950141190230) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 7969885235038023893014) (lf 16443547829) (lf 16443547829))) (node (node (lf 87971266199692) (lf 963869285364187188) (lf 87971266199692) (lf 87971266199692)) (node (lf 33539064504365) (lf 8265105209906579554348) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1022408385213284378) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 118758262374436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3342663) (lf 14765654096) (lf 172037)) (node (lf 12416589993) (lf 1117010364392734806) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 8855401024664405458996) (lf 6107553867) (lf 6107553867)) (node (lf 16712081637) (lf 124809335472216) (lf 16712081637) (lf 16712081637))) (node (node (lf 112711552835723) (lf 3473779) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 102266661453876) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 8486529196882861523002) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 122055320911886) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 810742499986800684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 9372026976508780085344) (lf 6510288983) (lf 6510288983)) (node (lf 17114783975) (lf 118757591285786) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843361) (lf 9060335670) (lf 1843361) (lf 1843361)) (node (lf 12819308705) (lf 8043591159733843034158) (lf 12819308705) (lf 12819308705)) (node (lf 123160269373654) (lf 1022408385884373028) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326223) (lf 14765309990) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139269) (lf 3473749) (lf 139269) (lf 139269)) (node (lf 12550758539) (lf 1080987064797626464) (lf 12550758539) (lf 12550758539)) (node (lf 12248998395249496195084) (lf 963882476215304246) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 892971) (lf 84671790792716) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3506557) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 15033172022) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 8855446073854818779212) (lf 6107619411) (lf 6107619411)) (node (lf 16175194321) (lf 7969822183543728963604) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 8264925065921484406828) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043033) (lf 1130494775464869902) (lf 136903762043033) (lf 136903762043033)) (node (lf 16711884985) (lf 101165807632416) (lf 16711884985) (lf 16711884985))) (node (node (lf 55528894341157) (lf 102263507501114) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 8043699246124900122670) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 11140882470) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 990899682509619256) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3539291) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 1144040758115811430) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 1144031961552699446) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958059) (lf 118756651761676) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 11678048302) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 13690847308) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1080987063388209230) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056437) (lf 7969714098252183502870) (lf 2056437) (lf 2056437))) (node (node (lf 12550627467) (lf 981880385204600878) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399027) (lf 1116987273641377836) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610379350227) (lf 1022435872601735188) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884494345342271550) (lf 990910676015448096) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526040113556504708) (lf 1008918473160097797) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8412697177994545545262) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1130525564609478712) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 12751192124) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 990906280384790596) (lf 1204359)) (node (lf 3288670247) (lf 136348502523982) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 8855274923874838855732) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219110) (lf 1022435875957178438) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 13624270987) (lf 3457387) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523156041) (lf 1026922976333381690) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177901) (lf 96766553096206) (lf 16175177901) (lf 16175177901))) (node (node (lf 3556941843) (lf 15435874311) (lf 3556941843) (lf 3556941843)) (node (lf 11363464596172608782356) (lf 126458199326806) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609976631447) (lf 9150593986731289870426) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 118757322850326) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017686156) (lf 1008905281637974068) (lf 120957017686156) (lf 120957017686156)) (node (lf 1423171021246464044) (lf 8412697176895033917484) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690001999) (lf 1022407286104293408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 882796790993616934) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3457357) (lf 122060286967896) (lf 1220741)) (node (lf 3154485291) (lf 1008926172358901850) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 9371927873127721943092) (lf 14698520779) (lf 14698520779)) (node (lf 16711983273) (lf 16846094424) (lf 16711983273) (lf 16711983273))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 119858847760436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 1117004865827618892) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 84672327663636) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 94566926106668) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796967) (lf 131956697071716) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1022407284762116108) (lf 6510288969) (lf 6510288969)) (node (lf 2039929) (lf 7231871362397781671968) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 119855827861558) (lf 2617548835) (lf 2617548835)) (node (lf 12752191664) (lf 918829986595913774) (lf 12752191664) (lf 12752191664)) (node (lf 139652943790294) (lf 1130511269615927332) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277077) (lf 104465416306736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335889) (lf 3490135) (lf 335889) (lf 335889)) (node (lf 26941055131661) (lf 1144037459580928096) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1035940071326974006) (lf 114912724082885) (lf 114912724082885)) (node (lf 811083) (lf 8191075021639542636556) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 16643981366) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 9371972922318135263308) (lf 14698569923) (lf 14698569923)) (node (lf 16175177905) (lf 9932603412) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877013) (lf 1116987274648551468) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 7527082324569524437036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 124809334865934) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 10737909792) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414894044227608580) (lf 981886982274367546) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6778560579) (lf 9371864819434403758126) (lf 6778560579) (lf 6778560579)) (node (lf 123710025113761) (lf 124806381404208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 108863999754296) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646737) (lf 3440993) (lf 1646737) (lf 1646737)) (node (lf 792728653582860428) (lf 95669054717996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 1117012562409111606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 5903624714399380570126) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 1105974) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 125358016593996) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1117019159478976590) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 91269531746326) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868939) (lf 1026916381478387758) (lf 120409073868939) (lf 120409073868939)) (node (lf 11584834534455804051498) (lf 8412553061706957799468) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245066907) (lf 1022405086409916438) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678910) (lf 122056528871456) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30239724216359) (lf 1026932874287022156) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 8412724199592309817390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 104460248924220) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 13288128572) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 122060555403324) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1144026464598868044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 9371972905825460846638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1603340847750594596) (lf 14764761148) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 11543363628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 1117015860944044086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925805) (lf 84671925010446) (lf 925805) (lf 925805))) (node (node (lf 10134659219) (lf 14362001413) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 14362001486) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 9371927891819419615318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 101165136543766) (lf 2056371) (lf 2056371))) (node (node (lf 10403094669) (lf 98964972421172) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276699) (lf 8265060173910305767468) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1022431474689376278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 828752495416639524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3277117) (lf 118760544075846) (lf 1597579)) (node (lf 11342766245) (lf 1008923973201428566) (lf 11342766245) (lf 11342766245)) (node (lf 1646789) (lf 8855355988668131672116) (lf 1646789) (lf 1646789)) (node (lf 9076870067985174806694) (lf 16845946950) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 123156980039726) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412305) (lf 8265123232001670463546) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 107761669537806) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 9371981937213971415130) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 90170288537626) (lf 8523800631) (lf 8523800631))) (node (node (lf 158336117121040) (lf 1080962875541815348) (lf 158336117121040) (lf 158336117121040)) (node (lf 69823216672815) (lf 8855464070661142249516) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 1022435873407041568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 107763280150566) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1080983766262743130) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 9371972909123995729972) (lf 1679437) (lf 1679437)) (node (lf 1080990369708572840) (lf 16846143582) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 136351522422836) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823225868432) (lf 8855401037858544992332) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114718383) (lf 87970862596116) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 981879282806915079) (lf 3825410069) (lf 3825410069)) (node (lf 30239992635415) (lf 139653412798566) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1022431474018287628) (lf 66526963769417) (lf 66526963769417)) (node (lf 206716306915384) (lf 7674638256163890004000) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 11476967587) (lf 125353386082358) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1116988373153005614) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 16845668388) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 118759067680816) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1106053) (lf 3293529) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 1080989263955099748) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 126450682937398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 96766418878476) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 9060139013) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 119859250413626) (lf 11879686313) (lf 11879686313)) (node (lf 5570600981) (lf 1008923970718318670) (lf 5570600981) (lf 5570600981)) (node (lf 974931) (lf 118757188632596) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 95666437537838) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8855247897879028072492) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 25502253116) (lf 8191237162221244547104) (lf 25502253116) (lf 25502253116))) (node (node (lf 99517413531813) (lf 1035930177802911802) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 1080959575597367342) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764496) (lf 1130525564072607792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309861) (lf 118759604551736) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 108864402407486) (lf 286739)) (node (lf 783718705347707014) (lf 123154228576334) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 981883680853508148) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 2056252) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3408231) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994343) (lf 125355869110316) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 1117019159478976566) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 720654009731645454) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 14630821978) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 15435874382) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 9371954913417183887446) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 104463671476246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378005) (lf 918833289090400308) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998013082) (lf 1008900880974069804) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 1130525562327777302) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 11006345252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 990910679236673616) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1144013269854961716) (lf 1663051) (lf 1663051)) (node (lf 16712081639) (lf 13959454800) (lf 16712081639) (lf 16712081639))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 136351119769646) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 8855446063959214129210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 118756785979406) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238889312262) (lf 17046757502) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061472918) (lf 8855473106447699329120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 10335256602) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813465) (lf 102263507337270) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866543) (lf 810743594062610478) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862871) (lf 10738229280) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211535) (lf 114360350015526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1026943869403299936) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 1008908577555300406) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 78074720927756) (lf 909421) (lf 909421))) (node (node (lf 95667109314694) (lf 3416479) (lf 95667109314694) (lf 95667109314694)) (node (lf 11215841098488869093392) (lf 639030) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 9371927886321861476428) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 91269397528596) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5973155865) (lf 1008900883591462956) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 6641611587432091074604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 16845471756) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114393) (lf 7969822190140798730272) (lf 16712114393) (lf 16712114393))) (node (node (lf 8338730055520019054755) (lf 139646903238710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8043618181331607306286) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 1022431475763118118) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195163) (lf 936849882932019256) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3440987) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1144039658738401380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 1008923970718318646) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 107761535320076) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 11543814188) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 131953878499386) (lf 16174686377) (lf 16174686377)) (node (lf 186922480205844) (lf 1035947767908483150) (lf 186922480205844) (lf 186922480205844)) (node (lf 679987) (lf 6789122477532624715798) (lf 679987) (lf 679987))) (node (node (lf 1270064574753816586) (lf 95666437734446) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16711622809) (lf 981879282806997036) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224209946) (lf 124804502355988) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563640382) (lf 990906277968871456) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6641602578041397330052) (lf 112159112151116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 8265105211006091182126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976446263456) (lf 124806918275128) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 936853181466918972) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 990910678028714046) (lf 1335429)) (node (lf 1035923583015338118) (lf 126452897726542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 8043618184630142189620) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 12751495230) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743823) (lf 139649520484396) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 963872580610670650) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 90169483231246) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 15301910628) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 119861129461846) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 9371981935014948159574) (lf 135804250415303) (lf 135804250415303)) (node (lf 136355885383860) (lf 108861718052886) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 120957017735316) (lf 981883683739484212) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094124085) (lf 8855401020266358947884) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 124804905009178) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 14765293604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3375437) (lf 122059750096976) (lf 303109)) (node (lf 1450153) (lf 1144031962157006934) (lf 1450153) (lf 1450153)) (node (lf 5302214667) (lf 8265123228703135580212) (lf 5302214667) (lf 5302214667)) (node (lf 16175112393) (lf 1022439175700070488) (lf 16175112393) (lf 16175112393))) (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 131404458745999) (lf 112162266251316) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579145) (lf 9371972912422530613306) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735119) (lf 5903633724897170210836) (lf 8523735119) (lf 8523735119))) (node (node (lf 117657945956486) (lf 94566925910060) (lf 117657945956486) (lf 117657945956486)) (node (lf 1098977826827436180) (lf 136354475212896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 9371981942711529554020) (lf 5973401673) (lf 5973401673)) (node (lf 17114783959) (lf 999920073890840602) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813465) (lf 117656670355510) (lf 15100813465) (lf 15100813465)) (node (lf 12819243169) (lf 8264952088618760306734) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621479638) (lf 1022418281489170468) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178773) (lf 122056931524646) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204805) (lf 3490133) (lf 204805) (lf 204805)) (node (lf 6862972516324592599178) (lf 1080987064931844192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 981896874993221686) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909411) (lf 6051252709085342334988) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3539325) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 15301640246) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 9371954907919625748556) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 990893083023835156) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877015) (lf 1080958477495304236) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136297) (lf 8855220876281263800364) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930377) (lf 1022413881966198798) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 882793492458733600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88253503491431971867082756) (lf 102263641718842) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 8265060175009817395246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 15235072038) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211553) (lf 107764488110136) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3318163) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1144046255673950320) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1008926169741606966) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 999920072951316492) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 12080685108) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1117015860944044110) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007267) (lf 87970996813846) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 981880385338818606) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399003) (lf 1144008871808253996) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350219) (lf 124809334915092) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204310257855) (lf 118757993938976) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526040113757855876) (lf 1008918475643289676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151028807) (lf 8855419035764380090414) (lf 56630151028807) (lf 56630151028807)) (node (lf 811075) (lf 12348842040) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 936856480001851452) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 999920076709412932) (lf 1335431)) (node (lf 3825541159) (lf 139646903238734) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 9371783757939645825076) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 124809335324742) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3506539) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 112161863598126) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 1116994970222968890) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 101164599672846) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836929063844724740) (lf 15436144742) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363464594523139899412) (lf 131955757547606) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211661586583) (lf 9371954915616207143002) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 999920073622405142) (lf 8121147479) (lf 8121147479))) (node (node (lf 1318945) (lf 1026919680013271092) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9371927868729675431980) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1022408385615937568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 11140562982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3490125) (lf 14899970142) (lf 1351813)) (node (lf 3959791659) (lf 1026940570734198874) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 8412724202890844700724) (lf 13758980235) (lf 13758980235)) (node (lf 16712081609) (lf 124809469722718) (lf 16712081609) (lf 16712081609))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 123157382692916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353737) (lf 1144026463994495052) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 6789122476433113088020) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 94567060324396) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 136354743648356) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 1022408384273760268) (lf 8120967257) (lf 8120967257)) (node (lf 206716307161176) (lf 7674593220167616217120) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2885984291) (lf 123151745204229) (lf 2885984291) (lf 2885984291)) (node (lf 12752191648) (lf 95662746550318) (lf 12752191648) (lf 12752191648)) (node (lf 1843297) (lf 1022431475628900388) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 107763951239216) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598033) (lf 3178841) (lf 598033) (lf 598033)) (node (lf 33538124898317) (lf 1144037459715145824) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301387) (lf 1117004865827602486) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 87970325725196) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 17046683702) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 8855473095452583051340) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 104463537258516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 1144008872278605868) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 7896017206044386557996) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570648) (lf 1130525561790906382) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3113068) (lf 104464342564896) (lf 3113068) (lf 3113068))) (node (node (lf 99517145063587) (lf 1008908577555300357) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778593349) (lf 963865983540903982) (lf 6778593349) (lf 6778593349)) (node (lf 123709890961617) (lf 1022424879364341808) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506467) (lf 990906279579484216) (lf 3506467) (lf 3506467)))) (node (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907620) (lf 98967589650476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 1144034160575987766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 81373390077966) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 126457528238156) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470487) (lf 1144040757645852750) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023651) (lf 96767089967126) (lf 2023651) (lf 2023651))) (node (node (lf 981886983751221386) (lf 1035923580733145134) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11584834534455804051482) (lf 9150422824656682041388) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555360443547838) (lf 747687702123823140) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 56628003282983) (lf 1035940073407561804) (lf 56628003282983) (lf 56628003282983)) (node (lf 118210990497987) (lf 8855446057362144362542) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859779) (lf 124807723647036) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 120960238354492) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 1802300) (lf 155659)) (node (lf 88859811120685952419553286) (lf 117656804573262) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575462789254) (lf 8855473078959908634670) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13134568224772871192612) (lf 15235514428) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1006739467) (lf 3457381) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 1144037459110920246) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 6125039686479826386958) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 14630469710) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 8412724221582542372950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 936831191234347030) (lf 1859795) (lf 1859795))) (node (node (lf 14832328853) (lf 98965106638900) (lf 14832328853) (lf 14832328853)) (node (lf 105015911211163) (lf 8412634126500250615852) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1022435872735952918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 7674674287159932289060) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3350935) (lf 999920076843630662) (lf 1335443)) (node (lf 11879653543) (lf 1008923973335646294) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 9371864822732938641460) (lf 14564335817) (lf 14564335817)) (node (lf 16175128805) (lf 1022435876628267088) (lf 16175128805) (lf 16175128805))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 125356003328046) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434513) (lf 8412697184591615311930) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 108861181181966) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632912558071889926) (lf 17046683653) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025317) (lf 126458467762266) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 8486529217773582450784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 91269800181786) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089471455625232) (lf 1116991672560844852) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 9371972904725949218860) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 120957017284640) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 7969885243834116915238) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1117012563281772634) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 9372026952319524274228) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117019166727536808) (lf 5903597691702104670220) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 783705509597364358) (lf 3219847) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688745) (lf 139650057355316) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898653840) (lf 8265123241897275113548) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144046262788341934) (lf 7674584206371291693076) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972893717) (lf 981879285827190828) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 124809334849548) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130777) (lf 96767761055776) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013838499) (lf 126452763508790) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1144009971319881774) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 124805710315558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 999920075367235632) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3342681) (lf 1187975) (lf 1187975)) (node (lf 59927477723149) (lf 1117018060839911524) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510062301381) (lf 136347495546934) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 101164465455116) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 8925921287) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 123157785346106) (lf 11879686289) (lf 11879686289)) (node (lf 5973254165) (lf 1080981565829988430) (lf 5973254165) (lf 5973254165)) (node (lf 974899) (lf 14765162516) (lf 974899) (lf 974899))) (node (node (lf 50031738707987) (lf 95666571755566) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280873) (lf 9150395803058917769260) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909840411) (lf 1022407285298987028) (lf 52232909840411) (lf 52232909840411)) (node (lf 25502253116) (lf 107762877497376) (lf 25502253116) (lf 25502253116))) (node (node (lf 125905692598437) (lf 1080966174076698682) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 1116988373153202222) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 11811971120) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162407) (lf 999920075904106552) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 7969930293024530235454) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 123154362794062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1008905279020384308) (lf 5436416071) (lf 5436416071)) (node (lf 16443547813) (lf 972881979761164350) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3424615) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 126455380754476) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 7896125300132025040954) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693613) (lf 7674566188674247294990) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834773) (lf 16107044942) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881991) (lf 8855464093750886432854) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114405) (lf 990899680227917846) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832377997) (lf 98964972617780) (lf 14832377997) (lf 14832377997)) (node (lf 1126002723126591642) (lf 1026915279751987244) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 16845553686) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 104464611000356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3162439) (lf 118761215164496) (lf 1089541)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 8265105214304626065460) (lf 5302231115) (lf 5302231115)) (node (lf 16175128777) (lf 15235416144) (lf 16175128777) (lf 16175128777))) (node (node (lf 11610988683) (lf 3391859) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904783) (lf 139649654702126) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298454544) (lf 9150593969139103825978) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 999920073085534222) (lf 8523735143) (lf 8523735143))) (node (node (lf 118207768879251) (lf 783720902088310828) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098979476296319140) (lf 125359358771296) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 9371981940512506298464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 104463939911706) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 112159112134710) (lf 1319057) (lf 1319057)) (node (lf 139650796044462) (lf 6862999539014284247086) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699612375) (lf 15235022880) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244303) (lf 118758396592166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 1035951068523839584) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1116994970222805046) (lf 59928820162573) (lf 59928820162573)) (node (lf 893027) (lf 81373255860236) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 14362001462) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 712787) (lf 8412724216084984234060) (lf 712787) (lf 712787)) (node (lf 13577312605488510795824) (lf 96766955749396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 1026915281966759980) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 6862972516317008347180) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1130485979371716622) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114361) (lf 990893083829141536) (lf 16712114361) (lf 16712114361))) (node (node (lf 1351717) (lf 139647037456438) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8264979110216524578862) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 124809335062566) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 12348522552) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187973) (lf 3473755) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1117019160351539302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1035945568885194806) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 108861046964236) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 136351925076026) (lf 16174686353) (lf 16174686353)) (node (lf 186922882859028) (lf 1080983764853276750) (lf 186922882859028) (lf 186922882859028)) (node (lf 1666396739890462770) (lf 7231844335302459260950) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12550627475) (lf 95666571952174) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424494424216) (lf 1008900880973873196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558295504352788506) (lf 1022421578950361108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563509310) (lf 8191291205416773091360) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8412490009117514285188) (lf 963882479503720524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 8855401021365870575662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013430876934635680) (lf 882806688678707256) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391789) (lf 972881979022753852) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 118760007204926) (lf 1597573)) (node (lf 1384489) (lf 131950321729614) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 8264979113515059462196) (lf 5973352521) (lf 5973352521)) (node (lf 61029808136231) (lf 15235268670) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403045515) (lf 3391851) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 98967723868206) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 981886979388588090) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 91268994875406) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 15301927012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 8412724223781565628506) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 990906277297782806) (lf 2023543) (lf 2023543))) (node (node (lf 120957017735308) (lf 1008905279020367877) (lf 120957017735308) (lf 120957017735308)) (node (lf 4094124077) (lf 9150548925446248644652) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 124809334964250) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 96768163708966) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3391821) (lf 999920078051590232) (lf 565253)) (node (lf 1515689) (lf 1008926169741606917) (lf 1515689) (lf 1515689)) (node (lf 6107521091) (lf 8412697181293080428596) (lf 6107521091) (lf 6107521091)) (node (lf 16175112361) (lf 14496325720) (lf 16175112361) (lf 16175112361))) (node (node (lf 13758505101) (lf 3252619) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 12080234548) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 1008918473160114252) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735087) (lf 6789077440436839301140) (lf 8523735087) (lf 8523735087))) (node (node (lf 117657878806662) (lf 837764097616855084) (lf 117657878806662) (lf 117657878806662)) (node (lf 1098979476296204436) (lf 139653010145376) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901719) (lf 9372026978707803340900) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 122056126218266) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813457) (lf 117656804573238) (lf 15100813457) (lf 15100813457)) (node (lf 12416589985) (lf 9371756733043346669614) (lf 12416589985) (lf 12416589985)) (node (lf 139653010940122) (lf 124805576097828) (lf 139653010940122) (lf 139653010940122)) (node (lf 3195157) (lf 101166881374256) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335877) (lf 3424599) (lf 335877) (lf 335877)) (node (lf 1417261) (lf 1117015861816655968) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 1008918473160097846) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909387) (lf 720652910220017676) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3359103) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 15435874358) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 8486529206778466173004) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 101165002326036) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 1080958477629521964) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136281) (lf 810742494550982700) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930329) (lf 1022425976594284558) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 891800691847692320) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 963872583764852794) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 8855355985369596788782) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 16845684774) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 7969885253729721565240) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3375457) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 1144046255808168048) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1026940568519524406) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 14765096972) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1144037459110920270) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 738672806287671318) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 1008901982968873006) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487963) (lf 8043618180232095678508) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610379350171) (lf 15234924564) (lf 122610379350171) (lf 122610379350171)) (node (lf 140203773386943) (lf 999920074293493792) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1368103) (lf 1008918475777507404) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9150566940944269787182) (lf 56630687899719) (lf 56630687899719)) (node (lf 811043) (lf 15235219512) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 13153894460) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 14765555780) (lf 1597575)) (node (lf 3288670245) (lf 139646433083399) (lf 3288670245) (lf 3288670245)) (node (lf 1646791) (lf 918833285265195060) (lf 1646791) (lf 1646791)) (node (lf 16040911047) (lf 1022439174492110918) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3539307) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 11677581358) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434573) (lf 8043744288718243676218) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 936826793187835918) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 16107217008) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 136353804124246) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 8486529214475047567450) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 14765178902) (lf 8121147447) (lf 8121147447))) (node (node (lf 158331889188880) (lf 1026919680147488820) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638576148527) (lf 8486511174787770613804) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 1022413883174158368) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 990896382766727206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3408207) (lf 1613957) (lf 1613957)) (node (lf 3154468899) (lf 1026940570868416602) (lf 3154468899) (lf 3154468899)) (node (lf 14698504387) (lf 8486511179185817124916) (lf 14698504387) (lf 14698504387)) (node (lf 16712081577) (lf 1802339) (lf 16712081577) (lf 16712081577))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 125356405981236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353681) (lf 8043744298613848326220) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 7305631310497920057364) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 963864887317676076) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 139653278580836) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288921) (lf 1022413881831981068) (lf 6510288921) (lf 6510288921)) (node (lf 206716307161144) (lf 7969741125347505913888) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 3422855203) (lf 123154228576310) (lf 3422855203) (lf 3422855203)) (node (lf 12752126112) (lf 963865983540707374) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018385) (lf 124809335046180) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 108863462883376) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3211609) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 1035953267547095140) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 1144026463994478646) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 90169349013516) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 112162668904506) (lf 11879702673) (lf 11879702673)) (node (lf 981902380672499858) (lf 9371981929517390020684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16174948529) (lf 107762072190996) (lf 16174948529) (lf 16174948529))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 8043591158634331406380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 9530269710) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 25502253116) (lf 7305793446681575456800) (lf 25502253116) (lf 25502253116))) (node (node (lf 99517413499043) (lf 1008908580038639674) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778626117) (lf 981880382318821422) (lf 6778626117) (lf 6778626117)) (node (lf 123709890961569) (lf 1130512369932877872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 114361557975096) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 11543167020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1026943867054456886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 5903633721598635327502) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422724115) (lf 12483354682) (lf 3422724115) (lf 3422724115)) (node (lf 12550840499) (lf 131955086458956) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 8265123247394833252438) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 7305739397988488773654) (lf 2023635) (lf 2023635))) (node (node (lf 10805797013) (lf 1080959577006932014) (lf 10805797013) (lf 10805797013)) (node (lf 11584834534455803985946) (lf 9371783753541599313964) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224371956933029675210) (lf 1130500273559961622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555359906676926) (lf 7674593222366639472676) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540153895) (lf 1080976069681348684) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 9150593962542034059310) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 124808529051708) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 999913472794427452) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p36012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d404149519af218fc31e8950a30706741e149519c1a460c1ca8950a30719bc3ad89e313c2460c8c5808292a31c1433d86f316c62544198518b8dc203d41e14951872e00ec8c58951010645dc0d783c2a31719ec17483c303160a025b1c99f133a0e5c041917716c602d41404d798e0a1bec3ad86f30c6638341b687551bf2057c0ad83311af20c4c60c83c3072e0ba45b14b7b87322dea8c4c3f91425461e3d088c70f8134062cc8d00a30b28fc51e8082a307278c4f09176a3031f7c3ca517da2fa1e5a8bfc86122fb22dc42342eb85d6020a3f0c8b70fc129b65358a6d010545ee0b08082a2f30b841e0517785de0bb4041437f847a0e5c1bf517585b245ce35f82bca2e344b48245159a2b2161433f84dd09b609248b7c245005945b61838305220d446e3ab86c5223545ae3ab87330d821dea8b4c3a110d5452e8a5877a90af22fc42b516781ee020a40fc829103d4596404889191562242870c3a121c1235e46b88170eda1b9c1bd5163a1022322711c3f91c4545864668878a2bf05dc89d515d82ee41da874c5f321d1456e39086af0ed5456633a87070b091e461fc86188adb1e442b6515781d20322886c4250105410e3ad9041071e410c1828307221945563e987cb918a1f2a8a9c7d90f331e6403150418eb619f41288253208145463eb8811916e20428a7c6850da1205643a8814a29b188c323514b8e020e228a4c6a90ed5451e35f86e09137226c33051458d7a1de28a1c7350ef144263ad870b060a0c1c8848586a2831d6c2c581770b06160433e870b07211e263c488caa27f127c368513d8d2243d289dc75b049a0e9c1c65139849a19fa89bc79121e615b289ac75b049a0eb436283890e021e02898c6a1226144ce123913181720a02879d0f310d1440e46c88688adb15b42b58657220541e63ad817b088241e43ad825302f60e3a897c6b50ee121f635e877e90d71c943b7479191ae236c3c88789119221ac897478d8f1a21f2897c56d225b19443ae512b821a04da894c6a90e4a1daa893c69320a144967da83411e41448e1a782c3077115763b1876a8ab3156403f855c8a5b1a4488f45278a5a1bfc29351218d6e1c941d2876ca23f1d743c5911d8e421abc3b6461d8be618723b3c6910ecd1d8e3c58762a2370eb43bd51198bf617fc10748958f22225433048978cc20a6444b88cd0fe5445e33088c911b2225288ac22b209521c63c68870a2271a44888c5a50eba23243c8886911ae41b2887c8cd10d544362209108a217027c0bc9109887e00b2883c43d087200b2263c4c710d5441687788dca2071b943b551018bfa17fc01650ff8e46169c3b5483b915620ea87ec6cd21f7232c46688a4a1f3411445150f78d4242da87ac8d721e71e44464875c90331aa43b647f98bf21a7c85b478ba1ae235a14dc5f3103220743c4878b0fe6223444d829b0c3a123c330478f8f1e1fe2878c7f521df22fc44750ed84820a62875c6730cde0e22826d04d0cc143a61fc861c90b322444558858a1cf1dcc86ad0d505314396330886f1156226a871c0b90505438617c837aa1bf194c32f86d10516125286ec24121b70be41c148358ad2115443488d91069436643490d791b223223fbc8ab0fed43563fb88ab11bd434e0828122a1a3013c10686c321411e6645087988c430f2420142a7809e1884153820e866f00f411281c303e10cb619686f9066d433e027822705460832866c8c70fa9432e26a8580821703640cf41098216042438650c980b6015c04480a4a18f0bfc1c450c588361312861c7010e161492288c5090a221c32860c1150af6137a85fc03b02b2020a858c623083e42c285ec1c303dd42e602890b8a1770e5c82c4f61a16e19fc3ac817c9ebf3d7c207840d1ec13d7e7b484131ebd42e61e78400a16f1d6c123867ea163013c85840018012000411081d4a16b090c35090b3887619fa851d0a305991fee46387faa16308440158404a15f106c26450ad80a2107c04150ab87623d1a854c5fb0eae1ccc38650a782fe0cd2852c3b3076e3eea851c7fb0fbf231c3ef509d809e4272850c225009e070c108509f8546426a84ec211002a020a84dc04f044e084a417c8c5105d42663ab872d2125425e2598082a12b1e444648764a1271b141d5877aa1230dac1b68082a11f10a4041508da1161d944648791102e22b41bd865d0ddd422e32786530dde0dec844c8b1117e206a843c0770ab5421626785330a05420e26a87590b0e10fc201508191b2205a83fc2f90e4a0e0c832876ca0fb41a42e344c78f12236a260c4c100f6131a83dc49d085e115283cc70b0b0d40fe81f8586a0ef1d6c123838ca0bb17c4347905ca0eb0bfc19a50738a66171a838c7c3116e1eba837c75908761612836c6b508661dac3728568a0d70d941985069a08a21da833c1ab03ca020a830c69307321d7a82cd0610f22232482c88190f12236c3b8864d0ebd419646d9063919a2062830c81711ae0df4373876ea0bf0bdc1bd505d83a6181a82dc49d0b8d41661bf86530ebd415e3ad8388a0ab21a443587910f12232446d90538eba19343b550518d6e08ec3b6904f8cc2236c826c8cd112d0e0617c8380a0970c14108504989a215a2823c3c908321c3c1f6504591b2235a821c5850e160e3a820c585207f136c26e802c8c87166c21783f90925190632080810c85) (ReplayFast.packedGroup 6 0x44028d8c4c30b56110a8d7c19b032a024405d51ad8d5e186a8d5c0eb234946a612180eb01e20aec850827ea34f0f3c20151a5813603228b0c04b009e0aea86bc3870cfd412e34781d304d13afe02885269cf710bc24e84949aff3a8c1478fa09abb091c0c082809a871d3c3a68162922b136448a49fd883a108c1ea49318aaa357248ac5530a550e267608e7b09163afa14dc06b003a07c2032c5b100e600f4032803b053618b41c489151a9e24c248ac03b007a353c4fe8633122a1a4c2f888f503a635fa4fec29b1ae223b21c4c2e10d7e09341d382b920960e2214dc03b007a353c14d49a1926a24bc1cf893692a717cc35987292359205e4a98935125e24dc2f986b30e52080412089fc853716c486b863312620a6c8ca881712c226744c489a90d16090446b48178b620a6c8ca90d7126218cc4d08693102e25ec4f08a6b0476235e1d188d6902f16c486b89310536268447885b1232a350c40b88fc9a8700f40e98f8e934300e401e89a1235d232e8b088ca9343465486b91a52356205e1d189288537435c4988633073a205c3168d4312c226744c489a10d16090417c837b04021ca4359829b131d350e86b8931102e18b41ce8633234e1a4c6a1897b13c2297c11d905f04021ca4359829b1421350e86b8931102e469c17a839d1a8646a44b44d43a1ae24c440b91a7002a1a4c0328073041a0e746a18df320bd350e0e9862d007a350c4f251af9bbe24ba8d6c2010c3546ae01c803d1bbe24da498c039007a377c4cf8989073224da40bd0d71262205c4c248d78d6e235a40bc693073a18cc4d689c312ca417c2f881d3102e23644408604a35308f48d1d1a306f524c601c803d234e377c49851a7873a469686b8039007a377c319892f126e253c82f91a38d1637ca8cfc6f70a1a1d5286bd0d7233d46868788298a33f00f401c919911f2467c476839911e9467e319891500e60054032803d00724664106862d11da23d40e9803d11e224641008f7ca33b1a2c3af519985d2091c13f51958e5a19ea7c2c72d22353bde7c28ef706823df23f8c8ab0fe146067c68edb062a3f3a8bec4332091435e01d803d0e2241d284ac3f91f51417e120905ea1130b0c14c4e3b83a63e3246bc75f21ae235a421c8ab108538c62d1876a9c4b00ec01c80130022066c0c9857702f937ce84a88169be3142c386430986121c326f2c241073e0dea6efc2e90509371601d803d1a9d36ee01d803d20e935c601c803d05b2090c13f4d4f86ca0cb26a1c2011f0127f630d8b7b06f5254633986e0903b1fdc40e488fa1121bba443cd4f00c521a60318d4f015919ee35e877a8cf321a446c88770b8d19be44788bf108116c62d88039007a25443ab867b0cde1b7c13f88870cf22572443c68b0eb219e449d9111128519e601c803d0cf11c1645588868cf337ac6e282611a9919be2d88039007e18b44a886790cde1b8423f82e905c21d643ab875b0e0a280c4fe89d1127227c44b58721072e13441d1908d05f226ba382c68b007600e401e803f0be21c1437983df0c06350c6b88dbb110a22fc467876504ca0c5c19a89309ba31f640d34dcb8d5e18623cbc8b70f2e018a3edc84b0342209c3ed44af895e36368be80629b07018c8c081d49aff18144b3c75f0ff7221445f88ce8df7054c04145b192a21fec4b3866f0dc218f43ac87570df61bcc177917721221d542a985570b6135f642e87bf918a1efa6aec5570105273e448886e92cf1a2c025805112ce1d4c4e78d7d1ab922be46688af0ddd35f67188e250916358a6aec703009a014437d852b140e38ec27d8e24939f01346c74967809a1d643ab89671b1e273c1a08df8939f013c6eb4967937626cc88889ce8ff718f43fd896692e30e541cb893292cf1bec37989670eaa1b7c4b890909833068451acc190f8525c671d8deb0e061bec33d866f009a012c02780511b1e358c6eb82bb1c4a14ac14784fb12e11ede46387b68ff712fc25d8a348f431e843fd82d29ab30e545bc4d5396d20e545bf4d4f96c61e52674c7d7035128d63ac8a3492cf1d644b384bf097628d62c88e4292cf1d4c36f863f0cf619bc67485570bae15348ca90ad009a012c02782bb1aa6259c6bf8d8d1a9e360c147849112dd259e02589671ab228d46ae49679aa6013c337867b00960aec6be8a351be6259c6f24a3589fe28d26bec04f0cde19ec02582bb1bbe259c6f84a358eb21d5c5038a350b4a288a6a9c04f009601346a98d7d1b96374427f8491140d33a6674866f009619ec02782bb009a37e46f58d8f1ac6375c4b3c341051e259a722c0fb025133a63ac87570106154c2d8c5b11c8a1d5c8cc8595a33a16542cb859919d146768ce8cf70b4234328cec5a30b4a33928ccc7590eae466468e919b99d6169c67f51998eb21d5c6718cf19a0a166c6784ce38b3a167c671519782aa04c2866d0cd0f4146562ab9193897e020a8c8c8dd100f22fc403518f8b22066a458c8bf11621bba430c8b710c146363e987ab918a1eaa6bcc1a110c2306645b87d696f7224440e48598e4e140c42c8618908b21145b1c8c70f41278e0af80f30105267e1cb839512612546319863d0c7e25444f1875b1c1a0bbc4cf49e392a235e433d866f0eb61b84706899f01e20a041b289e316f630624f1c39516c5267e1b2899f212227841ca899c933f278c1ca899ea317)) (q (ReplayFast.packedGroup 6 0x84a93cc6f10df243ac3bd52778d8a0934463527585fe0cc2939c151026149c61d58780a4df1edc3c9526d83d649ae34f8612a4d31a741f65267a3b643644d052658876491a931c17724bd49861239056a4bf10ec2c68584a4bb0bfc386430d90a221d445884eb061a1d0292dc719248549663c4875ca4af1a2c3ae525581320332929c247218d49460ef827ca49f134492151cf8876473a926c3cd07d1492e39986c10ef149261d391fea48f1a8405c8480a48747bc82a856911b6490a922c87910ee1e248229052a487195c3b5524187be1a3426784e910a61c14301523f8a621cf291ec1c703d948ee0bb9042a47321544695237879210028e9d1db093a474c469437d8ebe458c1be523590b61bba8fdc4d30a6e47ea919c6c10e661894115864aa4631a2c888522f831203e2916c1310a5548ae1d5916aa4533dc47b5848b1d25489e115820ca44b234c3ae522389ce3ba2910c1b30bd9487e3c8873d109222e290ec8750e79486e7ba8f6b09f63bd290cc1b30bdd485e45788daa42b0d3c197521390e21bba8fdc3df23f5484604b80c6a41f1e2445d520d8a52482e086920982a604c2903c2370c894816123838ea40708dc3245201857a0afc1258210a093134c29b90490a07140c42b886ca3ff093482b51fd812e0332168c79510020b4286fc68d21bd47ee8d689a0a3f3236c88789a0a3ef3c3427d9016a3eb43643b251f38d261d928f8c58f0bdd47be887878922e1438e398807d0aa6438c3aa51ed812e455a8f5c097019147a636291e78e5a1de28f2c2df05b6020a8f1c6c5228547861d591df8d8a1dfa8eec8551111476e348875ca3b31cd48494643893a190a879c69121e647428ebc0eb0195125621984952091475629e85c6a3a71e342e351d189a610c42b451cf8b1215fa24ac86f108612528e6c22d03e9472e11a8644a38310cc2b451bf85ce0b9404151ad89d246a6428886ca33f00a40985199821a04c28acc53d0e790b4e3ca880105a5452e293852509b204c288ac5a909aa15fa871c70f0c89437e1ef8602a1bb14e439e50c1846a1922420c84110ae140a855c0e90195420e11d889aa0ff0f24202506da09a223281fc5370e7926862189048902f268440b4e4580924702434c03110d1377e3ac91589b971ae486f4915809646fa46cc2d7235121662f98858919b1d6481f47918e4e1e42463c757229523160289082917f169483648bd874241fa321c6b10c8522de2f991ac825f04bc48a48b58dfe467a459c0451c8922b62f98dca91571a6c6ef48a98d364662450c04f2229227e35090e2913b0e7c86e488b8a124302441c3b32155180e2f88602823b00cc08e46198be618620ebc03503ad076601a81d883ab00d40ea43e1806e0f82054c031015102ae01880aa814b00c405240a78062029a056c031015904ae022812a82530114094412d808a04b2093c045024d030602180c0818b010c06240c38086030a102c0470409080e023820283b700d40ed4207808e081a1fdc04907f51fbe46687ee906f233441b484f919a213a43fc8cd11051f7646c87dc90932364445400f9142003a415c8a110551fae45087ea8fc722843f147a591421e923ffc8a10ffd1ec645087b0906322844244829914220c23c2c8b70f091fa645b87e88f8722dc3e147b9916e1ee2405c8291015216e43f885a90ab21fc42a483d90fe20f244dc8ab1135221645588a890eb22fc45e4803917e200a428c8bf10a120b645f8884904f209c4164867904e219a425c827109520ce4138832900321d440047ed90ea1fb23f2c8750fc9208646388208f9b231c3e64783918a1e0a3f3c8c50fcd1bbe45a86ee913322cc37747dd915a1bba330c89f0cc11e7644e86608f37226433041c18fba0702031c79d00c51e563cd80628f271e5403147878f26018a007c787001d1e163c2800ea3930f7c346845701460a0c8e3c1cf0c0d4716353861b8be6186a302c5f10c09181e2f88606a34f01448d351a5809646924fec5fd13f9465e0269196a32b1d5c8ca467b8eae19ea8abc04b22ad44ce3509132a2eb090c8ba487d8eae21f28a2c7572289450e3ab9142854f089c15350d1844a4342869c03b21a518860288620a257013489550ff8d6a43fa865c7592195431e3ad90c6a17b089485e50b1845642c2849c75721250836027820c841f013c1074211809e084210ac04f04291016028840488130144204440380a2100a200c0510801101e02884068efb1d5c3be477b8eae1dea3bfc7570efd1de63ab87788f031d5c3c04213809e084a0f7c03d03dd160e3ac85828b031d642c043918eb60e422c3c7590b0d15fe3ac857e8b0b1d642c241cd8bfe07321eac5fd07a9033602580cc8c4b17ec3124133809a04ca09bc04d026d04d602681348197012c06540c78096031a064c04b019102ee01c80ba824700ec0914131809a04c20f6c03d03d907d601e81f483e300f40f841f3807a07ca1f5c03f07d50fa601f83e887df00fc1f743ed807e0fb21f8c03f07e10e2e3ad838a871b1d6c1c6438f8eb60e3a309c5f90c2546ae02591aa853700f414d4d718d3635c288cc04f2231411e01f9046a387098c12f8e5e8f071e0c00751c1881e12ba8dfc0c7013246f604d867ea37714e478d51b98cee094c128870d236f135c26c802ca36b3d6c80085c5200546ce33b86750142) (q (ReplayFast.packedGroup 6 0x12420f8ea69ac7011c74b80491d4e358c6b0940f0a3a148c386937f03965044108807d026150460248ea7008e188c74b41a7834e1f543db811c99d32044674540f808e3a5c02490b11d4d08a61148210a1a7053c869540d838607b2a05c30504a2415aa04d2270c49501e1188612a80b12a42518bd0a8071a741f28612a8031a84141529182f64a429ffc72d27b54ff607a80f7077d4fee07780f708fd4fe60bb858d208541a629e871920d217229fbc0e724214fd636e86d70cfd4fce54f859f154944263859108a7e319f41288253119915c62698570a7df0ea443e53ed8bda06d40db93eb8c7a18fc04153e987be4eca921c4d10b4a490a9f3c7250ed94e3e9c788b8a7cb10ec2bf53e3804e07c290ac68b24294a8695091d08f2317cc3c853e182a204ca2b9c70b0ae615ec8208390a7bf43642b753dd8eba43648e053db87521dea33cc67923814f663ae920f0e794896438868524494f5e2d78780a43f1aac2f9921ea7ab054c09a53d3909223229e8c8d1279f221436553cd87524ae2884c58708824422718c7231c614f2e3cb8ce8a7931a7c1405223885e124a810d021244640ea9e3c5a921954f162d491cea7874e6c39e53c18606042419a53bf8eda19641bd53bd900621d4458831b09c61d029ddc6bd22854ee644d8898a76f49341f483c90a494ed6382886ea767180c228883d907a22229d8c5ab0ef14ebe11881f4a75b10941f853ab85ea1f729d4c84309254e9e43d85c690b30fe442c53a5847a0dea9d1c2c30d994e860e1820ca73f08c4322521591be237438288750c0a1cfc0e79214a7234e4446f539d83d61a7c13e487f90fe229298cd31911b94e6e43f88baa73341143b653978606047c1985395824246fa9c9c2850502077c124802ca7232214366538fa08a1daa9c6c3950ebd41a6834876aa38f0f5c8e352c389aa497a449c75b2585202e4a982011126202c1a6538b8c7e01940415389821e04449c3c74d0e8e1c329c2c0d3033d4e0e18a81d4a70304cc9bfc111021e1c323d9c8330f654df6125820b0d860ae299bc155266d4ac6331867108fd121632292b10c9511f6242866908f94dee23c84650cfd1f6e07087db09594de61828251071d4dde08e835b102a1ef29bac7bf024d4dce335867d09014dc60ae80e722191b4e36c86d30cfd4dbe1928122a6db1a5c323536b8bba1b829b4c7130c2520063608780859f1e5440082ce904f171481d47a9904e1ea29b3c0f709954d9623784caa6c7049c9b0c00d04054d7e1898ab4a6bb1634932535b883e101a9acc6630ce212025cbc53d0a662e5a964c6a125914d5e0af8560a6ab020403c84c8a6a71d4c32450fd8d0a43f29a8cfcb0b863f0a9a7c6690cfa09f29a6c36107714d2e22f84710cfd4d260a380fb09f604aa9a3c46709854d161f883e90ab6157c00f863b12614d0e4488898a63f039498f53418c220fb299fc1130e194cf60e381f0a67717742ad47a780be017403081d50fca1ef43d39339823a001c05253378a2e04ca99ac7e50f4d4cce00380a6a65f021c99747ad96c61eb297ac11d25ea04a2998c7350ef5031604380c4a65f030c99787ac8f9f040c0b681290f861f3a997cb63014d4cb63e5879ea657023c07280c8a6531b8c37593278eda41941bd5325845a07c287ed0fd0eb94c8e09e930902061ebc3e18128a21b00fc88644af882e171407084aea64318441f8531f811e02ea98ec58f248d4c6e26a8528a63321d439f53178b46496a98ac4df0e194c4e326876c911f223c82f53118fba22e2987c2f921194c363fd8602a617040c0934f4581aa034c7a253098116030a744c0e101ae3a22983d20f0ec122b6390911d220a22b2982c58f08f541fe20c907ea60706ec0ea530184ea07ba688c3ed08f534066888d011a0d4bfe01f803908fd4bf639292c0a5f7054409a52f981ce032a97bc11d25eb1edc3e052f390060c6a978c2f5252d4bbe1d492ed87160e3438086730ef54bae3468606a5d31e943dd52e78862115a972c7190edd49de1d69276a5c7043409952e18dca195c2b452df8ee219343ae52dd8e324b02873c6b721cd4b6e215864aa5b3074c30252d785ea22c296ac4d124b54b4e1ca905ea5a31adc3b852cf8e3622c2966c24305014b2e12182bca593090c33f52c781b202b25c4c69117112e963458693174915ae268856a8c0f0f7c30352c583d60cd2961c2ff2372431a24bc4330d72125a3fec7fd10220d7a960c75d0f161dba95fd1b9071d44968928feaa54f153495350eb8efa1dfc38090eaa57b1cdc38652bb8cb615a295cc72d0ef94ade047802ca4e31b1493852b58d261d72959c3a920aa1dfa958c72f0c494abe397929ea55b0e9c94752ab874e4aa616a83bea54f1cc494f52a58e5a4a7a282c5370a094a8e29b84e8a5431a448fa529f8e220d943aa50558ce6431a689c7290e56344a2b6d0550ad94a760a7813097131a4c5c4529ba20a254a8b2c7290402254c8b2834aa5331c9492752978be61ca445852958eb61cc4388836505fe46e41988187071d4a4e17f838aa1071ae4841529184a60e32947c24d218d4a3643a8740a51702e4350824305aa0a02944c64f0eb94a1e41187b902394a163ee88c8a2a7454c0cf5283810201f42b1528184023e8265cc433086232e2835c71120d549fe33e8280a4fb055409a527b8452) (ReplayFast.packedGroup 6 0x4dc611b9370a70708849c15353846e4d4aaa9c71b0e7d07062fb81c0aaa3108c2af553b82aa54eaa94c2312a5102ce21e80b29c8b08bc7225497829e525aa43c5d7290d52f611b94bca90b1094a4246238456188aa0ac5e328294c0e10c9302aa9f1a0c3014d6b8cca35aa9b7c15926dd1e463588790aa9b043c8cb40c581a20312980c22d26013d1606b8f449d13038c7444b898d0a2e225d2c685174922de39088b6825f1cc409748b3827622ca445c3cd11154e8611293a08c1b010c30654138832504aa11c423284520063998800a4db1c4c93645b18cce16c2868c1c321a1188620c8620a17b00f485e554b847a0e841bd55498e665022a89d0f527cd4b261819512a2db441c8b6816f071d45be964846304fd377e05c85f90876377c241867f02e205d41f2916ea59b0b649665547903e23543b054038e5a4512124c71303d6227ca018249048a00b4181811f0669551612395438752231a993c64d0ca64c9aaa0c42b0ac545ee119917aaa7f08b40f6553d88521b7c11a864aaa7714640995539915e20141a54787882e038c3c35537884e157aa9ac41b080d54ce8bb8648aa6301140a0879683af06ec0eb552f8db609dc17847a980c2016c05687a907c10ace12782b3237954b607591eaaa5715342935321884a4c82a94c61103e1549e0a68796aa4b03a49085523a19a042aa90c01f07d9547e331867304f9547601f80f108d6020c00f83ea8fff1ffc3ec551b82be03d488655198e6214baa6ec0f129b9514e11a9452813f027c04e867eaa2f03dc11a86df05e1545607a84caaa270c04016551181e2066aa87c02b03dd543634c867e919b2334a85c17900595426348843108a1462e0a8918aaa0f1cd433d525d8eb64972a82d205216e540e0b9816f22015406a3a94ff81d22452a7ec42f08a153ee37b86ff0ea922d62938731116a1492a7cc5fd0bf61c1c37e852529ef106c20154f596422c4c2d08b2ca9e71d5c36287790dfa19faa78c22f04f50afe3d587bf0186001c09342b7857e19cc15b54ef8d8a1b045f154ed8be61a9c44a54eb961216b458254e98b06161426a85b8a9cf0bfc83554e5a4d21202a71c0e723d55386a2f92e30b09537e26a85af0afd45ce1709172a43f1c9c29b921e816702cc12480a0a9bb11ac05d533f822a4cfaa6dc08701a2029aa6cc3c7294d535e01b84130f314c8e04580d3027a4c8c3e7859729495356a1980a6a9a71074041547f811651faa68c74b0ea20422a60c0292981533e07580c8a99b0224a5554cb8f46029ca64c44507d11b66214869f0db2192aa63c7bd102a0d7aa62c5df2987057c2b14285885651e213dc27b0cd60a12a60c517080151e60af9478a97f009c10654bd82c21d4c1b746238c460842a5dc42507d952e60b08753296f10ac2af54b5883e10029bad375033d526ea4d811ca967039c06454b1879210641f454af88d6130aa56c4230ab552ae06e844d014d52a604480a6a94f103c1fd54a5827a306409454a3902a1f1aa50c48d265d527e04380d1018552760cf915106b9526e3db87d5033d526620e8400a92f04140995495846242b2838d0712611524e496892901055246009801b0105523e008801901050c9e193831f0e1950562139414a91b0f2c1f5548b915e223430e4e45863e07c2190c12306420ca43864095844200d40a480e11c89024e04980950cfd5226289947aa90f109c0aa85130ab5521630883eaa90712340615341884a4d02a06c225281952063eb819ea8ff122c061547d80f2020405d802507d151ee0aa92e2a8f300e40768082a8ef0f341f7547585420ab433f547389f604a299ac0f108be025405d40ab81564cd4981547181fa0c5408e546f82aa144c099546d808e51ae3ca9469902a0d6aa33c07d01020fb40148122a8cb00ac01383ed00fe048aa31c02b03e1518609e81031832049aa2fc51b022204caa2ec10d232d421e03d9086a8b708640dd81d8a8b3037c9e554578992130ca2ac699090548de20c9236a8a703dc84754518046031aa27c42108ce0fa26dac08b018135ae33b944e8cf3134433c4d679ace36d46f683171ad5513e141943d050151366b281471b49512e22680dd0159512618981450239511e09d80fb024d511618b93029ae7052c0a18d729c6b039471a5443807a00e4141544181b250fe04480a4a87b17e42ff93249acf50f46b683111acd50f618983151b6d360e0dd8d829a8b03640708d44a6731e5c3c987a30f6e4ce2a1dc325286138d604780c69b5738d46d28dab0b7e368a71ace351c4e17047154e358b8a170c71a543982c210742b154378f8a04a2a1ac0d901120294a19d0cd03414dd69ba87d2a86317e42ff919aa85f04f4094542d81be0b4aa15c6fd0e0e17ec2fe84030a5550a66d48e290b8a38caa13c65f0add50962fc85ff046207c271cce1909ce38e2a11c5f90bfa0fb2a10ce391c5e17146d7541f84220ae29b2c0f126c9507607884c2a8371f9c3c354198b4e2c228cdc22f03e1387e3b485952335362e70f8e3509f6362aa0bc5f90bf601fc03e8644a82310a436f940f81ee13228a6c17502e200b26b1c6a90e321db2306c0451d06358c0248ea728224534752860d282545368a68e7d00923a9ca07851709ce3ab2a0ac0f509854536a0880491d4e358c0238e9721a61c44389822b2299504e1e483eca823)))) (q (q (ReplayFast.packedGroup 6 0x551c82f5675966e2c8c2d28b08a2731afc89c5671994a32c4b3885a5193159ce8018ff709ce3b6ab38cca525aa32c2054c08701a202a2ab3c6bf2acd59be2118562acdb1bdc297566b8a52149c26b8402acd3296c51c8a0d2ccf1c649215665813e05f2b31c7570d8a44e2b30c1772525597e39a85af0ef959762c9924aacb74ef446756598a6e2e4ab2bc5af2285515e1248d16a5ff01d401f803900de515c97f565585b2090c898550585fe091ca82889f03be45b2b29c42107e15946051827aac9f1d7492b964d8d22333a896c4d1221e1e24896856eac0f03ec09d9606868b0d14458564b87fe50228ffd5d309050eb61d691fea7571c7c9d553118e3a4776988903e909f1a0c4278745069e0cbc8ee8330909f230445d8705109e181427581cf02320cd2b24c42307e1591e2c98800ac8b00fc01e8612a3bb04640e784eb23ba1812ad2d5a52b9d590e2cb917cac8309ec0c8832cabc7137492f4f59899e578a7aace571eb211347aa563f8b1258f621d8480ac770564091426d84da234298ec43b263958e62f986b10866226a967c5f3259d57ae0f593692bd64b12b1bc6210c4e504aae6c4812b9a120ab18d0812c61587617c961cac6b1cc438882ff237258a2b19c4cf2bcd58c632e86eb06f55876267961c8c0f073c303562f8a9a1cc498d562d8b4245f2b15c70f2b2958a617f838eac4f0594aeb5625828a13aab11c42f113558863f48204ac3f1ae444d4379a2061a14aeb843306f253b2808c49f20215876395908cac371cf4270954e8fd7013c02886248407080c3f587c4ac331a9c366530f8e3e4c3ab0bd613119e1d82aebc4d12bad584e38f9612ac2b10c422a561385ea4ef2422c845095958460e1820eac1f1a9c38d861aac1b162c0bb93c6ac17162c0bb8476ac1346340d054d581120364a6a5607a5ee049ab02c0fd0239069e07e8143034d580e019803709d9580635586ccabcf17ccaf34309805200ac18455ff8146064aafec70521bd57ee220843f259200b40ef832eabf323044488790823f047c196483d907a4b9aafbc4e910aa1bbaafac4430cfd57ce2f986b1113557c626a870cabdf00ac1f29594a547133c95155ed87be553aaf5c3d7023213b281fc71d207d57a603f807d0c9509b63f8826c90ff1aac34183df093e553c43f86caabcf1c9c45855e5853243c6878861aabb749b4aed8249048a52c4a0455d58b1e02e4aec95d4abc714dc27555e18472226aaefc1070245577621183e8abb70924ad655d9835a0484adb55d7886615baaeac6a10ce64d64a00944303ca425aae9c6690cfa0a0a8b7c2432b5a1a8412185f924da07ac8b755ad8bf21a7c93695ad2b955666acc817caba300f401c827aab9f57249b445058e3a1412ad4d2c92b51573625983ecab9749b4ae4c42507d1571e014817cab8b4cfc0be52c58e264b12859c69921654b5e38f92d6ab87138c3ee4457885e115aae0c0ef017556fe0c28282ab7b1a5444d55bb830a0c9413d43cb8796110aadcc1e5065956de2c780b9033544fe355913eab6b09341c655b3a7e244241c744778b02160c385867d071d118e23184770cfd54e62f98729040254e2ad8c4d1086215baad7c6832a9e21fc366434989a217c41ef8348ab5b0f2c33f4fa38cc619c423d4f0f87960fba1a4c4311e1e3e8c2b78349068a484aad5c42307d956a60f1832eab4f066c07791aeab4b078c01655a387960fa27f1c71d0a6e1d027f0c15b02450ffe02883ff0059212642488a29faf47ac15b4fd382aa04ca780cfe31e0213fc7eb4ed59fc23b542738fd2ab4313442b7559fa962107ca0343d387a6137aacec2b922ae0b02861d0c3232e14baa03d4070c91566e2129594ab33009426f559789a222ba42dd3f122120e42283c72b0be60fe4a4586ef068e216c28355958c26501c0f6559385d2202634d86e08fef0d2c14c87f7101155767c782651cd549461229250a7234e44aae956eab231b0c9d182b8ab1f47f40668099071d56369ea8135029e0cc28f1c5ad23c5562e16c869b04fa56260e79584ab0f19643b655858d161812ac1c58b2b0355fc8a685810b061374220802caaff136c21f857eaafb10ec05c86a1090555ee01583d12a9155e617f9204a38f12dc05c937308fa471c44f50978972425aabbc43f08824534016811f032955ceab9870b0afd55d6196934f04f606142c255738b0615fc37b84db065e077c8a655718d36091c13e556fa632358a8d0d1a112a555b69bc920503dd55ae11b864aa7231aa434193911ac555a6396877aaacf090c34d867eaacb162c91d53c589aa4f12992c6a128024c9414055638b261de2ab0c68f2ab64e6c96c47638ec61db28c9c4bd2325557e9c6916325a54e9617b839327495576161834f0775556e1a9871f0e7d54ce11a9532a91717cca45538b8c7a4e2a9a2c42326894afe3ad92beaa271a14a8940ab843202aa190c15906414dde0a29376895f052c25750498e3a41228dcc75b237120d62188834a9430364a50532382064c8aa52c1032949556638c855caaaf04f40d0538582924e12405c72910154ca632a9328a1c701fc871554b85f2552aaa4c6c12a914f9e35493e6aa5f08d4a97551d884254728c5c04d231553c611994f0a8e30514a38547f81ae51faa41c0d7290551ce0a09472a88b0864a225555827a50d2997c0d1265d) (ReplayFast.packedGroup 6 0xc9c4554a258dda326439d965f0ab245ac80b954f144a14dc35e8b9305d2564cb4e83bb1f76475c5f6927b1afd326639d965f19312e365d18cab23b62324822876d0d6a2e32655c4d50eb22e8c5c28b8d24be42cc35a8165047222f24a6c6bf2ace090c9a790a1057114b65d18b9f0a5a1d645d1894d12962e7c5c286af223a497c46d816502ea05c483188bd113a440411c8b530d7e42ca512c7592a9e2a2c67588010d821ccc2d787eb195616342608b330d0a1d7446888cf0e0a2214b5a8a25198233947f695ed227e0e5468382c3185e45bcaed4cab8e7620042d78559202a32ac29b84c11a1633048088ce499d7553c545871f1a5233ac696858d1c1e334468491db099e4a12707ce0f0d0a1a9c3ae931121fa23444678cc105861c1444888752bda254caad96e517da30bc70ac2432739383e6698d0b1bf7476c26795e7119d34b639d85591fe240541ca85371a16342461786850d4e1d7487e88d105861904448939d12a6090c5f64d2989aa4f5c2d796db0ce21a94b59858699571ccc36087eb0eb210ec350957d24ca4bfc6ef96b694ab1c6452a911f181e0e5499346ed8dda0bcc37382f905ee303c655965f190e3fcc1cb8b6f1a52320c9c88d6318fe237434f88512bd534a617c8ff306ee3cbc1cb8b6f2da6060c80c4cab85f2329639d8c998ab25b146364a55a23e29543488c5694ab27044df911d11be236c38287892d5e2dbc05c82491156562463f46efa8ae59c438f86ef194a134452a8cb11c2a5bca52ac4d10e3e45ac65592cf10da2954a838ca12c5a3262675c73b0ab217cc70785371a111bbe70a96710e3e515caa786ef19d6134484696f3072a296c6218dfb174533ae37796711a3a34b468c8a4f8d52544a377d4572a9e3854b38871f19d6134437788b110e2233c8b8859310fa293c6944cebace228ec51c8b9919d61a6c17496d30d7a0eec3709685835606bc847c237211d59c6a2b8c4d18ea13444e089bf1c2a4064aa7859116de3fcc1ca8c0f049231fc92b88cf11624b3c38c8c8122d6321aa2bd6ff28ae313437390191fe60ddc797912d030622ec1de9647869e1cfaa13d4270705515e65282f918e94e368b496e911ba19544584dfbade622c452e88cf24ae476c695824919a934b6696871f194a3474aa78b99271a30d41a98395265237ecb09538d8d360ba49c6875d11a22324382883b208a1db432b86b717e24a2c1218cc7273a472468b538d947228ec348868b28ae331a696c2f92ce134a6268908d072a3104342875d119e232496791032df630fa52ac4d1195a1a143ae88cf119222c496791030cb632acb238568949f1344aa78a550d0a1d7446788c911624b3c88185f11c265bec2c88d27173e293c528824894ab13445d08a53119e232496791032df634b2529ca5314aa495c8ed8d290492334a675d6ff0e3e329468c868519d630d41a98395271a37ecb424cebaa9e2e6468c8685147228ec3ae88d1119e1c1443a9701116233acb0d8d170492331c2c884c120215c0670997010b21553e11e83972d5e458c1bd53c3a786553ab80ca39147617c46fd8d17072e09245cc56ff85f22b9ab7ecc870e32490c63156fb89a220042c991c1161156f621795bcadf341941c156f78456084ab7ac2012c1d5bce45788b111b6233c989433990ea58cc19c8fe2ade34184b77d3ab11915bb638c9148add71bbc298885509d538c63548e30add31dacb3dc8dd2cf6236a988c4cf26215b9e2fd8640a28f0b848a346078d1a181ab72d03f1a0d5b8e458886d0ad146a627591a90ad15b862f8871911be237438288752dbf586c45855af87be0b14ad756dda1022202b6dd3d70ce2537ab6cc6b9085e22521bfc39706fe47cab6bc86f2c3f10ccb0f56d58b661df2b69c2e9077d5b4617082b6ad9f28d409656cd8982127c80956cb8ce60a029f2c58d27c95b26b1988dca6274c4c3ae56c7861a233ab62c537202d0d662a183590e8111060ba84410b0d5b0e34d8280ad830b54140932b25955a76174869b22ea090cb4e56bf8ce644c2b5ec6af0c39235e1cb823d0d26235ab5dc07b24655ae6b5a88cf0eb95ade210923724655ad643a903ead67060c59986850eba2ccc34288d1119e221443a8b312247554c89186ccad631634abe56af872e47ca82fc39520bd41261fc9048ad5b0bdc942938cad5743642b556a981fa4ddab53cfe32aa63422b52c6850eba233c43a955316615a8e0ca819b012205f2acdd59b0c915a8611382f0974b2e943ae569fa2fa2c22884c99b1846310c884958b8d225a4290fc177240932de6608cd3196e487c6684ccf8486562a427ccc1199e334c29b884ead3b4cac140569ba9be19c4b2b56998ce25a3ab4bc5af27755a5639a870c86ff458c1bf5693807e00ec76a55a5ac8a5692b48c59325815a3e26a85af0b0d5a3633e8584a01f00f401d83349fdf1cec2ac8b93171a2e8429b849f201d3fb639d85591fde3fb429b8d0b093e33929ebc73527ad5a2e41690dead131c043c0568791a6476ab42d613119d5a0e39b92bead0317cc3598201112d578641d87050be21a34af091c8acff3b9c81c84e7203d59f62d2917cacf722c488792baacf3168c92756778d6e1db2a0cd419162d4efe35b9676a7334e6446450b58eb21afc85a44c7898e4702994c81b11ba4efa32ec65d265159de35a8be0a0bf)) (q (ReplayFast.packedGroup 6 0xd141bc940b11421cec1d6913522761be438083070b2605940b98ff118472e945cfc8cf119221d4881856b16f7556c61a433986920d141bc940b114205dc89d838d071619ac33986f90e164f5c93184c116f6565491b9549196e476c19c8fef1fda0e6455e4b7b91420de40bb838b071a19cc385926327ae0d14b2788cf10ea556c611434986f222849f7950725de05dc2d9434586f24a4c0b28b7b068a0d245c4875d1192440c808434986f25984591434586920de4b30929302ca34a45bd816f218e19f433588a1255a502c38f8e1309a2345c896888d117634648958345030e591c93a434586f20bfc95688a10e3e1cec70a90a9042a2e7c95a88cf06720d1270ac4df07ca55ec23d8429280d346617f900f0e6a244c4494d1786f24ab4552484f858a141e35690fc86930de4b30929302ca34a45bd816f2816141c0c38185024204c470a837902ca34a417f92ad1a2e13448968aa5111a0d244a5884e86930de417f900f218e094c33b8673255a502c45087352c964974449821528ee0d245264d179a32345c5f84e1586f2502c0b28d290a0e0464863867d0cee19ac4509373090610841eb83ed079a497439a8e149e1708cc85f4e1598822e9491c84ec8a0f49d483a836103dd0ce6467850706722cc2709cd1920922fc25bdc3792cc222845bd93ee868b384c78583451f3d0d261a4895319a1383e80c8f1f068e3eca694c379218e19cc95688a10de21c4c33d87810b2634a470a4d178d5a2e6468b95af198d34a67078d2920931ab45cc82c521f938566948bf09c1f3464694d6ab1749349e03b82f094975914af78a4a9a170ba48994d018732418470296ee99570d8c1b09177010612ec37048a191422cda5fdc5f1250a495a4a5d1db21b256c2450ccab114215944a585911a1640624a5c8a11c1e32ac680894b06f2502c34e871f0e76412467586f90e020c1c83b838d2c8a57bc339825314973854694494b9142383c655871f06f233ac5fd90771332252cab08a4a9a031a6465585652cd22284707871f06f2502c5fd904919d61be41839077071a57bc129891300592feea0584d10aca493c2d1904905e61c041838ceb071a19cc1298bfb0be217cc680964b1a4d2feeb7988b1074a233c5fd5049871633ae0b28d2c9143383c65584d10aca1c7c1bc873b281644ec924816502e605bc37c82f30e0233ac4508ff10b2238fc458886d202356c457c4ff1a5161a74af78d292c8a1b0c70ac7eb005922861bc9249049a0b8435f82b90c4e2282675ce0f1c2a4a2c6754e15ac9e234459795fd15f1383e655837905fe0e2c0b292ad0e3e34b68968aa511b633fa0bcc30702f20e2a694c69d2c8a566caf7806b0059342e1d28aa499e7098473b4ceb965e2a2cab08abc995732ac5918379281659840bb9077071a0e2c89d866b0ce619f437c87010e16565493194b128120bcc1bc90770e3e33ac6218ba31a5e0d4c83083990be6596a675c70b0b0e164c38f8ceb19e532ae591837902ee0e2c385871f19562cda61ed2f3119d2e7e4a98b9e985f1e246724bfba4ae2fea611cc2f187a308c29b924099ff0e94b3b4cf3a77e1daa675c8dd11b621d43c4955b19cb476c6114cab82ee498c1c6913b0cfa4efc2c385930ed6329646d87892c9d32661749570990705dcb46838c99030b5470a4c7f84865b0263ac4d5257919761a983a105f21c64994865d2c2531b61d082f90afe16142c981652df21dba631d6e11ac5310626884cf19fd215e35a8b088a5b1c7c87788752c1e0cf439f4505905e529a1bcc52d15ce141442b8c4118ea31b464186850eba232488196fb19020de46314c6d98ea21f48b595070b2632046368c63086641220d2c00f034931062968ae71882215c28282f916462ccc26886850eba233c464929722065bec5984c4190ae141443e8b7baa0e16ca52ac8cf119222c488192ba90af141452a96fd18e906963ec81a3834601640d2450595a631045bd85048a0f233c43a88d111223424685960f067a5a9a282c2f90a0e2c5c2678c7f119e215c43a83391fc62cc419f88010b26141263fcb3318af1a143ae450790fa45ac2c98b31162e2c2426786b10a0d31065bd8c4118da321c1d18bc318ae232482290ff18c5315eb5791db16de4a2c62b4c418e762dec2ac82f90742343429b8e372621303eb5791db17464a2c66a4b8dad6a233a5bdd65f15a629561d08b3694a72274513cb7b12a528962d78800929b1afc15b822b24011bbe92c88ba8a5b2b9c29686ee8ddb10a4261452d944a1bb43ac873b0a5a1564652894d202e14dc6858a4f1a1925364a686bb14a60ba4b699593077657440d581af085208dc3138083149a289c2f89310929b329452982e907761cec2ac8e17202e253429b8bed24f64a046844a538e761564aa79659202d14b651286ed14aa1c7c2968b8d1fe60e546078a4f188233cc52986b52731303e6998cf720321634b668cd4971b14b4aa78ba1149e2e8a296c71f1c2e14b435d87370fd62e3417496d32b260eecae89684971b553c5c6452daa9e385c26a87590a5a0ba4b6983bb1f7625340d7927b019635fc5524a55944a1bb44df89c1190e1c64aa78b6f1fe60e546078a5519064e446b18c7f11b609243c491db18ad29565128c870dda553c5b78ff3072a303c70b84d50eb2295417496d3203232041dd818f0e6e) (q (ReplayFast.packedGroup 6 0x7960f2833907522cdc18c81e506720e9c38f839d19d613445a9834b05e648121a5c4d11a5a493c5a9856715161bac8938aa486330c64488833903ca0ea459b81e506720e9c1d4871f073a293c1bc4319867207941d383a90e3e244418c81e506720e9c1d4871f02ee0d2c1d9899908ee297452d8d2b19aa410c8ed818d11a2233c464887519a2310c1a982f50e8237d4ae18ed688ef0ce41a583b3076a079419c83a70e3e0e744bb84770d2225e24bbc97706a60bd461f447782ee5a4423b497993ee27d491d434b83ca0ce41d383a90e3e0e744cc89791a56335460091db11a2233c403834b067207941d483a719a125e60f28339074e30d40bb871f073a30fc1a78353176a0f0c67f82e911b625e43c4962919c926660f28339074e0ea44cc8cd517e3495cafe88d0933305dc38f8339073a30d46079629071e32944cc4319998e347418c8bf08697310c1a982f5069608043138d2e99a3300466a81772af258a45d182390c4e34bc2f986b32b7a33da652c353187f2ed467f88dd11b6201c3c4834b2c9e476c100862719a12ed65ea869127e64b024bbc97719fe236c3c4964f19ca4ad48ed8bed170925de0bb8bb512ee58a261ac1770e3e0ce41ce82f3243e0e3c4bcc97719fe236c3c492b523b62e124bbc97912ee2f54ac593f096f7006c5bd499993324422607c1770c021c7c19c839d181e329467f4c0f92f225dc345969127e124460f28b231222244c9fc48c78d7a303a0d2c5f50bee06946d348a185d244c43398c0e8797303c45043499be60dea0f2c8c7186a13441e58ae705f20ce40f2871f073a4c3c1ca8349187e16445998cc18d0a1d7465bc8cf188338fc4584c3f87562fec5978445017230fc16183b505ce032c59986850eba23444678a55110a22c432a8dad1abe3524a5086d0987f02e413d81eb157930d60f28b228797079419c88c715ce0e7438f83ab186a310439d85590d7a4c3c1ca8c3f0b2240e429b83ca987f0d244888913181e2af261ac6bd05f2450c2c98b2309a20d244888913154a5a7c5fd905f14aa21b45978abd23b64a5c313824919a1303e34d82e92b2610a405c84bb195622ac83383c297db07acb204b53ade6193c32a93990eb9231e0f28b370e3e2c8cb3a924e86f334cc5fe831919a507960f28339073a1cec1bc88c707562b9c17c8b5316661a146078bed185f07acae5926d084a00ac26d83c92a92480c8608c23ac8255d2607c71f173e2cba5f6caa52abe2af25cfc6850eba2fec46888cf0e0a21d4b0d4b99a3b61fecaf64b5386720eac38f839d08761634abe94df007e0f5c599868512262a9458b955f0a6e2af49e18249165d292eb5f8dde918f0de40f28339073a0ebc121928b05aa231c5258d3319aa303c46887052bda34ac9ce8c43098233dc1ca849f2001292e5998339073a293a463ccb1149e32b232ec1372256578a18cd1db0f1633fa0f2c1e506721cec1bc83190ab219741d588a10796133c29b903f1c6e22ec45c93ab185d2286174858d017244c4abe88ab10af0914a94465d86720e7432e8d0d188632c41ca961c8cbb19745734319ad2e0de4174869b03ca0ce41d7824304fa073c57382f90cba303c62188cf06a60e5440183188cbb2af4303c3950cb90de619c839d06932b9c1a48a8a83cb1c7c19c839d0e762b9c17c954f1516079457c91db119e232443a904506f240fc58b4379873a0de442b876c87972fb466091db11a21c1444890df12a6341c3138d0883cb16340f243798eb20de4b4b82e90d3632c41d78cd5181e1afc121916f11a209f469587050c0d0de62c6837883cb0ba421d9247017244c4b2a957d084222ac12283af2c6e07ac0f295490c8d0de621d965529be0eba1a4c2f92a9d0ce619c8ad2868b198c5cc433991420de419c92610e0219ec83b834510021e0433186a50692357461183b886930b0c87e8b32868b0de419c925311424984380867b0692292ca05830720ee05940b98b53042a164c38586f90e7616cc4638591173e1a7cacf8c3507961fe41a290191f6604c419e81531fd130d6a03807f085648b25cfcb9f2c9d231e1bc92610e0219ec83b88c703060ef4611c34f2d4a2cca463d13305ce1a8405c92610e0219ec463867117334d6424184210991231e12388c696f701a40914b53848e1b04aa485b30e76592c2878073007a01c44cc889f06de0d4c2c8969294970de419c907702e60d2445092610e0219ec183824728161cec36282d505720af49958a4b214209ea525c6c505aa0af4ae885b32d8247ac1ff869f2d750d261bc915d06710d1636082151c1d0ce61bc833916a60e3433988a107161c043c0859305e6292c1a4871f17121d7461184d114a90ce61bc88a10672292c2c88349068a44d489d859302ca2e243ae88cf1192440c2b58c3517320d4c68083990dd2584a525c349068a0de439d8cb716f62d4c34e940b071a0e2c33982530df21c041838a4a96a705941a483451142308c268912d111a2d4c59986850eba233c46491030ad656842c9865b10024b5cb7a8c3e96a713445da8b5320c25bc4464865b22065682611c33916452dee65b833906920d141bc88a10e3e2dec1c6838b0ce60bcc3808e130f02164c2688a5517492dee0b288a11846164c4008ba511a2233c464889110ea440c5bd84d12b42196c96b8bb512a630fa65bc3390692) (ReplayFast.packedGroup 6 0x165cb0184eb0e825684938835702d2059c54f811d073e1ed47078782900b2fec45887dd119e21343ae92b509d21a141eb8b3b158649b454841a58e3e134417c8bfb0e6a16b40d9924b0efa0e74aa7930f072a06942f9864f1c7e247459c8919151e2b043ae920f17d906962de84d105f2565c45887dd100a206c43688cf109a383ca13875d23b6580c0b2816902ce1a140d2858f15fd281638f8353072a4c1c3a047858f0a34dc38f8a0503ca48b465bc71f05f232da66dccdb174e4a2c6024a058b7a13440fd8a050c9e196c2fa85f70eba233c46488512206580cad0816902ce06cc6d681a30fa624ac3c14a058e3e134417c8bfb0b7a07ecacb88b10fba201445d886d119e21348b8875d0ec2476c95a96030b2619441ca95a102ca05a40b383751c1e06cc0d28d07184e28145018cdb17da2e2a228c451093217b269bc1fb16591e160fd8b2d0e3e1e140f28de50b2234dc916c64f20231d74702d011119d34de17c871f03f614f491684d12b2e1f7445d88c90e820d4c3ae92b50d0a4a1469b4de583ca1c7c17c8e3f196f565c45d91588f0b13440fd871f05f232dc2c792bb119e232442888b122060becb01865b2b4205a40b38e090bea07ec2c792bb119e201c2de871f05f20dd470787850fae068c0d98dac99830be46f24cb7996e0be4268871f1c0932de26881fb0e3e0be46608cb72575330691c84d103f61c7c17c8395072e330494252bb8eba476c3428ce0a50b29dc53a8c4704922ea2702ce050fba23243b0523985f21c7c0fd8b3f245b13445fd52238b5a4eea901c0fb25e947e6120837aa27f1a1c89f51eb8bda1cd4293841b2cd5453e122820ca26b0f241f5512789461b42891c6a90d954426aff8454a1c303648a950bf8d6a56f2833c49d2445416e38f873c83f71c7c1d0904922b207ea824c8bb11721e248229312a0872374808c87522b13fc61ca8ab49fdf12642e347ff8ffe067a5d2c36317493fb634592c09f3f167c5854e25a43a237270ac395157d384e2cc92c09c1f011c022834c9bbf4e8c9ce4da7858644fa6afc6b517bd3576348962283f707ec1d0871f05f2159a0fdc37103f52fb60f5926d084a1cfc1a7832d272a2fb26a4c671090534ce051907a9a571adc120889a99a70be42cc84d1271931b62cf85c69853167c8974bb58952171a5d2c08306de02d40f5827a96bb47e43b941a5832a06942f481192dd5131e32c85a5098d27d699582bb066e189c850499986c633fa4abc363232524fe121827c917b12dc695465d8b3e416a32cc6b50b4a1dca303c6b50b4e1dca23bc2f907424c9c3af84770cb107ee0fd8979117a0be41d0954f0c0e1da439d858b036619745278cd31a660f0c68b859322d2237446d88750f12476c0d983c3077e0d3c7f18b5d1332308232ec1b30b161da438f873b0cba33fc1a7836306c2345c2c98e2522d2237446d88750f123f8c3a091db0a6217bc25b89ef232519762c583a1127e19741d890188cbb24fc161873b0366162c17c83a12a9e1da41de83af05aa0b6c614843b0cba2ed42c98e2522d2237c46d88850f122e944ab85ef0abe01b44fa49578932425c4ab86a9229d2e9621d858b00d204840b185d713eb27d45d24c298e76162c1d0871f171230a4b488d28985301c409095a6927f1cec0d9858b05f20e84aa787690e3e0f0c1df834f06c60d8468b83af0b2638948b488df11ba236c44288750f123f8c3a091db0a6217bc614928b127e425a614c2f90742553c38f8cc50d0a318c63648bd836622f42d483a105f21da438f858b278e17a467f81650a620d3c3a088bb1172418c8228c289a670bb4174858b19fe0dbc038816102b217bc25b95a69a2f34a40b085e89a1b06cc2d4858b1a2e3432697c07900ee0dba5dac589239e34a42f486f70e162ed2696c1b3077934ae34c91469a5317a4a9b85ea9a3309c413b867e9a2f03dc2f54d0da78a16a42c581b30bd217ac2a584c499cb05fcadc808299ab0c940cd4c39875e0efa614d5870705251e1d783ba8f0f1b3436587870e7907ee0fd8ae4928b06cc1e147f78786433c1de41fb8e3e25e417c83a103f6181caa78b5f03661fdc66a8c389283041c7f047f785d20f0c614834f0d6a4c643b641fb99ca2ca44bc8d1703660be41d0954f0ed21c7c67f83af069e0d8c1b08f5d077e5b4c68682c3128e25044a1894516a21d048c986b7048215042a190130fee03840fd93ca9a2f06cc38f82e107860d3c39f8d0d874222ec45c8789208a476c3b785931a0e2bda684c5f32686254a683c58f1a0312dc2f54cff878633de1de8ceb85c20eba672c97907421a1438f81b31ac6237c44286a92ade1b341a782c3078533561d08a4e99a7181c5614cd18be20f7cafb4c6d8d522e0466195cb09b610fc63686cd04720b0c9ce48bd8b164f1c45e8cc78d521ad458748bd82ca0e8438f876d117a236c3299258994b19a433e94430ce20b549a7916103be55da63ac12102c50bee2fb82fb0fb9310e058843d090130fe12393c8986b1cdc2944c0f8d4e448a5dac36314b7056c19849f58e264e5c34e848108f602c41f295a90059266694583ae86ef1e2489683770ec125e60f28ad292ef5a64b2b49118e2656923b1c8750be25b7a32cd3270ec5159e2688b5288ef232432c908121c10de608c832c869709041a443398bf631d218cc78b24ad))))) (q (q (q (ReplayFast.packedGroup 6 0x27e04f95c4a433025c0be51eb89163c628eec56509e216ea8b8d32b1d4145be8438b54a2c7167489cc723229144c625186850b8e232c3ae50cb8b4243ca859c7190ed540462cc924e9e1f0bd44574e458b32383e3b891ef11b538162a691ea853b10ecb4741c9844e072414e820c9bcb1a14b5c4d838432360a3f4c7c30fd24d8a6efc087018136b6a6881229b4f04d4098873126fd34de3a8850d0e19343e7e28d059d9e139c7de483d860e0e423e8d0df07be20f2228c53109ce1142007c00f0fa205aa67fc8712d0d33b6ac287fb24ad33762d092a093331a644cc4cdb8862226a66ac5f92dcd332e3ad9138998b1d6485946078e46181a19cc7590671330e39096bc996f16a4b174ca58d1e4b62622c04b26e130de21593529867071c7224c31806a51b240dc361103530be16a83c2927f0b5449f4c05ac3a2a82296c68d0a59300e9d886ff0afd2fb635f82d922dd2ede2d691428f374a5c3cd4ba787860ba48d7495787861b841b08956974b162c5cac6710afd2d5621384c28c9f134452a87650c9e1944b714a5b8366163c05c86a12b6e065c083966487030ba41c04481896e120423e84392975266625b86e087c706cc25b83e3296e17ba4bac4b70b1e341c2f281ad296d206e118832c8d4b16ac9f241e583f62b1a0d2c2f10785059e4cc84cf12ea059c55c8999099e133440d81670e3e1cec5aa86a50d7a296c0f285590a7a40e4801858d072e38148ed9257170206946614a5b8b56162c0d993b11a52345c2f486f10e02296a352cb551332133440d81670e762e540f285590a7a1a9481c4b958b56162c0d993e50bd634a45c5c07f176d2d564cc84cf09a2059c58a497593321ba41a983952c2d1a9638f897516aa16344cc84cf02ce1c7c3528cc496ab266426784d102ce1c7c3528d02945f1af4ac94a2d845a0f0a4ccc71f13322d544cc871f05f222bc45d873c93331c7c17c8bfb02ce14c429e853712f226642f9864f0eba233c43a8a2d145e2e2c39f83530c4e30c25c5c167163128be71f864f0eba233c43a871f05f22fec7048397120e242c58c8bed150d28b617c871f02ce14c429b853d12f226640d9864f0eba233c43a86550e7e0d3c1e182c321fa2c724cccbfb116222bc46788bb23b61d8495a875d072a1a140d989990e7e0d3c1e182e90dbe47c45c049999a1e28bc5168cc5172a0924619481b83f6059c40d899896ab193c9ec499993322d5432796b896ab1c7c17c91dc940b14c429e8979135712dc2c792189333059c0fd8b209037133c59043cb89a2133c682437d8b1e38fa0b3c16706fa5a5c1be81670b5e492c1e581e50e3e1a941e581e506fa059c2d7873524e2206c4afc39f1555206e29e8a0515860be4aa7816706fa16bc26a93e50e6a49c438f873b1036257c59d8c2f1521257e92b85f5119e5a2c66e481b8e762f5c5aa881b185e300a1e5c37d02ce595c338858b29bd0e06898867307950df61be838102ce16a40d9858b0bd214c44af438183ca14f44af437d86fa059c26a873b06e20e045c581e50a7a06941f1899913560e5caa090029333163431a856320710f8e0d58998834b06941f14b8b8d2e13542d493c50366162c1f185eb19fe15fcabf933519aa573a1c0c37d02ce07ec1b8838109aa16a49e281b30b1617ac2f48cff0afe12f425f854f06c23c3c536901f07be2c0a296c3df0a59257e0fd895e949757443ac858d149526ae0fd871f171625d670291da87c7572c00f83e2834b0ba40f581a487c71a5c389964505d2572c93681eb07c618dc5d28c2292bf2814563438183f60e048ed88cf2d162cfa1c0c1fb1606079429e816709aa07ec2c6906f27ca05942c9895f152a08f41cb96af22c60e024afc58d04ae499424c85c710f2418c3c4889d24ae336a40dd0df27364562296c49d29f90df61be81e50e3e1a944ba4441910a1e121bec167278a16a426a81fb0882162c88a90cb2afe19f4338897506fa0e741cf8929125a2c0c557914d23b65674467820b0a5a2d121bec167278a162c88a85a9219605944ba81712afe06cc26a844103f60be44af86852a9e0df41ca8c2d184e26ac4d48b6910fe476c8a68c4511a2206c5d34bb780ee13125d3c1e1269d257e338867d0cd2059c3ac81fb05f2553c4af81fb0e3e0be45cf92bb174e2324840889c92bf56b44af8910974f30146528ba692eb07ec5a4481b910a369a402d16319811e1635584a30d9517de35386ca82d30e7c5db416785f21e1439a816702d2488c0f2853d140a19ec1ce83ab2776553c2c988051036164481c8e410a1e25d42fb8c3704025bdc7d945f78d7a1cd42fb86270d362e6a61bcccb23a633b24bac71f1233381492b481ba446079438f8e0524ae206c54482e9017209ec0f58aba903728fc51e8c37118e2e6a402c97312ea2ecc5ef8b5123a6231c5e945f78eae5524312802b00460724afa41698e3e05a40f285f70d4b1a14808465b81161f3a2fbc78502ce2ca22fad25727a6254a0d2c0b904f505a63c281670e6a1c7c17c85ad24e2492c8a1877d0ce61a941ce954f16521a145cf875d11a2233c448888510ea2c9cb7a955b17e62d446ef8bb282cf13440b3922303ca14f49dd8593196e196c2b4886d10ea416a0b3c4d10e6a1c7c17c81a503ca14f450288050c9e196c2fa85f70eba233c4648a5510a2201c43a91030b26) (ReplayFast.packedGroup 6 0x2ffe1bb868b14ae1d7446490450e224ab452c4a5b94ae0cac38885930b324d4c5954a59955a448456d4a57999e296a195c7110656333c5a543e3872e11da195cc590e2232cc19583e319ea1c446598c5906560f8c35a8a57190a1c943b983a507422ffc9568cae94af1c446598c5906560f8c37b85930b4a4f9468d43e399ca0f8c30384450e224a042bf88bd0d6a0ddc34585f10e2206cc68385930ee61c9452c8b73178a295c8be4a598e2231ea1f1c3e314b24d3a1f1c57f0b121bdc9e28ccf0e22498c1f1534f8afe1c4445e8bf7074a31ea52cd23106ed295e11d96d686573164195857f0e264d3a195c71114ae296462c83770d160cac68d911119e94c1e0d9925f8e261c4437b86f50de61bc417495d107860c9c1b0836324be547c8c984bd0fd6191a667cccf0e222cd42bf86f10cf60e7498386bd2cae4dc41bb8711124a248c58f8adb0a66133c17c961d0e560e5c6688a93118e2c02983d363260d4dc62bf86f1263a4c629b1cce506ee1a2c2bf86f1228a164c66b51c78482587a667c57f0d7a0ddc38886f1276245142c98cce92af1a6c1748956a08747d48be4ccf8d1617c45888b2b22fa10cc43788710e0a234c3b2904315261a6c6678aad0d7257848e38b00a0870e5c8419042a38f163c8e3531d875219ea8f8c4b723e14bde392877289db13441ef84eca4bf1a6ca8f86e09f3f03ec09d92f69a63162c66cc1b30bd515fe7cf8ce519b2497c2cf85930e221bdc98e857f26c6162c69853638dee0ddc43f93e50e222c0298ec71108762c041bb871110fe2d1a92fc37724ae336492f86a9119241143b5872526254c663888aeea6271c4456d530f8dea1bcc53293709f3f3e7c983c71116554a0658f93c5160132ce46d87891965497e3888b4699a71c94669512d8e4659e2821caef255a2ab27cfccd906ee1a2c8888ce49bcb1c942634d218d521dc266cccd919cb1c445884cd998b2296c3888b4719b22cac38886f70d4a2cd41bb868b0883495c22088d099b31c4452d86f119b2424c5564cd98e220ddc3458b9b24ae08ec12088c915262bbc88196272af1335e26893dc999316342d948cb89461d744659072996b03dc2624cb3a4ae0dda62cc3770e222fc45804a5b8e222d2a195c0b90dee1bd437986f12d62497c9ae832b08420c9c1b18a5a92cf259c86f4b9b8be2587c4689256971f03f45a9c14329350dde1bb87130e222cf251fc72508ed0cae2c680b926ba5ac42108a3f03360cac0908a5ba37e09ea51fc1ab035e339251ec3ab0cf50dde1bb93128a0b41248ac437798b21adc1bb89790e321414821876a8a0b31641bb89790e263e7a1bbcc590e260ddc46490452626448456a4377a3b60ddc38986f1147a28fc282871315d21c4cb578a8c947f2bec98e96b12bb212cc25c803f28260fb400f95d5010608ac3124a3d8a0a316438c8713147a2e3c65396af173528f62828c5923b61c643898b530e2628fc66495d50dea1bcc52d450598b2476c38c87130df2141490f8b53147a28fc6648a658d422992282c71318b2476c38c8b8f256a14145cd4b8fa4864ad45c74c9b873a431a649c1651295322e20f82310c9531663899319257a4e42611c8cf119221d484083830dce45625c3c1b30dee1bd437995d52bb256dc52d832b263a308c172909696e31b6c33f4b53a4862c2a532d5d52a09141637c86f7170d10de1ce966083fb1acc38d85f309a21a1496c92f30eba43f46f2804703fa150c46888cf05122244442961f1136214443a86190d9610dcb0185050f0d1726019803709dd0dde989871306ee2d4c1ce85c90e321adc3b688db0f12299489692b502ca55e45464a658b924c4c35b871916a60e743b688db0f12476c1bb871314ca270c4e28c5927f231da532c5c926261adc38c8b53073a1db446d878923b6237c44883770e26322cb7a8b7119b234845328a6327f1322e5308a5f19ae4fe468f4b718b924c4c35b871916a60e743b688db0f124ad42e493130d6e1c645a9839d0eda236c3c491db06ee1c4c37c86f716e22e1e90f9263170d2dc66648d0b173517262e4939096a717243898b3f26260a1c1bb940b042a4c3c5a9871315a90dde389930706ee1c4c5744b53874a4a021bbc71306ee17246454377a626059c38d837726e61c4c1d1911d11ba236c43a878923b65abc5a9915912f12d4e0d989c3138a2dc464983bf05ca576484b935c86ef1c4c9b185c90e26326c38993130b920ddc64583a319690dde2688d3519661c6435b83a316a60ddc3b653918e262cfa9c6c35b102252029b9d3130b920a1c1d75371abaa296a65ac71b0ace44741bbc37711b5326e65a8ca70e32326a2e4c7130de217243bd83a926314d8e63b8167194d172638987110d7a19022e3c5c90b8e0524070946a8f030ea486386730f014d4e37c86f702ee0e3c33e8586a41f483c8ed534f8b1e02e43508480a6531af49d84ba58dee1bc42d58ba527614c9e362877a9937493c2d28c9aa6274c4c38992ad26332ba40b38ad4a6271c4c55353118d321a6c5c3530f8e262ce2983cc8925ff059c57552f58a261562979c71b0d0a4f6296cc6852c1e4f4c3ae52d781ce031a95ec3a924f14aee8e78afc9927324c0b38c589917322c0b38cb4a50b1aac3568be884db5abc1cb826c877306cc1dc5265883a101291cc2e92d8548b616882230e7d)) (q (ReplayFast.packedGroup 6 0x1a0c2538605088225e2302c17906561bdc37890930c0a1a942d58bbb0f02059c5e4460597d62f042d681670f022f32253c1bd06ee2e640bc84a70dee1bc48498ba4894f0cac1bc8376837b0ddc341925711a21c1430288850be20c2c3bc86ab086643f4365889b04b2087c25390a303791de60bc86f10656308c4bc837724ae233c2688c310ef216b48498bdc986321d436294ef177a4b3c96c833b2aa5308e1bb925711a22214195868302f20c2c3788b870f0a53bcab1852497bf05e41bb86f1140a164c8a28aaa97a3011c6c14ba597be1a945e84b758482308a50fc3dd0c05211e360965690031a848ff47e5a4ae073c46887052b091e565d281788f0f05dc9774745a57a05e22e4c71d21b9171e0b3839716e906fe34d92cc82f30ddc92b880102f22d2464d832b11a222141bb868b0b8e1e144bc86cd0d96038c3829585043e06fc38f86e51862180c1ee8035119e21d481f88c910a205e42f8830b0a8624ac3ca87e5037a225421985c902f24f1463941bd843e09640de81d48b8f0cac0df871f0dca233c43a885111a22214382817906ee0c2c2a18a1f0d161b3436580e32b0a087c30183dd006a2fc43cb8847095a14f42e387448a87150cb1287448b8f1a2c36686cb01c6561410f8cb30c0506fe1bb868b11a21c1430183db07ba561401a832b119e21d444288c917e205e42f8830b0e7a1cfc8ac854309c231645fd81bf0b8e32bc87e86cb01c632fc3c38cbc997f1a2c3658c59000a0bf4659d4d7102632ca3c3c73d0a8624ac21ac6cb01c600d43c387950f061f9421a81d504b2225265ec4ad143e36322e3c8010b8d32be40085c719371aac0bc8b1298630ddc34588d10e0a180c1ee9585119e21d4442889117e220040bc832b061633841658cdf0e361a9c8e295530e7a1d8c36686cb067608642a180e318612e1e38d8918900320040bc837724ae234438290df1605295e345930d24ad28163458cd69003200433e869906560ddc345837924ae12dc4688705170e180a400c17916260ddc195817910021be459692570866232488195a102ca0e3c43fcaf102ce2b72400c6f506560ddc66286bb10020de652d89790d161d7446888cf0e0a214443a958522b21d140e786e5069e0de4275480182f20cac1bb93c50e260f5c34586030e0a230481f8d150e36281439e47138d3212dc388c43b0b1211ea2e4c1791659171e0bc8b488aff162c88a42cb85960cac56f81671595149629e9257119e21442e488d30f1a21d446887050d16456430195850e8a1b9438f83dd044213ac2e3800526ed10de1d4916a86331b049ed42cb859605e458142cb86ee0b2c1d488010b26495c4649103063215aa165c3a905960cac1bb87130e221bc44009257119e5ad4b308cbf0b5a296c2c890150856143c98e92328633059494942cb873a10dc8b58179199a326c0bc83770d1608e41268bdb173632f20bcc32b02f207ec566832b03f60c64165859306ee1bdc2cf8979239e2fc4565417986ee0b2c2bf85250632164c19586f70de205e443f92ad15c2167c4bc91cf17e22b7a0bcc39d0b260a1c1d288f9159241e48638179281619ccb258acf0b4e2b3243fc2cb0632164c1bb86f717e22a748e793f28aff0ddc2bf868b10fe1d74467968b15e521fe1bb832b0e321ad4657457f8596164c37b93e50631149618c82cb06560ddc37b85250afe164c38c887f223a237c46e870510ea437c81f915914ae2bd243fc593199d15fe37b837706560b2c2c983190a4a15fc43f4ccf963614dc2ce9241257625e243fc719199d15fe2c981fb074a21fc29b859d248225e48e78a9d255a2b7a292c3190596164c195871906ee1bdc2928ccf03f615fa667d25711a2233c382887521be45645658a57a39e25e22bfc3190aca295c2bf8ac9255a2a622bfc57f06560ddc92b88d1119e224443a88b7067a554a292c3190596164c195852515ae07ec9a98aea8a4b0b2c2c9832b0e321bdc378852486330b2c19583770632169492b88c9208a2b340fd91210c990c665688377199e2a8c18c9120999f4ab4572832b03f62b42659cc5906b532be18c876c990b0e945274c7ba08a4482292c8ad223a0fcc46e852510ea48fa134c26f01b609a262cc2212b092ffea3487c6970f0f5c9824a5b8a7a25e252cc31922b50b2e1bb83190595295e1ce83a51592598456842cb86561c64165876b0d6a1adc326487f95c64ab4550457f95d64ab455443b982ee5a34b1442cb865607ec16583770d16556435a8acc86e705240d4915106b50ca60d98c3885970cac0fd83710afe25e438c8377249e0e5c52c839d07460dcc53f82cb06524c1c59443298366497c1bb83b9065256dc5668ad910fe2b2a1dcc58b06ee295c1dc82d515562a7443f8a9e94b30cac38c8fed06ed295e38986a101725ac421d95cd007e007c5c342cbadc25bb2164c2cb059251aa435d41b040d193654f92ad15c115fe659832b0e321dac326875d0656233c43a871922b10cae1958a5706ee15fc8ce88c9208a296c52c871115de4a3c56d839d10d5296e3888a5a86570cac52b87110de60ddc52b857f233a232482291692625296e52d8aee8aff15fc52cc3770d16295c3ae88c9208a1c4452c46f38b3e2c422bfcbff26320e5c3888a930afe0ddc345875d11a220ec38287110dea1bcc34d96552ace090c21691c91601) (q (ReplayFast.packedGroup 6 0x352c6b080db1a7e3614715ce3d1b3d36162f08e409ac3352c06e8d3f1c320f5c33a866508fe368c6c28e271c52175471584f91c3217e458c83df15e9351620d942a9a7f34fc6b08e3d1a89358606992b71ac1480e18b9202a57717ec2fe94f6a56f023c8ab8d3e9c7b10a471e5015878e0fea101c203024d34fe69f932b20294a7620787989c3f0aa471a4e199c3e386286ec0e921b94a0660e8dc8a4bf08dc8864d3f81be036469f4d87829604f46c34dc98092011c6e452418dfa19b41da877aa46704ec90152118b3e59d28ffc7a5014938f62fc85fb1c79473e20895269c7b1b7c8e54e1f8bf217f4a5d49b7868226da6c5ce3d1c3a13fc6c44ce399c6387a6c0cd8b239e13dc27c8d80a39f386c27f8d868f5b1eb405251c981b252928e2c6fd0e0e0134028852aa323012c95b5179827a040c9ba4ccd8f7e33322b0c4270ac145a6082946e937717ec2fe89baa2a3296c2a45119844e0a9488c468f8112036c05240058fae20443ea87df0f6e05140198221062a04741af835b000a003408080ff0e3e1e5c0ea81d90fba1a3c4408a1ea2831a349d950e9810e029286ec2a92421430e2eb855aa16708dc3a98c94a14703446ef50798e121bd4198943ca0cb0994981505b82921ffe06f87ff0599405606980df1aa93fb68c8834c9d5f0d4c5be4e398096013c1604dff8dfa1bd43aa815b27d537f633686650dc203d49c54ca38dfa17e42fd86f51945378617c823d069137762fd85ff045608426dcc0d31b1a03026dac0d31b6a36363d58ccd8fa6067a65fc397152930762fd85ff04512eae65f8de096ff19dc3848ccc82d305a460e45c79756171c5bf4d83994a5b749d24d69882e12c26a9c42b1a3534ee11b8c949a3708d43a24d158bf217fc6574d079b7a34ec2268db899eb354c1cc8397183933ce33686650dc133c66a08dfd089a37fa4b3c68b12cd339671c8d7699c30a3c6ce4ccf8dfa1bd43aa42eb8bf217fc01e822d05d607ba666d503071d330e1188b990856121265fcd6909ce377265ecdc31bd209846a54cb38bf217ec03d80790c8932be11681ee99471d5421591ca993f10ac3224c9b884e132264ac4290e89224e0bc900f1125323e2d6877c9917036463dc143033d31ce21391930ac531c6342911098d7456c8828cc298c325e459a4c5b9ef240cc2e1903c98b33de481c85c52065315601c803d1f2a33cc7e44c5394b61d0261ecc3d0ec93126269931698631a449e891da984740c4757848b204d301e755849120452fee81a902b09163aca5fac06900da156a5f7c73509aa2f7a5f5c6b521652f9636087330fd52e6601e9494970f1074a60933694ef2bb45c38b992c1a29da5efc04d00a214ba53bca771666167c5874b99970e2bb453b8b1d0b4e2c3a53bc59314ee29d45cc4bdd83d6472a5e5c70121852e1e57683a915da2f2c0bb8b8697972c3c5e5859322822cca5e5c59b16392f2613380a4978313dc27d8f20977f0d041024bbb820a4a725d2c05129a52e6e56d83a515592e660bb95b2971b088ca164b87ad1e19c49eb4b75893a40ca4e7c9cf05f52db60a992e294af1ba4b0f43db8d660f6a512c23305e127661d0961c9377106c2024919875645e217dc72705f5211e39087728f2b4194303478189a222c2328c75f11a22324b1891c688b31ba437186eb2119114e22c865108a51d162fd85f90c8d1a9634896148c0b31ec4644543a3b61fec9754525872e552a253c3a127cd10d6342875e87bb18941e794b487b70e7c6608201103a0a621bcc6852abd0dde11b836e865708c40f742fda6f20e2c1c686f90e020c1c335867304a65654a0483c900590bee35890e884b3096444d42cb8d7a550a163c7592be10a762ca8cf083fb2b340b38ae0837b322c312417986ee0cac0bc8b8d24ad05e6195837703fa495c467887514b6416c0de8377065607f44bc817906161bc429285930f022b220dec377065607f44bc92571192440c2538377065607f44bc8b87058e05e40de839d15a2289456b41bd86ee0cac0fe8979170e495c16381bd02f22dd40b282fb18c25a5c14e8ad917320b2a17dc32b03fa25e41bb9257037a2dd40b2837111a220ec5c382c702f214b4165829d088107f60bc82c70b5a492c3788781244606f419583770d160bec17e816704820de40fe8b9b18c90de63ca832b05fa059c1bb81bd058e05e491186f10b5a1e0492582fb173226e44dd8c55109e4c3c5b642fd86ee0cac0de82c702f2488c37885ad0f02492c17d8b990dee2bac0fe85f518961a9462442fb95b2059c2fa8aea858f05e437882c7263a1de419542c786561d14163860518e10b1e195837706f20cac1bb8b9905fa06f40bc830b0dee1a9416382fa85fb314c0b38c8e85f7327c0b38c6a858f1ab4268925714ae43f446888cf11920f741ed82c70e0a221442888752b0a150c56790fd0d1617c438f816717f60bec4ec8c9505fa10d23bccae302ce2b3a0dec17906561bc40de867b0ef2211c5df816707522f2a423c17906560ddc423871f1531211e911891912f11de60bc86f12125129eb218acc837b06f40bc832b0de2129c5f78c71223618160b38ca2894f05e419583770de2129c4bc909317ca2f7c5c38bf5108e301a253c17906ee1bdc8f18be517e22f7c5eb86a517e90b2e1658c5a88832b940b38ad0837b06f41bb832b1732) (ReplayFast.packedGroup 6 0x15744768a0d002e490c2689061119e241c4d882f506fa22c24ebc8ed002e2654888898e920f005c48389d72532275c4839267135d277e34891f51341275e47689b911da241c00b872513da29144dad14913131e2c62b4907920e23b45068016920f005c4c486c90b2623b4017806f00ea241c262854d244126264768017131229142d28a16931300bc00b8d710c6628e44f684d10b4a168c50e89b1002e1c9423b898905ea41844678923142126264da802f13e226244ef92a713ad27c64768017255a480a4f6cd71005e18cc51c88ed002e01c4037807300ea27c44dc8943230a11dc1ef89db05924ab44ca49b591da005c2de89b513da16645228a0911ce1642504c9b511da29146b882e118aa250a4f6c5bd11da01bc03a8a1f0b2227b42618a63206527b650f88ed1412499c4f64a63936a23b424e89f1140a274a50fc9b511da11144e9868b11ce291466b8a1691cf239c01749b5802e16f4476868518ae23248819045141a44a47198a1f14c6128c4da4a63802e1a1462b88d1110a448a50fc8ed227605942b589b893f300ec01c81b30b16066a4e8c9bf095226ba476ce3322be274447649e587be0b224e9c02f13a622de53189ff0e1e22da4e9c02f0c66019434c89f893a323f400b83e311f126d600b893b13a611dc4d848e78d3201921f1c72507c522de01e803f0d3a184a3fdc6a90d990c7639282f50fba139418e4763807a00fc4f2447787420e5c6f0435985f20d22164d0610ff64172134c3a7077d00be45b8a6b0d26005c23b8719050e00bc4da88e713a226b41cb823d2d5e234446788c90e0a1fc443a9045143e09a43b189af06b22724354873d0e7e43f40a682c88ec717c485f89b086b300fc4d8923113d626e4389897884d3287c43a823d0e320bdc0e9904b06b21d8c134922c93a326d445b8a6b255a280c4c249b5916e17c4535801708ee1c644ce88f508ee005c0fd88b70e3205e4956900f05e626d45cf89e6936b11dc00b81fb13a6005c23b88b703f648c44ed89b517e227424dac039007e10ec2c69454933b41841cc835305ea596a45bca6b002e11dc38c8071007e01cc53988cf10ea32941b788b7138626741a9839906361d0245bc01708ee22dc0fd88f88637200c1a982f5277a0c6c2738dee916f29cc4678875002e11dc38c873d0a6e29cc467887508ee005c38c873d0a621cfc464904511a2221445b8a6b0d2601c400a8ed306a626b44e389b5049a0e9c313873713921aa4b7695910b26188c8a54ed391ea329653988cf10ea23444428a6b0d26005c23b8719007a00fc18592ad194a4da434b869d0e7e1cf476989e713a21aa4365849f13a53b4e0a6802f03f6239c4e485410d520b243664ca59386059c4f04a73a56a29aa45bca6b0d2643d453586930eba233c43a88d11122005c23b911d0e321cfc45b833d11f129ae71988ec88ef11dc719895888ef005c53589cb0e4a11dc4f48a7322be291a539c9cb002e1c949218a1894d70e641cb89a7255a27a2518c07100ea158c52d9002943b35c449d49eb8b3e2faa4e6c59f0d6a1572491c5f11161005e00b9099124526a63428cd691971a144654923924626a400b89eb14d62734501c69307321d944688705194927ae4d489cd0d260e6412b8015007e18ccb158a750d3a18a45018a730d4e1d9446888850d261b2c24f8a1c93cb1c3c93549cd9c662572491cdc5002f273400b89ea880b0524769430d8e6a4c6a00bc9cd1246005c038807512f2478c2af88fd02ce01c40098133007600fc4da84cf0e3a14dc7728f1b1c6e59fc2c789af23b6233c1869606802f01c400b80750b7a158c2028a3109e210044f2816713623c4c91589c69e2714f46ef49e580ea005c27884010a7a274c1d5916b13ca377e1fc9024946328c48ec89d69463059c47c4405939601c40378013002e01cc03a83ab212645ac39a909d14de10140998a310a6628641fc8fa71e260d1c80548cb8b36232a4e6d277139928e63458693129d27364e68a79255a26a41a9807300e20dbc01d8039007e01d451c8ed5033606cc2b14a39a27601cc03892ad06de0e9c0c183bc93d7273453c816713d51eb604380d10f5a377a506ca0d1472167c5045203931e16944ca4a0d8b3216945065191a41e40fa89aca5b25e541261ef905c9c670b54ae842c1809e012c33e8671058138ae48585a71205378e48185a5121d241e48685a3120d2116a6d848b1089106607496a0819b106489a409b813603326d4c0d729ad36163948d089a971a349f440599a7e352c02c8d7b031e36226b0c71920921cfa02ccd4b00b234fc0c58dae80b3352c69f8059030206246d440599a9634fc3838709022e358402c8d5101ae03547158da280b31c1c38481171b0a352c02c85f90bfe057c0c78e3301ae035471485e3084e156c2788de3260235d470392031b7d38ce0c78d611ab536166a58d85031e35567198d551ae9361669f8d659b4a35546b24d61807217fc2fe91909aab139c70c4bab87ae2eaa6a5cd3f1c320f5c6a580db1aaa35846cf8de3031a2eaa6b0ce3d1ac1351637e87071a8a14aa6b0cd851a9535566a580dd1c5e35846a580db01a2033c21392b702be38f46aa804b0992530c9f5801101914ade69f8dae9ac3352c69f8d611b0a178c2ee8da89b0b03747174d619a96037437e87071ac214ac95d8e2e9ac3)))) (q (q (ReplayFast.packedGroup 6 0x4dfa414c2630d1d205e0089090900746ac06580c90992130c04c86bf2a191d8e90896750b2e2cb23afc011211d1d0e27f94a48df71ec441480c300160fea301c22f064a4f8c9b744e5882600dc07081490f25138606c80e11ce10df603d80790c910d2638e86ab07f218643378492865f169c58a40ab84ca02aa18dc0d929510ade10e834106ba528c096426f85aa4b2c15b90d12a3d01d60bc832e80e72cdc56983a115cd01c60a0812880df09ec14081c503e100fe0089097248d00f60088235010500ee008945280733d2c745848b1e9100be008804d0df5005e19f9446802b47d4ad04011802205e400a82f3201d005647c801502ce00f200ac03d00760d3c00a80390d1600bc00b8a791302272c120839f06920e5c4ac95d122ca0ec48b58a6e807b00f492b8038807b01bc4d6801513d21c7c01d834f00721a2c2f888d1119e1c1443a88b10c0613843a1403b802200ec01e832c807301bc00b803912d200fc00889e124da24dc01e93690d2e213c4f34039802200ec01c803d007e01d4038926d065a22ac1b2956a80e322a4008803d007e01c40399369129e0e5c27289c280e701cc4a7893504de059c4ac426f926a0be40378017063618a440b407380e20e5c4548073114a09bc1be84e59be633021bec9c30d2e2722137c6ad058a1b32039c7890ebd01c6008803d007e1a049b48a3880df0df400840159b8a0046037807122d6004400a803f00e601d4322864904de55a4331962a80e301bc1d488fd00e21a1445488f9002623d2137c07300ea1d8c32440718022247a037c02f002229d4017801713061ab487e82c3058a57444ae40658d0a004e1cf955e8023004447a80650cc600e401e88ab002600bc18d8399126e4ffc4ae401380ca1a643198039007a22ac00b862d0026259449a89c3135e271c11d86b304dd004e17a80170c5a01943318039007a22ac017801312ba4ffc40b401380e6005c00a820d00ca198c319802f00e201bc01c803d00ea004c536880312f64ffc10089e11cc23df413083da802700f471d4011807200f4455801700e2004c00a80730022269c4ac8399041a0dbc4e582f509ca299c0e981311ded139600b8981007600fc3138a6f0e5208046848f9b09ca3b2a008c01111e91c4e0e98ef6802301cc03888ed06de0044039807106de1c4c5184011807600e4009801113f206cc1de8193075205f2476c02f12511fc61a98fce8e271fc438943db84820f6a473c20105f522de7c18e6504ca3ee23f8c03b007a0c441898ec88e2700ec01e8f89062e3b5a017c7f1005e1c4c46b88b713591c4e01787f1002e25a41f18964805f1fc43898017007e00bc4b48965125e0be439283a10ace5ac44b9402f8fe21c4c0178685007a00fc45b89ad126a0e8caaf86a1130a4da40bc900f1b8a270c1798c63139522de642802e8fe3005c478802f0e261fc445b82c50d5243f245bc02f0d52005c4978935074a544a3f8c039007a091ca00471391521c4c1d288f88e2722dc47688e70fe21c4c0178c57149e23244df90451a42164cb0548ed805e444c52789b091cf00bc3549513137122de01786a92a2626ba454c01711e11fc600b88f1005e1fc464289ac8fe300bc34283a32abe1fc44d7898b03f6371450047f18fe200bc35491db1192544c8228d631b8a272a3f8c02f149e2612389c02f1312005c478802f0d5216f48908685007200f44d789d123b6234444286d105860b1413d89348abb12a4819431d8e460c72137c3990d2217c40e9855d20ba418446887f104de226a2aec82d119e4182137c44b04dd0c762ce876a805f23e400b803f063a00bc4bf855d168e07ec89089e711b60df43c489a523b641844ff96b112a9157600b802f12fe448446d878923b6495c45b431b807600f46a7899e805f005c392802f0aba26040fd8969002e26040388039007a00fc03988a9125e0df41b7896120c20e641a988cf06364a322aec0170c6618b44bd897d0d16019433586990d3625ac49783df07c6447c1648969073a431c4b0402f863a448446d878923b6157401780650d3237144c5402f863a157489088db0f12476c470878d007200fc017898b134e10ec34c871308fe318452d898f093231b2017d2b5005d157689088db0f12476c3928071007e01cc185906111ce0dbc2ae8a012d622562473d12111b61e248ed906100ca1a6434d89388abb237443a803b007e0d4c3a0853114b6162c76a431d802e00e401e831d0aba239c4768973132a291c89081fb11b6276c3c488a920c2250a476c725002e490c4b68725249e0e942b382f52405157618e8725002e25fc522855d1349239e39d831d002e18b4032868111da13443ae88c9208a44844b082f511cd23b600b897314820e9488f48e78e4a233c52a92971246169450b8a19100718cc3168a5e8abb0e9417a856686fb05e46dd431d9b8a00bc349847702f21c9400b803b007a403c83a82f312d2276c1d28566805f05e401d8039007a00bc0fd9075126e22ac4f3402f807200f45a388ab12b1005e0178dc511da005c18e8e3306fa250c921893a86fb38cc18e80170e4a24d218ec8ed002e1a4c4eb831d0e4a26e400b872520c22324881967d13610c7634989d70732241c4738445002e0df44e985f10592074c83088cf1192200c18e89c886fb1a4c4eb88ed121a005c35486930732) (ReplayFast.packedGroup 6 0x47ca8b1d29b2241300e33e86730b56300a8a7c103082e216e52d885aa29b051c0a5814d1d7944760199338a2171844a879484a20f03c421094aea20b03dc36f842909890a9e0e182a7009e109430890bd1a32270ca46510181f650ba87ac15f0ab5436e9d0822b1d15349e03e8d26a17f17e4309962b004e071c98a41cb839608426c1cabd15ce2a2c6c18b2e98df1c94390872318dd42b62e28f30a14f1714771509d81d2020a84bcf531fca17147ef50918c224eba847c04f0456020a83ac2f51b0924e60a489388fa316f43e85035847a436a5fec6ad0d561a9c5f14827904e40d25f0cbfd093e2f82674cce906bd417603d808105e141561d28aaa853b0a742ce8599162938e62e185c1205d321e2e18f18989b19ac3318e3898032ac41d28a96979f2f3c6588c87073e30025e7d055179e0e94626505587460e845e1504b87422aba820c3a3073e2b7280dc2412be54056a0c859f0b3a2c12671c5dd16a916562ca8ce2a01f009401582548fa31f442cc8b069a3b020403e855a99c7338c14e8d1c9897305417a8c4a855f0abc8d5867ea0170e741df4ffd865601d27d3c395147d3e6e18081ee9efb06dc0da8a749e9312fc25e88170dbe0f0230cd3a910dd13ce38e90ef10ea4b3c30c84f30e793c4e0f7836114591d061a9871f0e813bde11882370665248e17b89229dab5b4c17481ab0ebe0eea769c13d033d0f3621283cd07d92ebe044816a82d305a41d083a5175d3b2e121914e9d1701d4180820c9cc303eca244def88d60fa26bec141082213ec8a8485b828215246be80708caf0374a5446558cae1954b7147af820605b23b8c17710b51dbe2fc870f0e19080e2cc8def0ede1dc443892e08183086c3f487af0182001c00482029c77056ca564e3381a258248514e05877637fe11680749be73c3c46d4def91c2234c2cc92de908f1abc4234de3829a51aa6f0c43127be476a6e2c119069e0cc26ddc2252c21024e04980ba9b5310a42654d79aaf2091c17f92c50d3e07acadf4d718172574c923443988720f526a7c34122f134de1d491949a230ea482a93fe93bb265c1ca89dc9a1306bc0d58a7499831cb43aa4cab81e21312652c4210989323e5c585e698e71e4488290fe98db03bc1784c6385ea522a62ac1091fc1308e17a916497e31344909917c8c0f0e943034bef8ea60f0a5e8c3651289115e018803708ad2f2e268960310a620ec01880370d224b9a5d3c10302d5221e1a096068d1f036c10d88870d1d2e96a2283170fc61eec49b4b9f84360d04420c31326ed124e39383f90d62168421984d31082124a008c0111bfd2dfe008950296eb00445bf4a79802231ca17ec01105f929d600893ea94e700445d2485b8022216a532c01114c9255e008895694df00445d3438180220e02450c011114129b6008964a918f00444634a6b802256ca533c0111955298e008968294bf0044b1a4a4b8022560a524c0112bf50ffe00883fe948f0044ad34a458022425a520c0112b0128e60089564946300448c94a21802255ca50fc01123152876008916c849300441244a1980224b22466c0111199285e008917a94230044a994a0d802248ea504c01127f12806008914c93ff00449f64573802215ca4fcc011272527c6008934493db004495f49e980224a524f3c011236d278e00891e493c300448dc49db802246ba4ebc0112365274e00891be9263004449849d18022278a4e5c011208127260089176938f004488549c38022441a4dfc011220126e600890ac805b004401640838022020a4d8c0110d364e4a303c2010c0d26be73482611f1922e6aad93ab117126b63ab96948c0f0bec8828606934f00442139166824f04fc09341e7810211aca3e81e707e126963988d36926b012449a499f8092473a449c2ff112526563858bca931f00d45e8429d8b7a0a724c5c5ad1c0923d604e88f4930b010c6d447d18ed248421eec67107b91a3634687d0930705e48534937827624da4c0c0fd289125fe206901492fb0bfc03a4419854a1062186c5af061925ee39a8c8e92e71aa494249718d2e4c424b6c17924e925ae0bc925c92d305e4a33496582f24e5a19ac17906691c560bc871492c316bc5f7495d82f248524acc69d1495120634c8480868b19c41a2495582f25632198c1790661253e0bc93c092870044215823513c524eea4185c32c1124e61119458926f03ec08e493581c24a72496c44d06351bee09d80fb09fe1beca1b491f8c0a476a483c01102ee15cc42d44778e6e1faa1dcc92d0772244c00f806d1206245c23b890107d612741ef901a88ef0ee448f847708760144027801f00d601b424286631a2111de1dc891f0876007c03686991a210ee648184771226167c1dc891f120210eca74890709462484313891d22b6236c3c492b526ba23ba483c17726ba23fc4b88ffc88ef244c2cf891f120e16e48e991db0a622324497904513d624921dcc91307722dd448143b98772247c47f890126ba23bc349847711f50ee64818913123e167c48385b909aa0ee2497c051009a1354398852a9253014402684d52a31247e2db891f14ba29245108597120d247e2db890d9bc640f2483c0510096308a47ec9a1276a437a47ccc570f16458a47ac01104a2542a199c179066523c6289927c91db35e48a848a994b62cd42998b1e909f054c09881350a42)) (q (ReplayFast.packedGroup 6 0x52e4986916b269e1b24089930d0e661b048b5807d25b615642d5930f007a04540488757262a4d4c139916708860f7401590cea6a752e4089842b26220f0a9a7c0b926320f0a934c58f0ab10696211847c822b49a42ac8113807a1d5c0d285ab0bb2175c2e8934f01224d4c0be811502264d5c9899386a6af15542ab809102fa1d4c00d83c313a6291a9a9c753034a17641d483bca69f0694934c5d90ba2066a7d1d08719353e2e72883411cc53e1606980d91c9915f61a08f14834b1b2421587531a3a421c87a857d213206922bec03d0eae1b24215855b282e43d47c587531f0a1ddc2d983c30afa09e27c5c03d1f1615dc2d94f8b885643d40cd457b8af656627c2c75307793546396874d0eae4cfc7c28385270e0a16abd84de807b00f414285ab0bb2175c2e88d5102b63e2c3ba94b70d923e8c11a819701de02e498c516d9ea63bd41a08f429f471d5c9898197016e0f0c3a894d10642315426f8367003e24c27c5c285007a3e2c364916b26193e2e2e885d70bb21b24ab486c526b202e41df916d0779354614285d10bb20652664d16b1f15327e479891d040223ea142c6c9210e326c2ac872d210e34745fa803d0eae354464f82850ea20d9440b8c5508463e8c66481949f470ecc0c78fa30ef50a1636485592132421c68e8d51007a02e417883c31a3a2fd41424d51807a35442d9506f827605147824d518b1a41bc23e963d09b6108c9344ce199c235429a5d305077948c635082809d9704f40a48f049a93198c6a44e899d1248c213fcecb274209fa060cfc31f5a3f7c78c8eab01aa04fc06049f1868e0d047e844859e1a3bec19e8f04807b00f42ac85d90ba20654065c15b296d00f636480cb0bb217442aa8557032e1d4c3a683c3077a00f40778777003227c424244cb86ca01d2065d0872456426493e934b0196159436484cb25be3f767b88f311e323aac74c813d0206022c7ee819ea69716440ca934582b64ce6215855aa63752e41e1526b872e2baa915c42b21e912160779285007a49ac035805109093c5e077922a9d533aa47e080d51e2d4c661d582f0a62f0aa4855403d81de00f2988c5d926ad455611191528997109c2654fdda2aa05b264fc6c90bf617e464f4faba42240ca5cfc0fb173d3c5e78b8fdd1f563aa409f9310a62b024405d5313a84611ea21ec47d004a10f4a7250a18aee16427ffc109064607bc386802b09bd3e6e02293ca9e0f10f4050458795a62b344658ace866746942c341cba142072c199447b8cca19d423d4ed986623e6c19641178e121c1c08b4e9f94320cc237dce9f1ffe3fe478386fb1db14b7e7a292df093e2c22988c341018101f6040807ca61f01ec03b855ea61b10ac324807d80fa157a983cc9b08fd4c160b0836ea5cf08d484e42d7844e4a1416b8e8aa5c7199433b828284f309cc13c867ea5c3199433b8280a4ff19a493f4eb78cc65b2a75aceb71d694ade20e84069f9b17c42f98d3481935244a47817c813303240118099283d3e2e36292009ed30e545404b7d872a2df2768cac515de0e4c5494ec79d8e3b4476c83151f153a3e7b78e8f09223da2763ced106260c447634f878d0a4f4421a4eed82925272768cf871da20c5c7e64ebd80464ada75aceed1d6a04fc75e52df9e8a2be2966c5af02f94b2e01295c6a593143c31252bf867e45e2935d5c1239e49aa95ec255256f009c0be49bf8d0e557a08bc117137d0c262fe83089ba30384022813d29ae3742740c0451d014a5601b80e125293a2606f8e88a46348c4744529d999a50ba75bc1431d6d4a6e09e96cf033d48c60719230a45708d4915529588264f2a946c17300593a0602380431d014a160278227010549d627892369c7341ac380929e904f38e4413525d81ba03447554405a29a1012923c0dd01c2397291dc66d0ef53a660708e989ddb05140a1813b1dd939c673890e91d55484ea2580a5010e3a9284ec04b2139392ea4780ba818b1ed43dd87ab0f4a392c0624e59835e13225e3d04b178d392e24f94da9c8f392c7238e589e8b12a42518af29c8f037406b8e469cb339640688e8e9c97036407080d31c953ade0a4813d1d6d039602580e501053a660698eaa9d133d147448e989c0b108470251bd835a06c40414e0581e2484a5f0c34128d51a8e1e1815f1c09182630486a28ffb093c8de82ba859b1ff41664bd58d9250145f08bd4a4630354747522b8c922f94041521581f604aa6c6cd8d0185484ea4794dca42303c426544e58f6e13924b2c9650261483e3df855b09e222ca901c15f295938160d780828fa30d8470247638b7a1f443b18b12a3eb199433a847e8f67122ca3f87b312fd47ce14782630f5947960bc83230e19473e13a95c0a387011c0218e869ea3070c8674f419ea208747a051bf86260e6a8dcd34b017546de33f857d013d46ce113820ca35f0c1c4ca519395960e9454e47eb8626221a17ec38b071a0bf438086730fd50bf689d907705f9462e015959481830a3c06046fb89221bea15bc13f056d45f620784890df5407e8198e77089a407a770cbfb091a122475349af9cfa122c77048b7916e470c4d7517b8d2608ec21986b922f6226c46892b4a2f71ba49ee48598d6221628bbc3650779270e025931f011e270c1ea802c8a07134c281962ca2db03bc51250f7938643da8b3c5f90d3e19fa86cc56b21b2) (q (ReplayFast.packedGroup 6 0x8c488548a7884237ba0ebc21903ad228e34c8a6691171c6c4ae484581ba2112429c6a718611fee39b8a6c8fdf05e452447af8cfa28723b1c7632ce91d3606f80e11f81157611881cc879b1cc431d83cd0ab9184e378966c8c131234819455da82614ba277cfbb1dfa0cfc7db4493916611e63df87d318f5119604587ae88bf40cc7738eb120523f2478f903d01aa45f21c4d0311cea113480e4309903243e43fd42b98cc619ac15c42d784be098c72a426ba7420854180807483eb0e141d7417d845a00f208acac714fa2acc46b8a96807b3b640fa403980721b2401e924b261900e601c817d032200f43648039022a05f40c5924b2572479c33180ef268a0b5c2f581a588d632920bec03d022a0e2401c91e725720e748f4924b256e1b2418481a507a60ea4135817902f909ae01e924b25720454364803906120ea41c491e70cda1d5c39681a50cc619c4339818701424adc16191e9023214c40848c55268a10ac11a91cb0b16117c1788067122213bc30983d5039e13343428bfd08f21194367860909262294451823b0aba1e243f7826b089653b4b578aea88cb11942ae849f159a2c345708a9f05f236122aecacb153a2bf456f839707b513be34283d708f32ff423c86cf114e2144277447989de214c4488479093e2b345868953153d11e65658a9d08e3254c57e44659506127c542445f88560a0c5ee8c548613045401e91e70ce647a401c924b0d920c249a285550bd60f4c8e595171a92184444f4309876a4ae208ac03d23ce1d5c01c866d022a062c0ad83c3070636b208ac03d23ce19b439680390eae04540c683c307061d4462a41158072056c08a8309020e048c1c1c36507850c2608a8196834b06442c78e3b034900e693e803885af03bc215874d046a472c98c82750c2500e622f82d70b1e00e422f82d708f21b24445803d08ca30dc0778bfa85af0c24364803908be0b5c1c1417d8df605f2184c03d257247a444586c90072117c077818908e2155c2aa92ef07620c2411a82f0861309d44e9832d061111c601e86c90072117c16b888b0712062408a92df0b2215947ee445f8aba00e44458115007a1b244df8c970bd6117c23880b9186e301a64bc55d0ab130de8ef829f29e5301e6938d28937f00f4445855d022a1b241e989be8abb00f4364855d111600e41e991e90172545a2aec03d0aba04542f5803923d2222c07786c917f7347405c82f08abb00f401c888b022a17ac95c92df0762065404891cf1d8e0cb455e855d15690e0e01c803d249614c495b932b070518263048a9e89272a1c5478a8509262a224dfc5eb0ab10e0e37d83829117045401e924b0d9230dc1e142d788de0b5a41bc0fd1dd51bee7708c0717f503068b380c08cbf0ea4875460b81b2029a304caa31552124c5504039807a492c01c86c9261915f698283c087a7109c65a4389a62e477c855438396224bcc586411381b603747e1403980720d9401e91e7007205e439692b90cda0f4c18586710ce6492c8f48bfd256e0e743648331065a25b4179870b038e0c0c8688231085619140f58611034a0f5408a83c30586349c65a92e72632156c72380670b7a00b404280a102ca34c475a86850afa044c1c486cf0352229445187d520c620dc5b186090c16197c218842f0706325a305c455014a09741c194ed15d518265418adf206a2b2a2becee1150a0dfc57043d38eae05549c043899e963bc479e88871d810c8e110821d1f0103262be8fa8807300f48f3867325721b2401c80c9034a0c8c1d481930336163c2c68d1d210e4b2c98c934128010c8e364803d23ce00e40d2842301920f0c0b0855b0b1e066a184c8ff11f623cc03288f6834b19c43318d4908fe17747d140c98ce2198c064908724064c1a064c5df0bc64d6201cc7570e5a182401e92b907520c2436491e70cc60694191924b007215542ab858b1d7a0324b1591ca81930b9c17280c880731b2401e92b923d2069419183b528f60ec475a90dd0c120b5c723924b073a4adc1d487570e5a0c240be8039033e1f545b18d1d210e4b7c17882571ce100e61c48e8f00723d141e9849f26bd0c26211924d2c9257743878308802b10c400a43d39ebe391c7aa83d28c1300f495c83230af70ed40cd4323822a2fba16bc5dd098109ce0a181491dad069608a819282fb2bcc54f8ab7137e2b8208ac1b32455044e7fc86fb081a3fd201ec03d0226061408a803d0226061c0ad817d0abe54dc0d2417d822a00f40898187020e056c091817d1c76156c213847c82fb1cb42d585d70aaa11f421e9313111625ac0be41158226056ca5b803d0226061413985ff022600f4083815b024604542fc87090ea63ff2139c03d0226041c0ad812306ca044c01e87570e5a4c449a285d70b5604543bb810702b6048c0bc81870d920b5c03a870b05fe09cc304816506450f4e7468e57108a3d5a191c39d203e2a0c1bf8ade85af05e4083832304621c347ff83d30af6182c86b411582261b2408a92e325c250ec6514115807a4c44089810702b6048c36483650eae1cb49a285550b561ddc083815b024605e46a8809f0af64b2c34f870d2932045413d82d70c4a472a6a8cd511af24e7c4be5311822600f4083815b024605fc8bb51679e32110e7d683411fbd09ce3868385013d045619182312679044e364811308564c4408a807d261e) (ReplayFast.packedGroup 6 0x2c0c58092e795be07ec56552e19f4621fc1d283a3159114a6539852885bb1afc16e936aa59700cc01b8edea58f0d1c7cc52bd937222d289ccf852272397210ac2151f8533866708d9ea4f70a447dd8f97052e3a6a10acfbf1d363ef43d98f28841b085410649518cd625428a6c5bf1f89085631882149ec71f0c0384f4d8a523d3438589ec991b1c643928c8c918b135429385290e6e23127a6c6f10dee14a26f8c48d261132363908c8c8a2b14546f84ec3882e104c7b14405880a45347614b6796b22d9c0b38b569d873d340a281491d8545fe20b84ad22fe49ea95bc5530aa2020a951cc33071d1b1e4dc852a8c3f187c363527b882e1522037c6a100dd49be0b0855aa1f7315c87d89bea09f57e42e441c190e20702681c2472da641dc0c0923899df1c644da4c7d97f234941008c7c99cf33bc2d285a319cd33be67785a71a051ba60b28de08cb308ec219926f0dca1ba48278658a4df10cc8e084c710de1b8c841524d8d2e1b8280ac70f20291b3e16186cea4571adc90b521d8d52485a447c5f1111d32ee65d81fb18a1485e39185a316b9082e125820aa42b274c1c1521182a64e0224bc297092d480e1ef86bf0d360b6437084992281223e17b888ea3f30f5c951478b8f161d828fac7192ced2fa6318808297cf2fa45f381fb1779273e10089cea3d3133cb564923899e248a279d553067613ca8f2c7010ea9439621990e52c59472eb3d8772a35b400c78484f9201141b6217906ca353133c9a148b18e560be445851a5902e0f0a404c6bf05b22022166c2230599462e019926f130144e67c280d11d2544065728395157542fe70c83d723e942b697091e504f540de1e494849feb08bc0f64f4580fe469204ec09d25793a367a28e8c9f473e8c5564cb199623fd280ad18b217d3ff68568f229963209c6584ff5904e3dd23d0c0db04461e8231bc6370c6a020a7d8c1c5195d3dde044808b1c993cde7bb8f368dbb46ac36e86d72a013dde7e58e791dd240247bb8fea8f43098c3d088289eef260497488289ed318cc8804f35884a423a6d4c2a9075d35a607b86df1b511d263a787490e1932c67bd85bf1ee132b60a3811c9943473c13a80232a7d312e087813697271b5c7fa409381de09e40494a2187323da20bac175141a3ff45104b79848e48e226ec2e104d105d67fe8c4b0b72401426e8175032a16e47fe8b610616318439d83651eee40dc7f3814b03461f4c3eb87bf10220d7c10e94971f6242c479a47ef872e2a2a26ecffd0b7205d451085830b0213748d483f10fdd29064188d6882eb3ff40ba8a21966e2c5c8968b2291b3048431e89c883c713dc208854882eb3ff462590151ffa28842dc8c6106ca23640b2957f02ea290450c8075039e078c0398b7906fe2e4c6508cb1227232b280acffd144216e480a4a218b723ff463091ad06ca05c43f78a20a35b3ff46258ffd0b7246a68d4900491b33ff446c8c6119ef0d9467b838291b33ff42dc88d9202b2d84625900491b3318434d82e92da60f0c316836d075e1afc8a388d914e9312e80a8b36981b3034625518da31a4c22654c7550e1e4eb25d1c68b2c992e4e46f88db0e0a1e24ac296af19512de65d18b9316f13566214921091af2b9c59b8a8b11ae2a925b0cb61073235625b0cc17072e2d821f8c36518c10fbe1f883ef0102518a8d4cae7072a2af28d2c077099145f613a817ca2e7034c8b3c313171d409e81c8f1f09f640a279acf35206e3c7489b90269feb1b741748ff4a26f040ca39510baa464b1a880c2e90d3622ac14094f1048a07c287cd0d1169131be637876aa1af1cbc1ee4d8d9b1a2d22868cad907422bb27e0c39715e13b867708b489b1b3f045a34c1181a636325e3cbc7153505a6600816918211de63bc8b1ea09703c498a5035a0ba4d9a126c24d074e45ca747c42108360f520eec1dd00e90aee3498e8e8417082c15d50318dbe0f0a07cc0b501f140b63b5915b0d6a1adc5f1501da43a4e9a7fec5b91ff134866908ab307322a02690c395072e29f25d0c719271e1cfa5c9cba117262a345b78d21099e1c8c2f882f9242d3dce3c496ae86cf0da41b34f6d9eda3ff42e085c320593db67b98f770b7e3db27ffc4bb096a020a7fed0310b8a40da7fccf792072170481e4ff581e2024a7eed433258d395631e8e549f832bb40fd8ad890ff21fc5a54fa39532059c54d4f5f8e32439a5adc31504c22d6a401c0eb10053d5e35e88089eab03c48dc4f4b82b659ba4fbca4d07be27da79ec5af28053bc626891a886f72c9455d89e515110b8e8fc837b047a29ea16ec2dd05c6020a770caed07462aaa763cb290b2e2c3a653c45d0dc10d9e1b38082992313448d69642982b1d844649103208a22fa606c2f905ee30325bbcc9116ee329c4f28c149d83277c5798afb0d16410a747c68b15193a3657f849d161d395e71f87809cab18cca908a749bdf4694a3a4dad855a42aa6c2c33f1dad35fe34291369aa31cd43be4ca58d521a9c5a24c97943a0e9454d42919afe0a341488e96986f022c49d4a35946a4402618c5c3034119e62cb8678980f11d4a584bfb8fa61f543df8b63266604a25eec13d02064a72536c103285d299e566859f15b9292606981a09277038449d4845881e2112135d27b04d510160a18404943b0e7c82549bf8d0a1e12197c5a5065d257609d92149223)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae2fc80110cda17ecac98640805f00bc6ce81a90fb220c42588dbc805f386401b80632796212c2588da28037004433685f90cca17ec3708640802319d41308e1907ae006c33280ab00ce00bc00885e3022e120c5aa4117805e004400d85e301560984026806d0bf2062c87a84f11c0e36246ba923306160c5c14d8dbe8037004408b82d7003605fc055802f04c20144025806d00220b4470c401b815600bc130801b003201b400886fd0cda1c1c0cc90f517be0ee49ff92cc85af02ac70c802f04c20144025806d00220604168d0f51b2e38746ad8e2909e21eca08bc0ab1c320f5c23d8261005e014402680110a9a17646c589ee81570044130818d0cda19dc38485f90156060c0c7838f11fe045c198829b1ad638f46b39161130e24cc4b182f9073e553a08bc0ab216600ba055c02f0cee1c240088183071e02ac13088ff031e42fc0c68e1907ae045c19890791ad6359c4c68933072e33c2130c01105a2057c13080f5084e178c01d8dfd09910b46667801104c203d45bf42619c822dd4008802f128602aa08bc3b7002102ae008818f031a19dc38485f90cca17fc1408753066207cc6908709066235ac85f8e1907ae376c6b68db71a8233c45ad8dec805f3904008818d19c9004616885f90bfe0b5c384801100ea4c0433b8ca324723452008c011005e006c7f082d1287a0b5c71e80111c320f5c6b38991022e266c130898d08f638641eb86750cca11fc02080aa84c30b4471e849d1c5d045e008802f132217ec4d180510a9a388c4c9401185a20b5c017842b1946045c0088e40822f1c24198807502b60baa008c2d105ae38f46518665005e38641eb867504c24fec23f8011271605540588189022d0986168943d06560b5c71e802f0bf617fc2fe84e50aa6056c2c8926514020982272c2d105ae00bc21589c919450cae16882d7005e10ac6518557139102ae0c480aa85af1d4c01742d197de00ba130c043015738646d78e2f1b8635dc6cc8df704421394a38402f805e333a021c04322323722017c32b02b23604720832b005e0644a1d81591c3200dc2fc85fb085238f49038c1d175637a436480ab1baa36cc02382d704c21d7c08280eb2576050470d915305a10b5e0238e19006e013402881411c36454c6c88d3905ae1a3a168cce105a109863af80eb13ad02ae70c80371c0636546c38d411b6e376c6e3841504c2011c347402f865650ec0ac802f1c320f5c2fc85fb0bfe17f44dd81072bbe0c2c1148b6108f650a40c289f7005a02147148dbf1a8e381c6e7844d01552d861958187137738641eb86750cca26ec23f832b287600bca1092e316c2368c6cd8d391b4211341328b8496c326ec195943b25c619dc384838f284238440178e19006e34fc1b28c1d16c2371c6c38db7008e08649e549bb86560644720432b9aaa0cac6d746f580da019c261432b8bf21bd471e8d3f179e06246b98e19006e19dc33285ff05020cac6f4836d183a37546d99199008e35144dd8e1b22a52f3e72086f5005e064c71e846f01e219dc1b2943106d60db4332827d1c9601b453a9330975734fc6cf80db1a712dfe21488168deb355401786f516fe36ac8508189217d2dfe1b28e1907ae19d42fc8665031211fc6b28d6b13ee2dfc5b046f5805e19b433b87090dea0d941d8838f284255a46b78d65179e0b545b046f58dea33cc70886fd284208dca0b8cb3253e30744dc943125022eac6ab46f59a7e368c0718d9e805f333c37a802f02b236061b295de805f00bc0cd8e27085217e42fd92071c7a199425b86f50cee412c13e8365284900be71385f90bf6174c2c78429046e481c25f92bb29f200bc6c0881713df38642fc89ef07be28a237ac6fd0dea1d54713937302b217e42fd8429046e481c25f8a31257600bc9bf91c50ba6065a8e2d1c51b02242a9bfc2371c7a50ec0ac86770cca09f49bf53738dfa1bd43aa836526e54dfe07885f90bf610a490384b71c954dce71394310cee1c243328e3d071e359413e8d209c37386c70c4e278dfa1bd43aa8ce51c4e061c2f74e279c4e33942de83650cee1c241c7943b25c6434c0a08d2126e54dd670c80370f264f2c5b18da31b22533469c53739c320f5c6d08cf11a8253546ca4e2799ca06442f74d9d9b3608646ce4d879b42052c7014d659c32380c2738d6c9aaf35cc70c8037279635925d5ce191b662eaa0a0cd870281010e02480431aad384670c8413082a389a6b9cd73289935be70c8e1109ce35ba672ce1907ae3392828c23100e9369634890509af7444c57a41419b4a05046bd4dbd9b9a08646de4db3843e086c6d9535f96224d7c56653718ab205d269dc66d0cca34ea3a2c06d00d61d1269dcd3b0dc14c4e35e9312a6db404c2e29016a5bf3a3496f4b718daa2dc29b4c2ed1ffd4d9e19f8f1ea6c704fc0a48ef4a49b1af4926535f95c207ec5894ca78d32329c33f535985de18da4afcad912be2bb29a2c14926894d5e07982f0a6a73adc13d927f0ff207c204dc09b0cfd4d3e56d8539159d4d1609f814d1de54d0e9a1871f0e4a2d2a9a1cadb0e322b727fecffd1e6527c67d089f11e194cce03f808106dd4cc623784c0a62b11bca0e5313a6da1b8270dc40d082a386a988c6bb0c8d4b7e96f8b32a61b1af42db530795022a5453f81fb152548ee99885b290af09ec42b8280935b1cd491d89aca5d3) (ReplayFast.packedGroup 6 0x1a1e56c9121155517fe9bc8819073a2e6c1c6838b181e19cc12983070cee2a7c3fd83a518c9127e2c7849f0d0e17fc57f8c7115e517fe26886e910a6363456c90d10e4a0be464a908d0b260e5491085ff1585214e63891db119241142538acc8dd32bb46388ae08d9f10c41ef88fd2282164c24c92208d0f163c581849f15e22b7443f82f909a21a1c2c99221093217fc56383950ece2344467883b252e54245a283df0c522cfa343c4d105f226844ef886d072a4a5c56392af168917fe71c8383024200ea2fecb890eb9127e2c7849f0bfe17f43438aff0d9e164c910934309321a143478c568d9f2ea489d81651afd1a1e3438ad9168e4b542c985a3163a1b3c48f8aaa8d0f1a1c168859324424d0c24c91db0d1f1aa446888c9110a411436888190586402a2fed2ad184a13442fe82d124b62d1a2fec5a50bfa247c56645ff8b1e2c0c24f85ff0b1e1a3c5a484310d0e499c2c992210932214c8ed894b0e6e23440b28f4d10762eec88446cfa27649241d387010e1648341de468f89a22d2c3478ac72686476c71b96c68bff163c5818b490b16127c60485ff0e6e05e417f896b13da1334374449f8b16163c4f4849f0d9e2f5c3638c25a3262bfc5278aca97af1b3c6538ba90b462bd25d4d19309a22ea456c8bd7184a1c9417a86b723952ea68c989738d52383a367c6cf0d8e25cc2d28b0f12e6169456685a5190a2a7a4b9c4d105a22b644b98ac28e8b0e945ae46cf994e1b3c5d485a3159e2a8458e8745149d2ea626882d115b225ce39282f50caa41545ae46cf98022b0c90e8ab8893f163c581858f13d23314363897316922b1c1238731093e164c9108b8b2296106c65a8cab098a01e49a98c9326f1127e47e89a110de2214436868709a22ea424f883515ba2cfc05192f10c521b3a5d4cc6919f24bc43148cfc92e7163c4f48cc50d8e1cc45d48ac71996488465e836d2296106c65a8aaf169210c44b98a95058a08ec830839911a2376444d4ccb8b26268443888d320c22a52363c73122764924134816f0e160cac16d82df24120db43634cc58b1e2c0c2c58c09a9ea499a367cc091a6a1ab434f86cf0501329e924826906560db46534cbdaa2e0f0a659c39913bd27a62c589e91c720e0c0908ca7807616ec9104ca3a392399264ac4d10caa2d725d4c6870d2a2ea263ecadf1596059c5804c558b4a2bca5fbc5a515091e762f986b30f392f665e2872517362f645ae8bf698972c442d08b1e88a320ec2284b9198ce32741f18b9098470ba41e142b5865e2c1a157d1d7056a0aba60ec10d2332482487148539606214c5a24bf98762415a369c6bb12ad004600886d296e300445b84bdf8022329a04dc011013514560088514979f004490840938022024a3a4c0110e911b7600886dc972700445c94279802209e25d5c0111ea92e1600891b696ff004487b4b75802246e23fec0110ff90abe00882ae854f00441534b6780223152427c011109d118e008846296c3004468c48038022200a163c011058d2d6e0088da6934b00444d2409f8022027a5aac0111995280600890b493ef0044b3149ef802233124ebc0112acd0ace00882b293770044a7f496b802225aa4d1c01128e9266e008933e864f0044193432180220c824c9c01127e9253e008894e932300449c4498d80224dea48ac0111229042600881088a2300442884987802242da4aac0111ec119fe008867e8e1b004438646cb86c20d8c51846a79af62c1232cc6930cb115062208b2a86a70d4c611433b90ea1a14353961925b24bccaa992cf0436011c2a086cb067625524b1cacd05ea2ada279c4f3161d25560718de292672d1c6248b1c89e72c345888b0509e62b32496cb1515a22c9c59484f316551c1e3838a9c90972b8c0fd8ace8e8b0e94567447b88f62d221c8c32b07211c26120823b15011c1e55190f315411bf61ca89668dcb2d2c347c5371641111e64c82e9048e4a8c1e142c995a20e9455141d38d223f346928d2318762e745fc8c7d03a60b248ce86b304763dfc22391168cef2b3c1d28aa089e7315c46788750d4e13cc96c4675965633bc59641ff83fe186a336d0ab0ccb00440748dee8bff21fc56e8b450bfe4ab41008aae8bff2d2c96c8b448bfb193456681fb162117ee39191e88bf31aa49f3876d0e462b3a281cac716960d4c56e44e59602127c588448395de0e8456d447b9606127c589432b8df24792175cf7d1e910b5e625895484171b0c105427184e23ec2168d13d229210c43728cff0ad1098676a9592828300c43474117829623b2055cf1303e500fe2c7803e805f088c82d401b8b42140a008ce4100221d140178e3d005e006c0c68b75076e49041da90791ace1c2419880110bf217ec32082e102d2385a00dc02f003600446a9942118c1010e07b8427142d00be021818d005d01660a2918a80872dd433280110cda19dc38485f90bf619043708d3b192a0cc4118827d1ace00bc0c78cbd16cd006e00d8e3d00361784017c011005e004466a402f9a760f0a00dc01b0022354c00d86650cda00442fc85fb26d6190200dc1b3015633940c3801b0022346c20f80430bf617e433686412b2634546ee86c91c2216f45dd805902824dd46ce8d3f1c320f5c9ba802f0352341c3ea821916c634f46c9892d1b9902ae0c88b75003602ac2fc85ff26021c2419a8d211c15)) (q (ReplayFast.packedGroup 6 0x1de41bd871d0e56499c62e437b89a229543ae40ab804e02ac4a742d7847210dc0df82d70ba6451438084bd0d96251432c833085d71a6c4c342d785d606fc21b85ed0b2608e4911858b0b1e28bc1bd86e70cf64c7484982d7093e18d2373ca2f0b26488c2c5858f0e021dd469683bf06c60bbc17086370dce18d615d86350e0d1b9e97790c7030e09c419a463598fa1de43848431134221c43ce8b4323f62ce21bdc1bf086e0bac2f6858b06f64c742a0449fa49a0ec431a8c7514210dee51785932446162c2c78775077e0b843cd8707164e2c1c57b8b1515a22a2435c823b11ce17cc83642eb886e236411cc437037e0bac911858b0b1e0dec24f84990ba64fbc92591e1047207f662587790b4207f211cc4d118fa3e8c21886911342277c41a88711a42028c91c82390f3a1b4e56b92ff1685127e9119221145e164c228849f1a423b02228c6970c4e451c2288acb156232cc53f44518d2e13443838451156a41d457e44519342277c437886d1a42224442883a92816254c93c9595168647e458d437b8b16163c1bd85d327de15021bdd223244228bc2c9845106f5127e1d4916b077e0ef417693330c8d0dee1bd8af688a31a5c313914715a21c1c58a8abb164e133c83a42eb886e06fc2c5858f2806174c3199195073a500c2c98d37213228bc15d82eb103234844ef42eb981a2ddcaa7884683a71c9435b8744837f06fc56e858f037e2c0c175843703a606fc43f8b4b08a2127c363c4bd0d9625b44a2865982422722228c4dd09a2114417496d316f21b1c1e18627073a06241a7920505e62abca9c8b4488a32c4c38f8a950d2210c42688aaf158e140c35c823b05ea0e648308c3d2772410c4688e010b26114224fc7fb24410bae2c58b2d037f074c2c584370b1e06fc26e82eb1a062de4363839d0312189c9028c8d05e6159c57b8ad1123e2a8a175c58f086e13743ad858b05d6134424f839d1736464c1df83bd24b6252c177859302ca17b425e8b931e16064a24fc4dd09a2120c38c925b098e159c62a8bf7153e1bac2188da48907134458886b50b4a131c5ec87250cb22dca175c58b0592163c2c5827d8f362cac38c875d119241148fa8d5f0ed906fe21b81d305d606fc17483c3069e5b4c1ce858f093e120a0dfc69b05d21afc12181bf12ae27d413e449f8dce3584268849f17ce32ec633869105f2004ca9c8c2b0da633ea24fc4d1086659f4263886f0dc61c945e2849f18b91b9e2688d610dce3272241c58b0a810bae0e9858b0a820bac241966726bd0bae268880905d64d7a404c4d110121c64263935e90132e44373cde5189d0bae2d284c724b61b9c392954f16e5074e21b858b0b1e074c17589e88d9f1b3c40449e999ee27a4b6983af17ae20224f4cb2d0c662ddc42383e315a1211e5c18a8d0dfa2d7a175c4370b1e0bac5eb85ec8d9f275c8d5917485d710dc17581d30b1e174c319880905c218b4423900b0b261b3c5658a8307c62b7a367c6cf13d21c943908c8893d3277c3678b5d151a1abc93548478c662c0c3678b3e85d7074c21b83af108e0bac2f648478b1e0ebcb6991770c5a164c42384d124ce464c5c0484799ea13444ef89e917b51e6e34986911705074e21b858b0b1e2f5c4ff862d09ba2ea4b7b88d90c661b1c3cd93af073a2d4457b859303a61adc5ce88df108e1dcc3928c78973b1c144488c0883a730ec0e9839917392d465e98bf316a227945d94c099812437c63b89531a3d236671c88d90705302686f8bf297af12fc25e910523492ea621b858b0b1e164c26885bb254e1e6c1ce9267153a27a45c0cafd0e42211c26388dd18a24bc460f49e998be337c83a8c26907332bc03a479b877e0ef4177836d14e91b1e5bc8189088d0d66120835889e717cc3cd449f8d2234aa21bc4f3086e162c594443789e6127c2c5858f0d0a20e458a8ad10d8e150421b892c8d8f133c952909915762a8c0098ae5075245ac83a8b2689e7127c36384f310a72b645a388531317059c57648538b1e0ea4875859324ce2bfa279c49f0b1e13cc41cc5ad0e6a492c2f68b8b0ad7452c20d94f7233e59aa279c6c7093e163c2b58c7d0ef220e486584f29073597493346e982ce2ac22b5c3a925de43ac0b28593244a15aa363c49f0b1e4a9437486c719722b64268883915fe2c3c58e8aed158616841ca92a090730ea4977916b02ca15bc5618b4125e221b2374c72d0b5a492c2f6898b171604c48a5802929ed1b1e342849f21324a942c786e90d8e206656f8acb156a004c54e46c7a1324a94396858f07524bbc9ff916b21d60efc1de940b02ca05bc0b986730ce2164c2e98bf9005a0bcc385935b07aa4eb4363856b10da21c446988192c662bf240ccb8120c23082374c49f254a1cb43ab858b0b1e1fec2f691e7257212641d49105103220e441d882d11a21d9c6908eb72a3e32ac0e7863925d61ba240cc6630d4a542405183d707be3adc80a8d211632337458547fb8b26499a374ce1515d11b1e387869f0eaa18e41b6881713a602d407c9255050119d60b7928c893f127c2c58b290dd2127c2c5858f0cea2bdc57291db11924114347c4a715a119d63748685093e162c3638c570cea2cac2c987190bda126434746c795a2293c16486c7194d1ba624f858b165917fe89686912226252c8ed816511a2233c464913b110a21d482293430bfe) (q (ReplayFast.packedGroup 6 0xf6c1cb8167152516be0b38b4288870eac33f837f073a110c2c985af05f21ddcaa382e28eef0e5c5488a8513522a222b5c7ef0eed110e1d5905d281e349c1bf867f07620ea41da87570586492c8a1909f0ad61fc4690817916b61fbc8b69125190e170c22147f18eee1e7680090090b863d6a2b5cc610ac615aa3cdce9706823a0a3bbcaa507b62cc23a2d0871a3a1d5c215855b02b60cb45b087091a4d19461ca888e8ad71cd43bb86c10d7a15ac658437f8cfe0eac1ce837f05862a64568865105d2141c56c4651953229fc1cb86930ca22b322c3c39714fd0dfe33f86eb07560ed41ce858724961e6c396940323ce2b643a2879d0072154c2a8969b12ee135460e89d3281e059429781890c424ac41bf8e8d14fe0e5c800437f86fe2dba3cdc5870dd60ed43cd87f12d2e343456947f195a60a0c0fe80390bd62b6407b84b7097a0ba44e4815b13b515ae7a2856a8f37161c1da879b0fe25a5c56c90fb15991fc62de85588f3716f4a088cb08b0f16ac2d7879b0b0e2b623cec2c3254a504456991b5072a43f43568bac8f370eac33f86eb07620e7417482ef05da1e6c319870905762a64aaf8ab08f3716ac569867f0b560ba42d78a7f269e0e5c2ac90028e8b1b342d582828cff0ea433f8ac88e1318cc3844713997a17ba366c54d007119fe366867e8dcf492c36092c88d9b1b3437583b105d20bbc17686330dce1c269528ed902b629d2373c2e90dd61b3431991cd07520ec4316909f05da0bbc38986e717761c22373c2ef0d9a1bac1d88a750e5a1d541da8d430d9a0ea41da83ab0c5a2bac17486bd0eae0e7409287451e7a2acc17a880b0dce2f323a2d12b026e064c0ca80270042570412a898c8e274adc93e870995022ba45598d210e251c1e39986bd0eae18941ee862f0802403c5b846cd87522bbc3668aeb0e6619fc17682ef05d21af41d883ab0e0e11a431286271372048476c4707956634843f846cd8cfe0ba41d883ab07520ed454d87090e0d19fe1d583a90d990a0e05585e8848b0b9c360924b0eae10a4a9e87452a9200ac01181e1048a19fc14180b923611d1617386c124961d5c8578cb50b5a07f485c923704f22d8440046cd95da1a143669259114911a611384688d9b0b0c54d86850d5a1b3238accb118c1027617486c124961d5c04e86270db61c545c246eb875223fc1d883ab076a23ec47982410dd61c1e39482010d6643c433346eb97ca2472373d4030b262ee45a782f50e520e6432746a7a1da2074969468187ea22b233bc0ab0bcd199e1de83c3073a422232cc04d1d7d18d62198ef08bff0f0c31c88168bfb206c118818b04f517e601c92a4892f1c9c24b42c78e620b1a2bec8bb2ab513ce126914723562d5204dd255013513763598201073a0b0c8d0449f94622724370449787f217cc2698433115e522c9dc883f092e422a241c5f30e4e46a43c84469a7423a2a22dc2911f7511466738b4887971aac44a437b88d2116c33f428589f613e47ec42818a96153c4e4427d83fa02ac2a7854b0bba03e44e4895104fa0ca41e194bd046e0bfcb1480832b1e48ba13ec58b0bba13748a3868110fe4d7c888854083fb02ac2e880f903e209f403e865f24d2162c1e581fd050a0a041bd8a4f0bfe464a0fec1fd16590f2e95683a726950dee1648a4e850b24cc594427d83e202ac07c858b0ef209f443f912d0a8109f62c585d1249600e4429892c83e302ac07c858b03e201f41bd828524d24c6c17483cb260a0ef41ce827d08a2312435343cb85d20bfc1e5818702b64de41c59359076220e2228cb9b09062caa1e5d4b912d90a162e893ef165a49a40fec2b5050907c607c80ab0ba217742c583cb093e01f4987887f0a821af48a2924b0efe28bc38081f1076207f493486350c6e11440ad8330893f478443f43cb8ed203e41e592e10156162c93487791f4615049158c7c879702ac07c807d05c210aca5c86a286f70b8495683a70af909a634093d883e310ac98940f9865e10dc2a6858b04d21a1401c80f90aae1554298837b0796163c0f88b2d16062c8455784d108621cac35685f9158e0bd46688b3f17de274c54a823b09e6127a2fcc1f1155e45dc90a836505fe0e0ca73839d152a01d41618187047608b4ab69681093d0f2e1bd8269065e10dc2a6803915b90dee19784370a9a162c13485570aaa0a043928c57149e23241ce83a5208a0efc8a489e31546168c33b42698b160cbc21b85d101f24f342ab85550a9a2b640f8858f16922c741348b2915fe074c55542698b462ca20f8c9e304d103e62c5832f086e15342e8853101f2492c01c8ad91a262ca458e8b0f00362d0207cc58b0b1e0cbc21b85570aaa15342ee853101f22e240f8837b16062a5456e8af116420e5c1e582f90e561d9466888cf167e4a5c24fc62916890dee2fe88c9208a17e414083a115c644b4572428195a244b456741f1865e2d241978ad9086e17742aa85570b1603e457683e3152103e607c89d3187103e64f18c2f0486205c07c89e3242a30bc3a5875106d6039413d82810cce1a7c5b381f11d7a064a16bcbc720822bc200dc3f900350ad6a7a82d705690cbe05585570aaa27245f742d7a9ea0cbc2d18b04850b499c58140ab847210dc0df82d722d6492c2e985930e66163c0bc86270c5a488c3ab858b145e0ea41d582bb01560a1485482f30a82) (ReplayFast.packedGroup 6 0x141e91b8fbe89cb483c3e94483805654a2240c1610ba21d4caa040059d9e379c06c81a90faa00146878b630f6e3e0ca248007014e1114990447f81b2034c732847da6563a6a22ec5d30842200a221c13d02863bf4202cbbb1d9d0d160c48fc8850b424479a832283c34974738925d242502a61428f00807f018401f940b1412101405440b3a14e3b92054c03f0046091c9bc81ad0d4202cc4aa80b914120184054940b226607841da819b08c211741ce9157113e070c1a283a90ec6110c5918b3712e6342c5994443a8ba209a1a2d133076a02e40d69209088a095c8e18ec51cba3d9c7a18f711ea6104c10e81450689078601f80b30046091c9bc81ad0d42255403080a9281644cc05c81e108ba15ea0f0c03f00c202a4a059133017215ec0f086a1007e4de4011913322ae091c44f81c31d02282405981ad12aa0184054940b0172111412b818308c2391c2218eb5075216dc3b18f6f1cb63d947a0841310d1110e01f9133048e227c0e38bf883c300fc1239133113e071c5fc8a09007e0184054819d1d6a0784a054405875216da0f0c0b9088a067412b83a90b6e1d8c22140a9a6f244cc123889f03c202e40d681870246519403f847d16f2503a030c03f0046091c9bc81ad0d4202cc4aa913322ae227c0e181e1037208b405c844504ae16f42c781b32b6e434c091815928ca3f8403f813908fa12dcaf486450e76435c30a84f1080a018406c8fdc80c33d3c05480611d223bcc79f94db06820874b1087a280c31524030805d082a02b479d8eef0f460d04b1040a990ca217c3f68b63015a02a402d8e87177e39fa202c73b1cc6399c15b8e50868b497443440b3848e227c01f81e1005602e435086710166163cae640b3807e4de4a058247113e071c01580b901664d0495840b3a266091c50480b9088a06b412b80f70dae2fe41d483b50b6e0d147a28c9b215e061c09884050a4e0ad4221403fa26602e40d68247264a1ebc01f80b302e600b41f286a1282211fa221cf7b221639e2059d133035a0b5468580b9048e4c9401f8b7f20ee0ed40c981231e8a4ac41f2802d215602ca0d6c30702de481201fc7af0ff2091c44f9133045a02e401f858f035a35240cb83e50ce9107e3928e1287bb2b6c1008aac86ff1744055432f8dbe17ba186c63d061a18fc8de830d0a9a0dfc19785ee86ff0c341718bd6861b18cc2a682e30cb224bc2c98901121e23f448b42e393560b8c25b86990aae0c3438880b71ca90c36171863f061a02dc498430d861a0b8c31f863d0aae03942a684b70b76240c02886fa869b181c479430d8e5a1af433d807d13310b8e319858f09010a6602e81a084f30dd45d34245811605aa065c6c30c410276215881b010501f6161839d076a0eac1d886eb0cfe0dfc17c807d05d20b9c172809d0e5a091495b8755254a1c3c13c829928221a140658395002646d455242998b5a0a0a13ccaab15862cec1208395234509161ce83ab07621bac33f837f00fa027439682e505ce0ba417c8245161e2aac58e872b099e09e4498961d072a2b0c234848316821b041ee874484f31cb43aa92a50e1e2b0c3288b3a848b027401c92a5073a0eac33f837f05861a1406583952abe3012065c507152d027603e837f0cfe0eac1d4839d013a3e8c17482c303e2032c2d78733048a07dc373803902ce2d1a122d24b1f461ae412082c305321fcc8879063113a05940b38b47007225dc2d685412c863182065c6b904820be42f9872904020a643fa87f321de418c473889d0ef205944bb87810a81027633f83ab07523e8c120837f05860e7404e85af0e52032a04ec3ab07523e8c1bf867f07620b0c1ce809d03ee11a40f886b90d4e09e204ec3ab0e661b041ce83b507521bac33f837f00fa02747d182e505ce0ba41d88625083e26e4325924b03e21ae4122851f02c6417c090827982ce2b12122c69f0d820ba43ab9237217249b413c847f02ce2d1c56284e5072a3e1a0f8c1671621027617282e9058602742d786d9048902767d1824105f21ca4359820105321fd43f9880721de443c1a6861d024a0fcc04e83f90ef21cd418685270a5615042c984cd23810276587960f162101f61d5951705c601f463084430ab20eac1d4837f0cfe0ec41da91b5026a11a404e413582ce3b4204ec67f06fe0b8c1ce82c307560ea47d184430ef21cac12080cb0b5e1c1c04e40cb8d660804af2409d85c601f463084430ab222a41d583a906fe19fc1d883b51a4e417409a809d236a425c9a280cb1e2e39cc1cb916d205e2a44254910a819711a4690409d8756545a03ec2e3088615ac06586eb07560b8c221856b261e01f417883b5075207c47d1837f0cfe0ec4537819512ea05943ba85ab013a294c2d7456b8dd60eac1da80ab2a2e17ba171c44306fe19fc37583b107560ed41ce82e30ad602ac389456b8aae00e42aa89c9163a2a441cb961c85c7110c1bf867f0dd60ec41d583a9076a0e742b58d1d210e0b8c98c456b8e5a32f43aa92a50e1e34848da8d8285c70be417782ed0c661c2469082e3103e23548ce954f1519110e1bf867f0dd60ec41d583a9076a0b0c1ce844305de0bb49dd96972446164c3bb8709256e34843168cbd236a15aa3bbc54105f2059c2688b1115264704439881f072e0b8a221c37f0cfe1bac1d583a9076a0b0c22185ad24960a0c2a68fa30b5e)))) (q (q (ReplayFast.packedGroup 6 0x54c7db89810f761e947e181132956195ca1f8fbd088a4c8445b41539f9200147a3815f02223bf40a98183031e3ca47dc8e6501121d4cb3785631f7a109c7e190a529564cb413c4215800a3d1c0af8083042e044477e81530276158c39d88171f6e0c4ca638e60800b460c7e483451dfa00147e282151e52061c767816105623f0c1428e6501b2110c0a9844f0b86068421584e4889f460c7e480051f8a12047e542b1842a3ca40028fc50562517477e42b1889e00147e282151e523f240c38ecf084e0a1473280d902a6049463d87d30faa13943df8b6300ee0584a2394db014e3edc2778e9b010a0d0406382b11f2d113e10a8f29089e54b474d444f850a399410a8f29000a3f142218087089e3bf4a44810d266e3f2c7df84911821113e1428e65088a00147e282151e523f240c38ecf01b2110c0a980fb22de13c494e42859f92181c10ac165000a3f140a9828508fe058422785590ac613c49958214889f11fc00287531f890d160028fc51bd60d14227447f850a3f240c88ecf1f6e11fc8b38fb8850b00147e281531cca12c40ad8bbb1dfa1404142855a8a0300142158fc4896305940ce8192889f00147e2815502a631842b192f5084e4d421a2c1550ea22d6a142c103088613c409487bf089d045e2138802800b3f242588ecf068a3ca48c18117000a11fc7dc819d02a637ac2808b35034e139c0c9830b062e3ef47c1828508ea0fbc7e1870f0a0e213c77e4501868a12c40ce85c51f86140414281928a0312c46824345868a460c258819d033615ac2808fc28ad712c476781530b8a139c7de920b0ad63bf2280c0050aee12c429881531a1e119c2c844b18a0212c479445019f92045c23f8fb9088606740a985af166a064473283830a0116be0ce81910b5e0f0c7328bbb064a3bf445b810328821e8c2998f628b5f0644732847f1f72110c280c165033a067c3ea8b632882095c45b83c31fea4de469044b1830e3f22227c7d30215045e0a98a5a800b00142788fcb09f23bf4a4b84f71f7e1704298819d022e39942808f2916da0f0a08bcfcb000a13c427b8fbf09f23bf4a4b85311a1e301c7e440059f9617040a980051f7e104423f8116800b14c47e585c102a63f242218299089e3bf45dd84b11e5206247328fb9241600147db44b18a62054c2218299089e3bf45dd85011cca343c25894b08a03110ca6a84452962343a227c44f0a010a663e487bf10ce1f4c14c91508af73334459450191663b3a20ec13d261508562138423083a0852258c4750322343a142c153220d0446258847d02223f0c1428fb70a023ca47dc90a506ea0ecc0888fc301ea11f47678151009a020c1b0822f02623e0c087831707162aca142c47d02223f0c1428501884e108468742859e520a143da882f02223f0c07a8151009a054c6f580830a023ef42bd8d1d09e2145c2898fbf1f9625fc24888031d3515ee280847d1a1d14060a881111f863f24233919f07d111263988755208e22d2142c47d1d9e26047dc4111822211f4767819d11063edc7dc84b11e52260497d84490a263f1428f8fbf082205147e48049009a0544098802900423a7c3dd87a5035e063c73280dd011202948c594ab04ae0a147de44499f96013423e811102a23b3c0ce88831f6e3ee42588f29130204c401480211d3e4bec27887bb0f4a1ed4417831302a62af42df8fc91f8a063c28b8e651f7e195c24494d9088a1122088c3bb1f763ee42588f2902a2054c6f5813125f6043c088838b0a021c344d6884f0a3201cc8a68fca8a03054409880271f760dd423e8ecf02f214047c18317156514060bc822f23361c3c1b744fd852e2a6a258c1831f9111f60c68fc8889357747de44058a1a0c82122c0d3231a29220d1c429211d054e7e4857b02a63ca40ce81a31dfa466402681550155054e22185bd048a50d4732847d088616f412294351cca163c2c581911d9e101405a8fb9033a068c77e804d01a6069c18983171f6e3e0c0a9822f01064f542a580aa880b39945448a83263e476c9338e9b11a2112441d86a4848b068c77e84050b1e095c25884430b7a09140d344b181b2034c732931f1d35091607e825703421f4c3e584b11cca4c7c7dc8e9b07260912258c11902ca0674aff4449828630da0d1c1b31f9211247e185dd1f8a174c7e584f91e8e16f40d1844f830e06446518f28889311247e481911cca11240d98f4701c204f47e485bd03421f4c3ea87bf16c612c4a5580a71f7a1114a588fbf09fa3f2c3a1844e89fb3f240c385d11e5244dc7e244b19f920224227c1871e5111260d98f4701c23f2409e85bd1bce3b3c07d84fd1cca06843e987d50fb21eac3df8b630f6e20c4a179447126e133c39582f51e1e1f7444c88a5109a112474d804b015614c42748413089a512c3ed84b10d125802224d4db2146527c0438449089e420c05244fd9d9e06cc7a380e11f9216f46f3861d1f8a17447e586252aae069c3e994a50e8651843d584fd0a023efc17a841d0fba21342748dd1042e0d447db816101ca16ba312c6071f9118760d98f471f9216f4283860783123ca2283c53101c2529427884fb0a0e343a2d7cdf11d35068e0d18a351d9d15ee0d98f468ad7052c73280d903421f5c4308d7d1f7e49d40a58e6501b206843eb88611afa3efc3ea8b630fa61efc5fd8071088a001c81b88b70149) (ReplayFast.packedGroup 6 0x2344464883b1086411483d8e7b225e1dac3d682950dc65b62142cbbb033108661208496842b0e5c5ab406fa6ba5ac421080b926aa503c4ac806e83db1b141d58c7e83c310dc2f341d98a624f1438c837127b21a4497341d3a6da3d720ddc2ff0995005600a8ae718c2019484c8b3715a606ec1f18a8a837731840329099002a01cc5698b3725162be45278b330b6218cc4eb8b2f085a480a032c1d3154a318400a8ae715a606ec55e80652abe2ccc3458633165d06ee00a8ae70376076456982f900fa31840e98913254a0d941c1842b0d46206c118818b2a9e09ec54541d9837631840e98aa5002a2b9c489919516661a14aaf8abd254a0d948bb89430775074e552801515ce0e7c56941bb802a2b9c5528b37074606ec82f8abc837731841b28b37154a005446b81bb16660ba44a341bb802a2b9c1d18a4f15a500560f08b37002a07645994015966e244c00a81bb15f2074c3b388c9208a44ec5698aa50e4a0e9435b87730b2629acb3a41d38376005459b8c611226074c5458b7905d202d468485ff088d074e630913b154a1adc56983a515f2244c1cc823b157a4a4ca738a5f162e18b490b8b31164628340c684dd070506ee59b80150d324de448987af16aa2a945048b2309a207b4569401582ee2c8c0b281bb002a2be46858a8b2cea436200ac691002906ee6308b3702ee2c8c268821515f206ec43681d3157a2b4c31692f11661074e0dd886d10a2318459b817716461344a738365255a2b4c08c817f02420f0c55281d309d60bbc17685930b2a14c495e421582ee2c8c6858a8b07322af49568ad3154a07b639283a5098e2c220f0cc610752344495c916b25da2af42c98b3102ee2c2456982f50be61ca45f88b2283b31da45698b370e4a293c62b83a511922a94822915f2cea45220ddc16502ee56c45914153821a49ca089c303066102b62f785eb0a2252e200ec105026654ec20240199d420064749801d031e3ac200ec0191d2600740c68eb0803b39340278e97009a3a0c73e81531d2a044c00e8611053500760268e83009e3a5c73e81531d2a006474982151d3a007400f806b00da0c2c49b87bb0f4a07640f783eb04ae111405680db0375076673e804d1d06013c74b81530c223a520ddc3b70009054e1328ba482273a9400c8e93042a3a7403684e71d623ab43a994c480330144753804f1d2e0074035819d003206ec74a81ed0536095c30081d91c9a3e145bd8e7d0336184475283c70226086c3d48005088a113475581531ad21774756411380a23a9c752840d04ae0134741813d042a3a743068869089a044c75541d9803206ec74a806b003a07b40278e97017209d4002821b01be0a140268e83027a0144753860d00660764752840d22a5076600f806d07d106ee00c804d1d0604f40288ea7009e3a5c034806b006a08640dd8ea503b22dec73e8ba50222095c3dd8e05126a3aaa0ecc04f1d2e00640268e831c9a09945d282848377013c74b8219006a0134741813d00a23a9c306840d037639347c282650f262e945b18e7d1d6251040c38e84837706ec73e801916f506ee0278e97043200d40268e83027a0144753806900ce01ac0368ba50222095c3dd8e4b126a07647554019809e3a5c0268e8300d2019c035806d056239f40dd8f8501be3a6400280191d2a2e9412b81d91c95006600c91cf03b311bc75841bb8616013474182b11cfa24dc3dd882b0f4a1edc019813d042a3a740288ea700d2019c00f806b00da18340dd8e95063e07643c993411d4a0f1c0f08601258a0f8408984451d56392c2268e4c83c3013c74b821b000a085474e801d00d607bc98082571c9a07840a9953d0ea63ab20ecc0511d4e007c206834483770c2c0268e83056239f449b87bb0fc600cc09e80511d4e013c74b806900d6183410c81bb20ca076449a87991c9a1804755840d2a3a3a92158c30b009a3a0c09e82151d3a0144753804f1d2e007c03683251d2a0ac42218e4d04ca41944c787e1081a1e8c75294c90159110e0c88eb08563037c002804d042a3a740278e971d060ec47518279868e23ea10ac04f009a3a0c3cd82b1088609e410a8e7c84f3110c158804f009a1e6c74b821d1d0604fc13c818b030a3a4c7428bff14d9110e1a7801d00d60c2c2218e9503da113c13a8ea1062639f423ec18b0785113e13c8e7d06263a8213cce4d0562013c026879b1d0604fc2278e9302fe3a847428f77020604ac3e08b630f9a20a413c8005076a3a8a227c2b1009e01343cd8e831f0a4a6a221c3111d410ac60268e8300a23a9c034806d09e213ec27f8ead1d66430c0268e8300a23a9c27d8ead09e2013c3cd8e97043a04fc034806d0562204c2af873b06b90d169a08ea4856301447538eab081e013c026879b11ca3a0c27f8eb309f63ab474b821d027e183449a87991d2617644e084a513650a165bd8e7c842b3e7c4ae415384323a542738ea51d62119c990411389ce3ab475881610ea61774aa04111862e24da002c0051e8e044477e81131f8a085427d8fbf09e2054c91b8d0e842b054c76780051e8e044477e88b30f823f243db87cd0306063c7948fb91cca02244c08279214a3eda0a9c00508fa3d1a089c1531f6e3f240028f4702223bf40c68ecf1f720c4c4438f97009e044c07a84270429044e7e480051e8e063c73281831e5202240c68ecf1f72)) (q (ReplayFast.packedGroup 6 0x4f3c46f404d9df63ea427d8fae803f007c1f04019803e013c00c801505b201a4026804f002a006402880c1059e1264521915b11c21e34839404d80d2013c39190110029006600c801480831a0c2fb4019803e013c3b48bf5003216742dc83ea8033014406082cf003e013c24c80670082012c026806d11d228ac35787210986281c2c6859f0032456c92283030b963c7c46f853f0a76034c448929b03fe454a028c051009e1da400f85b880a3318402780690b3a0142034c01f1215014600f8c6107c601a406085612075007e0ec80c10526013400f80510a4e1774486804e83b30a4c026801f00a2149ca95804f2c1a23fc0ec892485270144026801f0a4e01a40368405002a0304033806d0992013c14983b910f221dc887904522b60fb435d847687db290c45f8a1487730304027829300a2013400f85270a623fba149c599121d007e060806700da110c26484430526111c02787690b6e05942c9804f003e01b40bb88ff077242ec82c88ef072a0ba405c96b104f623dc0f583ec8773013c1ce83a307710a4e2218292888f110c027876905264b0c2db44438b52240c487804f0182444c48084b718e224821f5c051009a40ec5e0902a87c338ac0274303a0fa1daa16cc59d0b32288a167c06700da0b3a121c24305b21afc8b042cf8c5a132212cc1852d85013e12c804f07d50b067ce83411f9d01ae2c58302809f01ac84c8be5088e01440278903123a23ec479890b04024252035c1b317ca0304034801f00d601b416084b7059e0ba432383c32b960dba167c2c107c2488c06084b717ca0b3c2c58787060623fc0b2891d11f6294c47942cf97ca240c48e890f11e623bc480890b0d6217cc11d869521c90b065f2806b00da192212cc0c100ce01b41f5825909861634160890f00ce01b426486330d7a479c2c982cf1206019c03684c90c66590c43888d324ae245a167ca0f1476281452642c180ce030403684c3099209642c6931517ca12640348c610ac60b041678067018201b426184450096006424c83e30cf24cbc73942cf80a2290c5118a0b0a66377a160c06900da158c028804d0e6a4eec2958593099a243c160847f143621e48ea42c1a382440c43b91d5124909e603e950684b300545f280c104f20b045fa90390a7e0f8c0289029207210440278fb31456185c2f988e900960064033804100da132450394110d9218cc24780051452113c06a828f04360b3c3458ced04b22342160c49900ce01b44b08735099245142c9890f23de21e448191d5140a2494319891685271bd4060427989e214cc5fa903881830304490890300960064028829308860b0413c834c8583110c149804b003201441608497068223ea160c06900d6019c03682c1292612942c9839d225e237c44288e308860a4c025801900a201041d983b124520014744813d04360a3c3ff91530d12128489142c1920603041608be500a2012c00c8293069a0eac64f44a59206014402586fa888f014402685ad2a550b061608be5123a240c47d820105250b061ce844711e60b0462689f6888f111c47988ff073e23ea223c06b17ca01b41ce93270e5a1922060c0c11205110e025801900a2013422340c18182110a223d1eb1e29110e149804b003201441a68297077310b4479434da026122c8064325923a0d3447d40c18182014402585930885032603e86e081830304034806700d601b4a4980c9073a0c94149804b00320f843758005051e23ca192c6bd0c661cb4509868b07c24c74ac989b312de275449e82f906490a4e025801900a2013c7d4848b1f590326060806900ce01ac036949300d601b45f2807d262503061dc839d088e44bc46e88db10ea030426584a50e321ad4025801900a2013c026806b00da12c4323873d0d7611dc26e848b082e38847d480c9043a2714472868b05251376028804f009a408c78c8fad09f626da149c04b003201440278041009a035c24584871e2a3ea4064904d027e0a4c43544cb873a44bc46d878911be1c1435a804b0032014424b8ba114d246742588a710d76564c1d8958512b6097c00244b180d601b430a86468183189c48e83b901822492252c3b9124903061ce912f11be224425884a50096006405f834f073a0144027804d18e622b44a9848b1e32030494d83b5245112c635a8ba0894b1a5c8a388f282571efc3f393610255125e7ef848b1fb5111e1ce8a1b25ca237c46d88910f12495c50986270d2e28548a3896f12a626ca1dcc05100960ee4221c6fb12050ee63168769073a110c171844711b60ee423f876905c60ee4316839d088e236c3c4910f00d2019c035806d24ae59f4319918488ff47bc50544438c5a0e7422388e10f1a236c3c4876908860c3423f85ba889f0144227447f861a0144316839d088e236c3c4858b0c66113e92b90291452462453044438ed216dc1ce92570b7218b43b4892f0a6218cc22189fb0cba284a223d15b225e2852221ca5d14a22e8c88f442d809e012cb6844059252158a1dcc58d07710fae034806700d601b4a4943e394b614cc51943e18d7a2f94025806b05c20eac90043778e920dda1e3c6ab224d0d9e0cb8941033502ee07880ba868b20143b04325872e0d2a18fc17914321c320eec02314320d9c0ee43038b56160c2c086710dfe4ec2158c6bd13dd0a6e27d9022852b1a4435a859f23b6) (q (ReplayFast.packedGroup 6 0x59ca1bbc0951c1a213c0bc86f902a2517c1bb42ad831e401a11cc095034f060c8034095812a4f5411c8fcf1eb6069c2de88f1236a400c80381d70296025414794971db6064c019932b08de18348aa8d691f7108e604a912a834f069c7fd809504720a9e91b94972ce508e60d38ffb012a0554a4c80290265069e1538fcf0472522479691691db63d6c0a1803302aa012414781a7034246043e987ab290e40042158231081e51fc03391551d4203a47dc42a784720254a5c4239812a525c80184111eb601241478239012a4f5211ccedb00663d6c801814b2ce64f2c06fcfcf04420a9a04acf5b0a26147c29090031ff601242088bbb1db600cc11c8fcf055a39a406f89391f72401c1bf8fcf1db600cc02490031eb659cc6548c61086e174c3648193200247b4750848b095e0254153c2a71f190dfe70684452ce6119c23984612002211475089a32155037e2de91b5200e037c6b484672ce5037e80391b51c1a037c22e9672855b08e45dd85130a420ab42de91b5220e59ca156d0072ce611d4654837f18c10a860c4900684730a84706884f02f2144c80382390e9e3182150c2a11776144c8da92092ce600a445342a19776482c0c9428f81b2034c8b88e6881bf3a847ad8fcf010e028c002814901be067c6dc87d5050e0a3c5b18f9d014a4e8445b41d7882a10443468ff71ff6119c06694f70c4e1302048cfcf0fc639a401880f51c1a001406d82230f3210342088ff72006178c0af84051e6a08c47ce8f8d116e075c9818601061646044b48f4b1c761cc45b3402f886e17a200bc1191f9e0524706830b230200bc7f980170f7e1f4c769810b019e038406f80d31cd240047dc8ea104ea024415682a116e900be1438149005e3e741a0821d0fd21f5c76980df01a63ee486e8ea0805f0a1ca0682a304ae00ba0e1c1c3281a4e848678257050e00be0178004854f3f3c706821d04463e741538fb88d5f48dc7fd46a9831a401a353c1831e591a8ea718ea08d1b104420a8ffb07923fda341c6830a02400c079822d02ae04140838b9900763c2479694bf1ff6400415284fb0f663a82341c50107ae59ca332c361145a01d2311c445122115be11886112a1e4d02060c22d0181141e21385e321e90a9e9a08029054d13b60e1862285b308d416c446d81c230c2218c4272675071621185012a524244118802b038a141c9189484862b1b7426091d708da1992004c04504420c5488e89370f4e1eec00491fe87971d5411885570b9607fc1e1411b823613b42c783cb096e18042b281b30bde10ac2b78431046e0f0a2b7c58f096e06cc2f78d01050216ea276cb130aca1d8c502443185c64c444cc43cb87962a545018ac687970f2c08d803f15e10f2e21884ed188e2da411e868306e217c467a8765119230b421983ca89db10c45018a948863046c2f88ac716921a0c1ca87652516234455791c71625040608080fd0add046e5818ac721be20b4467906121be222442a84ed02361a3444091032b6202242188d4b01ba50fc3cf87cb0dfa05aa33fc25302e60e3233cc599002919be2ea837e8c875a8c4cd8194860714e418143eb8cde190a181c59b23a502de2c7844f0e2258f41f380b700cd05ee0bd83ea847f16542ac88a9207502be0128021015e0c0a084c1091336064a037c6c900dd02362149592801f0234120823f001d18be08481228c2f07f42f7449f8c5e1aec30b8079093d13764a2807d1a59018626e8060803f16b439a801e8cef04f460c812c8ceb0bbc272465d8baa03e218fc1092c75006600c831e83bb00640ee406f803201ba0f0c01903c1027600c809c80c30064030437f80320dfa32cc0190ced0a0e00c8282807f006401f427d803209f20dfc019037d0b7600c82dc8ca30064365428180320a0211cc019047102ae00c80aa886f006421b449f8032127a324c0190d8d07f600c81fc81f3006407c40438032010a322c01926b118fe00c93688c6f00649b8462580324ada30ec0191e99185e00c8be88c0f006431b45ff80323c2a0bac01902e917de00c8ffe8bcf006474f45cb803246f22d7c0190d45167600c8f7c8b070064684458180321dc2130c01904c115ce00c925e8ad7006447a45618032241a29fc019134d149600c89b08a0f0064a3c45018032250a277c0190ebd139e00c8a7889cb006453a44dd80322992266c01912ad0e0600c8380899700644ac44b180322282252c019118d128600c8a6a892f0064451448f8032298a23fc01914bd11de00c8a4a889f0064522444780325752221c019147110b600c8a30880b0064a8d43ed80321eba124c01904910fae00c88cc87c7006450b43e1803228321dcc019141100ee00c803a864b00642b94303803227e216cc01922190b3e00c89ec852700644f3424d8032278a121c01913c107fe00c89d283b3006449840c180322742041c019139501b600c89c880d300644e3402d803200b2033c0190105014600c8816809f0064449404b9e363bd42e28f18803f0ea43be4019809e014400c804b003d013e00c8069009e019c216839d00da1e54481406d80a20064027892111fe23ec121852511dd007e12689208033240c00c80c100ce12dc480869100da076400f804f25ba24920ecc04f11e60e9447d406d80ce013c034862d0649019e4908051809e01a4391801f0182126435486852292) (ReplayFast.packedGroup 6 0x7476d8f5b0a0e13c49199007031e39a404480fb027604a43e087cd02d60bdc3e388150f9e057c2b1873b01ea019c10b84990a62382400a80510b9e3f3c43d835d06861e0204ac095030239a407284f100163c2400e8edb01f604eca0a844502521f045b194db2a5a3a8204ac0e509e23d6c04a82a11cd103962838f5b051e109c93780179f9e002c784801d1db603ec5a98ed32302005c3e987bf288e0d049d08f9c812b002c784801d1db603eca1787bf0fa6322a014d00300163c240819009235a12348388070803b1aa404a801d0cde401a00ecf5b003a3cb4803800b1e12064473480d917ba04347ad80950b26039400e8f2d200e064473480eb200646d40eb800b1e1213c427d8ffb0836100401494111cd20364018800b1e1204f4022800522aa3f3c9b788b704f62e5a086cf5b012a164c072801d1e5a401c0c88e6901d6400c8da81d701b200c40058f09027a0114706810d09e213ec7fd953508361cbc200802907a20c847e7915528223ee2086c0d900162f7478440eb81120364018800b1e12040c801813d008a5354aaa91c928c2068427a853501d61f4c9e58ff70f96112c1ec816d02d61e0c2b4823d05f207e40e881c081d7400c0058f0909e213ec35740e5812a03942e8900681cb401c0ad93391eb6002c78481871e5a04f42788a6d0f8206445b18e6901120c6c3e784450aca164204acf5b00163c2480480950b7a170c2e09001200e400c213818702b6156c79684f1264629b40c88ea10f8239a40758b630636111467140c38c4a1cc4309852f16ce135c0ee8292812b3d6c147800b1e12030ca3080948187030c07284f12012002c78484ff1ff604160058f09297242c416040e580163c247ad828f294a0252061c283001646b48018f5b00163c2409e829914da0256796801d830e401a00cc28f1eb5002e00580191eb60254804801d0b861704800900720060554218401d8016030c80181552672030c8018b8700323d6c14780c32006055400581171ff601240829001081e525ca3d8133003a3b6c79680290fb600cc122844527963a84aee82171fee1134734842b01c9041606190030bba030c801800b292e51ec0a040c380320254298828300323d6c0a585310016045c04a900912f2525cb399007246e3fec20884f703c62174431882f10620fec1e2944f028e4002005c0191eb602548048e0d0186047480185c100163fec291851d021a25e4b3990d3166a04140bc83210ea904360058ffb0a3a148c04a900900323d6c08e90030b82030c27881171c1a05342228151200211ac2338197033604346308321089105460a580e112f245fa0a6c00b29623fea005c0191eb60474801814b012a40242e080c309e2045c208915110ba217c4178b6312fe0fec7fb83c500160534800842107d23d6c222846b0c1639a20a6c4f1022e0474801841100323d6c0a580c3012a40242e0915110ba20bc1fd83c512fe3fdc4318831028f038425684452b910476061815500323d6c04a9009023a170c80084270ac638344c89196823b0054061c0191eb62eec76d8143012a030c2f685171ff640042de84f1081e045c00c8f5b012a402423687db0fa6111441794d9294e3fdc1e295dc8187006404a828309e2145c2a585dd1ff62eec0a080191eb62eec76d814302aa177414785bd022e0684a96819b0fa61f5475080f1105e1eac3db80c300ce25fc0038ff7023a079c2779180803b055400c8f5b1c1a05240a18fcf003a3b6a08bc1470032045c04a8282828f2eec0a68147022e025480485170bba3fec2488ea1265654b40cc414d828e045c00c8095201240042f684890a2e3fea0a3c1170032025480482831fa6051c0149001293212247fd41479776006408b947b0bba06520a0c0190329045e08b8bbb00323d6c04a9009002a170c2e09001200e400c213931528f6064a08bc0191eb6025480481172006170400a4117812a402470685171ff612242489001022e3a8206ac0e10296105c47640198d5206cc00c80d5012a4bec0a081a71e5905068018edb028e13c48008417201216fc8a8885f0f6e2d8cb0290070616063cb398c611cd2112439880dd0cae0edca1f8445116e4edc31c83ee81ab401c00c818d24e600a4a27967281231084b394073ace6018e2109346803306cc0a88e0d24fa145c28c850d1ff601240a98f2d00c6109c50f821724e600a40138021021e041400c82391db63fdc965840d00e63f3c0a2814d076a001404894711f1a08942b190071f3a1dbc0c781f31cd2095c0a04091800a103402487bb0f32024406a9170829b14041dd40739c1a054493e9273021e018c21389a50ac5018e04a900924fa145c7fd90010912103c0a980490a1a146427881511c1a465c5dd8029021e3b6c0198073076a001407182391fee25fc41983b31f9e05340a280628473108cad5876f0ac501ce8048ffb200212247f98d51071601cc5338b1307422b8204ac8f1012905367e7821d0446088406f8f9d1f723e343418ff6812b08e404a815128be38340a682a71cd2034406e80db1d4240047dc91ab1b5a176c18a83b50b0a48ec2db414d829a39a4153c2ad012905360a68ffb0a3e0a9a1bbd2372ce5053611c8f2d011200c41bb8fcf20060534024841106fe267c3cc87a30f76029c2228bbb1db659cca3893211f190dfe1bb8bbb01be))))) (q (q (q (ReplayFast.packedGroup 6 0x39416a810d8b0e2b22072c30b002e11a407280eb85ae2b241d18a9881cb3f447868fa1027e08741ad880d101e1efc3db8e611dba05fc9858f2e81bb005c00480c181822ac206ac215181503061ca8ac8812b0edc1da940b255a494c17f87d100ea4d5c3228cae811f02541db808e812b025406e8153002e01cc00483b7076a0b0c16a82e9011e095c06a8ee10182037e563839515e1030606a80c1072a315c34288d1110a0f1c57040dd8366005206acfd120323cbc0c6818f1dba39ac4c083132d521eec3d290c881a33b9c1898fe881832acc1d18a96812b005c6908073876a0252004c3b5076e00240c68bbb20324d9c7f4400981820edc1da80dd00e625b4a058095002e3f448378f0d13e207248d982a501aa0e347518f8f030239acaae80d1001102560a9809480e7039406f81ab049a0b6c06e80c1076e0ed400b8fd1062603ac31c8ac5011e01cc31581ca81d70edc00b80df05b60b5476c8d2081cb03740d983b50a02296c80b40df81ba0edc1da8fd10016037406083b7076a037c07583131565037e0608313028a037c06e83b501ca043408793a123663e3c01381b9044249cc7868e610f761ef43f1881527060d7c12b81fb19e9043e18981451f4201cc10e81531e5e26043de881503ca0d7a086d16b21363e841008ac081cb03741db83b501d5037e06e80c1076e0ed406f800b01ca03ae234808f00e503961898a9681bf03741db83b51fa1037607983b7076a037406f80e5001603ac0a992730042043c063838b1f323cac74e837509f903ae1da83b701ba037c07280ea820b140466040eba58e3c12072d1b32136502c8b580e3992e0b5a06fc00b05aa0b8416d80dd01820edc1da80df0616023c198896d1db21c0499380e521f23c141a38f99039618a457786852d7248ca06fc2d501ba03041db80df062e3e2406a953f1f32009c1a392731e09037e16a83b7076a038c3b480df14fa502c89d953f03023e241328e6681c70b545639277213204d455940dd81820edc1da833f01ba0b54005831301c603ac4b6940b227654fc0c08a7d1df2099472840eb876e0374060800b0626038c16a82e1067e06cc07591d92132424c3808331158a04d460b8c1b182600e48dd40eb81ba0b5400580c10626037c16d83b71db20cb419881c701c60cfc1da8485042206ac315824c81cb0e8465f40e382a64bec047913b23b2037e55983a1158d037606080dd0626002a06ec33d067e0edc1da80dd12da502c60091b3158e4bb40a98efa81bb0edc1da80df073e28748b58a972136037206fc3b7076a2acc23480dd811e1212060c0c101ba0edc19e8ed681833b341da8edd01820edc04780d5002e03040a98ebb06ea0edc76b83b503920e341968ec906222aca06ec3b51db903569d082d5281903061da8edd1d720edc6c2407380e63c3204ac38b060e49ca048c70b0e0214a44ca408f9776044c939407386823e82038c0b904f635c4400842103fd018e690800a8053056caa8401d8856423a00cc08f0879002e0058019002f002c0678017003a401cb39818f1cd2037480085e100c5002e00b900300163c2400e8edb01f600a40488ea100e640048da90070a66060c0c78f2d1cd201c43e087c516c61ec432b849d293d01ce01485bd002e400c00e8073005216f400b801d2ce61084883900708ce130c07a90a1032501ce80485c11eb6401c07a8072812300a400b90030a7600a400b8091236a039c00b900300163c2400e8edb29664cac01280851cd259cc2128095042e037c0ae8066812b00cca9894ca8123005c2de801d1c1a02444014029802e400c0058f09003a3b6c07d813b1c12025427180c11ff6104401487b90f862184656934911721522014c01d1db6002c784813b0fae00a40d08f5a8053005c80180c11ff6104400e8edb012a401c0058f0901f600a480085e110b500a680386a7002e400c04a900700163c2401485d5229d00a600b900301823fec208801d012a59cc0058f091db603ec09d8033008a00a475080710f8a1e6462280de8183005c801801d1db60254803967300163c24a58844508ce11d48008e69082e03540718f2d01821e8ca6d86a28183005c801800b1e12007476d813b00661f0c430953112ba03042a440e381f652a48c3807081ab007400b96732006401ca58846720023d6c2c780d481830d547e783b7000a086c10f8f9d09da3e3204ac0172006002c78484fb1ff613c400e8376802f002c784801d1db604ec00b85bd012a3d6c14780c103421f4c3ea87bf0f6e22cca23893709e20d44a5c8fce8183005c06080e32002177480340e3802e02547ad828f0b7a002c784801d1db604ec2078ffb03421f4c3df88b3288e13c408240c1802e02547ad828f0b7a002c784801d1db604ec0198f9a812b06cc00bc42b012a40040058f09003a3b6c07d813b002e057c87a856309e204a43e2875324660c2c0058f09003a3b6c09d80451f9e4604060800501c6088ca6b81c51fed005e80380e51e5a02548008f5b01c203ac240801681d7025480090090b860052072cf5b003a3b6c04a900101c2002c78480fb027603942788479025103967ad8095200203840058f0924de45e40058f091eb6007476d900101c23f3c95f8ff306823e745c7830b0386460204ac01d084e025480380e5033a4c540c940e580163c2421380951e5a) (ReplayFast.packedGroup 6 0x3b249658163006200cc01b8e4f259611d4773405380a600c401980371c9e01540c7838318c1015601980371dcd014e0188033006e393c96580351d9209d42b740378062015402b830b0382399c01b8e6d028204844bc805305b203cc72e405780ae265c4a483990015015e0e0803100aa399c01a8e5f02820b549d08bbb1f1626f202ac055132e064400589dd07320f844a48a3701722f2c4f94055861607040a080ef006e062c0908c610e760b647ea8f6700a7014c02a805719d107061f8899702b2048c00589dd073206b44a4414188fa00c40a083c2837b316c2f5801482eb233c46e905282c7120ca4240dd849e1ff415982bc819b15dc9868bde812300ac1238091019a06041c6838f07660caa066c0910056091c0d681b30302063c939838d071e12841d4870118c2187414e903c812300ac066815f01da091c0d681b30302465c1c7928301221562066c02b048e03340c0838e819b00ac06683b3030241da066c1b3060a033401582ff030244ec71a954d0b06489c01f8d5902f503360c7802b848e48c4066817501ba06f40e0802b0bbe1642015c247246230fc13d81c3038a00ac99e8c3301020f2c2c8402b848e1d6c1c7870d1336058c2a6855509be0f2c015919a838b1d441e141c181ba05d40e0836683871d2c1e141c1848e09ec61f817502be037419b96c31d6e06bc66141bd82ee12820dbc5df01f105d61238c3f04f606f461981b7048e30fc13d81bd18660e3c0ba96c3246207840bb8603231d06f61e180cd048e48c461f827b06560e3c0bf818312da0fbcb3f41b78766415a0bac27b046210a412396c3246205d42e5951482eb0a0c26041638af2164206ec0cd07060334a73817f2af10336066816312da091c06e87010379058e12380dd0e020e3c06681b7048e0374380924904f630fc19b838f019a058c1e1815327ee002c00281c102ee06cc3b18ee902ea3c820e0c00b1cce3e648f98e9c837f29dc2284175973e3ed206ec2472d8630fc13d8eb702ea03720dec38f036f05fc1e1417582ea058c13d957903be25ac090818702fe05cc1498d290c6d05d612396c3187e09ec75b80cd12da037619b81bd0c8103361239231187e09ec3ad94f11866415c1c783b3036e03340bb81730336037498281df064e0a4c0fe859081bb05dc0df40cd84f630fc75b824724625b0c0b194f11866415c1c7817524161ce406e80cd2c92149a06ec16304f630fc75b927f048e48c4b6194f11866415c1c781b702ea1ce437f86f107661d6c0bb81ad02e6066c0df93050a2a077c06e41bf850616420bacc3324924e841d98175037906deadd815906dd05d639b92db050605b40ba41639d6e0ea40b141a782a62eec0cd417ba5be3aa20b6c1770b21058eb44926080db056c215806c82bb01f443e4157886e17ba0a8d287073505362ce802507861674186836d06d610b4a5c8144828f0d347514145815617ba0a0c18d1ced04f654a8a890b462a1a09dc5b5207904e62c48c02826b17742f08436826706d40db8606825f31642f7801481e30e5400540dd87aa00b2068c365004a160c1e14095804a0e0a039c58300e5022626d83d480e702540399195073a34dc84c808915322b2c564845904821a443b388c92db22b32044d0990c6634dc8ca839d00e6022404ac0951a6e00941c183c31a423d5c09780f109dd0256012836d078502260448afb154e2ba434883588113259c3458a9d06b22b7a039c0250d7a1a6437084bb0c7a01441e14025804a01f48ca402585da0b8401281330c5a084c04a800905de01cc04482e90b7204d406e80150f3a034493e858d0b2a3fac7da8f210fd63ba206ec2ef05c2009400482ed00e602242dc82e9002a0374068413585d20b84a8b4133812a009400482ef05da02242c8813319d604960bb8124826701cc04741258b72128205bc69d016d02a609280a8825f0d947b44129a5260bf2034c06902f5047639a86e6823706cc8bb41178ac2320a047c08f0775044e268967a821f1c7c4ce41058f363a72068ccbd19610256039809501ba0ba4068863302f9034600482ef05da01cc0448025012a03740ca83bd05c20ebc53785b9070e07d406885b1039a0fb44c98c5b002903760ad867481a318b484d409580120bbc17680890dbe316400a408983b206fc197407385de01ca012c2ef004a01ce31e8050804b00241de82ef05da189436f830d001201cc1868ceb004a020e0bb85b6804b0bbc176862509ca53ec0128ceb025e0cac398830d071e4de433e82530b6e00b41ea92631951009617682ef0c4a1b6c2d886d505c2245427281390c5a5bdc31e86df05d20c34278873b0012147c0b18403234e00940158b7104aa0e1c2db80830aca064400a8ffd212e012c32d82b70f9e0224724408f80120ef2039ccb10029005e08d8b3e8013023c0d5809500e6005c004810c811f01cc047801700120edc1da80d528164bb4a9f817f0302060c06840d581aa0e641ca8b6a80e7005c00480dd018206ac0ff808f03660ed4a0592ed0f0e01cc0b7817324c2551401687010e1619c44fe96d501cb0ff429540dd80120ba456c83b5011e45ac0d983b702f2041456b913515b503460688e771f2a09945ab408f802e00241db83b5011e0374558839914fe41dc0bf818301a103761db809502ae25b2047c08f002e00241db83b501ba)) (q (ReplayFast.packedGroup 6 0x16ac8798b2a81db0ea40eb40e7958e0e6454a40cda3ae4be42f740c3a4ae2c92058ca951af22cfa035c17700d5028662b88d1110a210c342859709464f746e58a56812f2cb45728a3f15a100762a8855300a2019c04b80a1003a423c284870b0462023c0e683af0ce6450a00ec70b0dee15442a980670e62090c00e855c8143030c04b850d0a121c2c37b85510a9a154c028800900ce1cc4149808f079a139400e80a10302060c0b983af228639646a4817a81430b3c1d78e59228619cc33880a1031e02c40bd40c3a5f2025e2a8855300ce025c995870b0012039c07640978e164924286850b0a12135438185510012033404b80ed00463af406140e7849608242ae40cd89aa1534284873124e21d8c2a8818d030601440048f36812f153407385510a12135437f927100a21d8c04b40c38186066204bc5510aa6039c033873b0a1a1bdc38587030a2a142426c84d5012e0a4c06182090332039c90c83a71fad025e143809703323f841858fe71e3a40147e38e75027e0332076c29309aa142437f92710a9a1d8c127870b0aa2154c28686f70e061454076903d03063c1c2c840ed81da062c27284c9031e117a0d5c045027e2f82084c4cf116103d669780f52061023603986bd0962564c04681ab18460d8402b80b5115607ac08487330c8d04260bc8757228a07bc2d981090a4a136c19341ab835617f40e141ef8d3602bc92881790d7a1d5cb4b82930dda507404f80f5215a064a0f3c28706e22b644af8ac3144e4b4a0f2c42b011e01f468e85ae83c71ba456241e195c207c456640bb8dba475c05d94ce83bf17540ef401b8e4e006a0a9c153165a078458181c710fe1a143ae88d30f1a0f840bb858b0942005452d8593176907861dc887e82a7071c342875d119241140f081e326be5bb487f859f1096054c00a41e38d1e2b920f0c8c9208a358c1ce96ed0b26233c43a858105922b44947955b1575071e0388b3521f62c420b8cb0122262c42038c071038e2b140b88b4b255a2e6c5278ada80e305c45a5868500e22cac8888b1080e32bbc0b88b4b038e2b140058397152601c458091db119241142538ada838f071c0788aee838f05c45a5800b07322a4c03081b325562c0456d891f155905c60e38b110b2605c44d48b2a838f2c440b88b2b0d9210cc0d9802f00722edc8f184d10ce62ab434281c70eba05949ef41c789a2492c5a185f30d0a1d7446888cf238e2bbc56d9629038d05c636485ab24962d0c2c5806b2d3655fc0b88039163e2c44204802f07f2409481593e109f23c52038c58b07c21d6421d928b088e57641948b6100e1077e2e8843683bb0e9c13741d98506002404841d783660efa0e8c27518d9072e0d9802e838f4bc456241a7834e0a120d1c5a90b164f1c0e2858b0b5211dcb068153196e34c4b4d8d8d097e44542d4957f09aa072c2a7842d03461c0431894f70a5d068e33e81a30ab906c607394e30665054e2d4858b19b2054c36485a9278a071c0d885e3218a149a0e3c57f235616a40a9858b0ce219a4abf84772c1a32dc36493c5038e152c1e98cab098a595c002807903a23e8c97083af058a116c13f930683a31b24105837c839716a4abf84d5186a149ca7b85e4838f16a426a8c350a4e53dc32c41538d92162c2d493c5278e054ca2e8c8f233107160a9945d0505070e21480f500cd070621983f90b4218642b840a981523c0478184f71dfd058e20b95308283056c0ff410783b217a2079c143199a511a06ec98b15b1033606d8263059902ee35f80dc815b13743288d30812b15341414055815a025401b814501e600dc056805512a20bfc1c78095028a1d6c6308cb1019a4282056c0550856025417f803712a20e3c0bc875b01760cc40b09541015a3bdc95691fd245e019a05dc15b2a82056c0c3855f0a2217aa02ac0bb0242050405d82ff00ea025401b8055071e01b4083414185de025405d80370bfe0ec4949842b020f061c2f780f398b2318205dc2ff06620cd45fc836300ab19141384053952a29fc1d28a7a806f192402a803700a60492041c12100cd015e1b1836100cd0156324803700a616ec02a823e80a700dc17f83a9263a0b2c9f79293011e1f449fe86ff0cfa0d8c32880671d1e15ac2d94037806e1cd498e403780a6015401b805701ea12fc25d82ff071e31840bb85b70b223fe202bc2ff006e0e3c02b81410cc9015e02b82ff006e0e3c8cc8053085a019c20d80830a4d00de02b82ff0cfa094c1238251052602ec07b80370c8a019c0f78e8f00ea0cd401683b1020e4a4a05dc2ff00ae058c21480bb01ea0ecc828806681770bfc02b824702f2090c0b18429070e0e7438b825300aa014c24c81c1038617dc05d8197032616445dd88c50b2631840798b4b15262c0434a92c083870bfc33241c18cca10b20b1c0572526094412982930cfa058c0b7802d1d1e019c07a83be82c74a4c17f934d028305fc4c1822f066103ce52d901c80af0d8c02b405580aa0da402bc12112d9015627280f50129014e17f805320d60bfc029833102c20cd411784e680a7056c02984e705fe08dc82840538e8e056c01d82ff00a64814123825880a7015c02980552c51014e17f815b084e05e412983870486014c2838431096e02ec0cb4057a52601560bf809480a7056c2b1847f0ab500de1198dfe8067014c0198035006e) (q (ReplayFast.packedGroup 6 0x58ccada957f161a4df4034421584222c3c10788c9210241145668ae103c2129c58980610d9a4264952839d153e4b4c55b4211841e232482288d10e0a233c566821115c2078417c830d0b3a2c1407c84cf0e563102108c3710eb602ec5899121153e19341d388bd09e61b3c55b8af30d2e2a148248b0a841f476c5798c57161e0b8c0f081b31a1601545429061156d082e1078c570422169410542118ed2493c390872526862b5c3168ad8841f2324881967d041713445668725249e164c0b791db18ae4ad45798b0f1a1608220b7c371119e23248229121153e19341d3913b24922adca05816f02e646bc97883ff161908265428a7f0e4a490a0fcc8c9208a234441d876914ce2b34565915b13d614b456b8adb0c522b520fac2a3219e4de41d741c19576499c55a4143832611bc0ca41198b6609e42db40e19eea050c08c902f01c2067c3e987d50f561edc0fa81f91d5a08247fe898128fe3f940e090248413062462c41f9a65607d67ba8143205e03840cf87d516c61f4c3e581191ce607d422281f91ffa03f45c78baf072651020fccc59196216f485041f59eea40bc77281431ce6077c75680e1033e1f543db8b630636029c8858ffd000e095c131826516a6512451080051f260c2c7f29525045e48f492441df81c2067c3ea8b63010e077c60841c19dca07d49ea8ee51eea3ff48da83f3205e038471b804b092632c42c981c1171e1cac2679085061e48d20facf75028640bc0708cb109e2147c2bd804a83bf1274a6d41c1809603cc05941ab843a0dca0d2ccf503f603520cbca912a9e2bb2084c5f10211060e2a681b30b5a00ba080cf591b8a3f8a076d0ab265609ea06ec21d0355033600d80bb83e64c7204cc07d00c101ee1ef854308a6073cb284079958606c48e9874115fe22ec01f878920c22a42035c0610ef607d4396873522d622a4369877903c215641fc935b2049018603d806123be45ac3ab82e100f2253403585db0176533c48c82b9004608a203dc061264e065c8ef866f0b56164c362956922d625ec2a081830da607842198071001201ec040c0dd168d01ee01c81c70bde12641a4407980c21b148b5807b01020264664406b80c21b14ab4916b0dc24c4c11582b880c306cc4bd916b00c2465443e85ab0cf6065c2a087170b2601c4369877903c23e8c16186b309a60334174813f1a4201e40768ac880c301ac0808b290b160182080c06b22d625ec5558b41161e2c74080888d11ce2b62080c5a123dd03b635c83db04020fe46318ab2819b0bbc696865100ae10ac0a24079872a0bdc10c406b836625ec01c802f12f600e408085db00d625ec8b595350bb6077c01c8195292e077c813818280d725ec01c84370bde126401780cd0b5645ac5fe816500d6006c75e80ed00f2066c0d2967e80f301e407b820f24f503b65508aa91546070454f406b92f600e421b85ef00d612cc25c808f0bfe0efa035c97b007210dc2f78b8b27fa13bc04740618b561df43bf86ff1729007e905883d2411006e0f98319003e006c01c806b00c206cc07691050c2d01ae00f803903e6446c104401b803e07cc88d806b163a2d045948b0f003614c40fc8209875206cc0768617011e4ff451241f983e62c3c0358b29003e2c742d0911b1556018457f91d1139e2b620f9c3a9032f1c041d681f503661c0482b870103e607d4399872d0ce61dfc04783bf0cde07e40cb905d218107e611993051a5e4ccc0a282f1096e078a0fac7350e020ea41c581770b66197a0f9c3a924c107c610092d88363071c5a341978752431c01b895100aa0edc047418d87d60bea0c0c5991369055e6409163153504060d98156803306cc13e400f801e2cb42c5800f165a4f1458185a909aa2c4c0cb854b278e4454ad185eb036206040c68388801f00642ef8b13086613440cb85bd0a62163c58186911bc2476c46888cf119220ec4428851220613ac274810107b20f7c59f800f169211ec355913f1c5a3dc43528cdb0286096ca1a400f8b1e2c0c8ed88d10d22249c495854f0a961a5c31382dd168a2abc00795f280332c4c0cb854d169613c42de85310032164c2ec85130c6a47bc7bc8f1f206622ec07092330e8219da00ccb13032e152c0f885eb206640f42468eb1003252ca0f8cb1309a214c4581926723b6233c42884e907ae40cc80f848d26563ac20cbc5d703e2065c58941f183462cb20cbc5e30bba12640f88b491a022c0c2f185dd0932476c4a588d102ca065c41d80a30d4907c63428c570d564f420f7cec7002904ee2ca813a83d706cc0a241e38bfe0ba44ed40c98d7a03220ebc15b0a7d0736215816100cd070e3a7831e83330c1c016418f94fe2ac456589e515a906363048eb082f706cc17484cd0d7e0ca209fc1e3156504e609c82b080e304fc0bd8071168d05ee002813f02f6060c0c6865f0ef106360c6818323c6492c00f86d3034607847d186850882315c96c88d1051258e20c6cb1d003e03720c1c5bd0b2616ac2d694eb162a26a458e417b89e204fc0bd80ed01ba00e40e5417b827e077c29b84f101da037401c9038827f04fc0c193ef02f5060e35e89992446164c2d5866f03062bd49338b14830714dc38e90390bae09a4370417b827e1af44cc92230ef2464463e413f8d7a26649118b1f1602476c467813f24964fbc5a18aef2c660be456d413f8b26) (ReplayFast.packedGroup 6 0x51fc7ed404d876200247a980b3006e399c70f8e9d01a6067c3e987cb00fa01347958db501160a1c1d7837102d62eec07e8ed6809b0ec401b8e67007b06247f44037876200f478280a300122eec01b804d032500f61d880091ea602cc08587d30f9601f401b8e9d01d243741548da9018e3cac1b88085174d00de00583b100123d4c06c80b302161f545b1809304ce095c3e987ab007a16f46fa807d073a077ca6d949f21463f7c222842f050e420c81a83af11be0e6401b8c29158d00f601e83b1002a19bc7f4403d876200f4782800b00123d4c06c80b303521f545b1809304ca3e2411687b701460054141806503ae057c0de817f09e207f2032c00b1dae0e6449b403d8762002c0048f5301b202cc0d487d516c6024c1328f89045a095c03e8bbb007a03844b683a72a7e48f4013937901ca071403240e5826e37e428d85210c1e1c32070c0b3075e36a41438e331d3902ce1398bbb1d95024ea1f80a51e56021c026d0dd1d39010611681d0807319f4339866b08d6024a016c37b2189007e8ca801f005a010401c8b1c80834654020801f005a2c72020c72d264e45ac02096f7005a007c030801500d22c6c5508acf0946080493d91d71f590106396929f003e01840058041009a5b52020c061011e0db4396932722d600b400f81ff0c7200540348b1b15422b3c58c84a3008221244a9402d805a02cc1fc806881671cb4993916b2dee03943bd86630eae03ac8068fa9051a0a5c002866d1d4d01363c38d20805b007c016916b232a00e45a0402d81d6039400f872d264e45ac3ab802d000a5bdc93d92f907821d3c0268bcf051a05ca026c74f179e5bdc026402d8e5a4a7c016801f00c21d5ca0880090016023c3a781c3179e486c02580b301c2171414d40eb803e45ac9ad40e580c2005407288cb0e5a4c9c0758a9b003e03948b58be302de17e45d84173a3ee40320b7c7270be61a148f440eb803e1cb403096d525720c94072872d264e0184075926317a903ae072872d2572007c01c877b0ce219cc8ca916b00c203ac2bb838c81d740cc7a2953529c2409a072c72d264e4654555401fa32a4ae4b2f801f01ca2bb42c9868500d2335c57240e58e5a4c9c8ca916b01ca2aac5a0816f03cd0396072965f0e5a4c9c551868502de2aec0098ad081cb4ae42c989a900d100b60308014803f4ae401685130e5a1dec339919522d6307400f8390805b0394a0587570e5a4bb493c899b02e600b43bd867320ae1c2c95c9327218e597c33886630b2646548b58061011e0efc1b6836b01d641740d085310a1e0f541eb801500d244c46488b28834314ac90386212c5503ae17380eb03fd0396396877b0ce61d5c97781af24f2502c0479057133605cc02881390e16039401640eb8c4a0392071c0e301d5061e0238049125631ac48d418185761d720bfcf5309c23cac7a994a51e0905ee35e806a82e3118cae0415f830e075c0de414b8a7e29cc855814a813b057c04e414b8df601a209cc237035e0732099c14b034229043ec40ad806e015400489512c52431c0bf83b312d900665a58019163e44b40144019861a2d2c09980ad003206cc2f5812f0b2614c4289828100d2493c31a87251ef23c7c3a680f2815b12dc0b8402980d204cc01480ad23b623248229191162a04e40bd8b210d6a2fac3b68593073a16043bc417ba65207cc3bc41398e2e1c649948b20826700a405681a323b6232482288d1107601a421792230d222cb438c86b517d61db42c9839d003206cc71f85eb0bd25b4c6ae849905022a2422a825b000900a6056802915ee04cc0568b2d0e3212dc03481b304fa34042f785930a6238945f5413395ee12dc34c81ca805300a40998699096e58fc9958069278a1c4491b86fb0b26028c09c8b21117a2abc37284cf02f6266435d8859168905ee16182e9152a1a4c11d83b904da2bc2099c02916064ca40f98c7c80531da4014800b02662a0c221817b1fe22b7a099c39708862b7a014c069096e1a64b1f932b278a1c4491b858900521ad438c84b70df6164c3b588dd10ea04cc81f8b1b14b22c62099c4b70d32127c0da923f025d00a60058699096e1c441f283e7278a162409986170abe00a498d816105d2110c62185e71a4102b659580ad001606042218aee83030dc41ca8397158a05ec54940ada65216ac0f98aef03020e540568ac483032b6c99481f315de01841ce86bd176e587458f411da3e202ac523406980d206040f08b1318ae2324822811d159a4f9c894839d0b2616043b141e18302315c467811d07522b34035916b0ce62c3486385f30e52258cb198781160a597c5834181961e0474034801501762c4c566872520222c1c0f088c9208a44840c041e1823a476c1dc8af28303457c54f411d95c22b340f08181162642640398a9f161e0d1462b839511a22adc44883650bf24a9486d8953023a2c320c0cacd15c23e9c0c08ab68397032403041b787561b14035418183022c3c3b481b706e203449af41b7959a2b84326912111b61e2495a9257150a35e45854181959a1c943b48069002a06040a98a4f036e0e8432641b781a22c3c6428acc82df0d940474069959a083c46788c9208a0844587821506e20334589872527ce44848a4839d153e164c326806902a61594268816f056901a62c980cd12c6072c2a681b70aae155458282b5049a)))) (q (q (ReplayFast.packedGroup 6 0x473c8f881910242318431f8c588043002401b936300020ec477a8011006a010471a8e93005a06147918103024e1f1c40a8021239a42f41858f43043a0d6a010c037024e1f14000800900421844a8b8f67130a3dc2016c001008200dc00583b1001200b201ac00b074e0432016cec522fa03ec4208021843a3d0c3138dba80233d448b64001806e002c03e83b1001200f40108db11e720c44110803500ba017c0008e5d009a3b14008803b1dea03ec9bb916d044e0a8c8d981c90426019463680230d763dc40b884131ecd00460048021076201f401b803d006a017402f80011cba03bc6d88f75082e10542088f711ece3dac99a951700720044065802c807700dc0048021076201f401e803500ba017c0008e5d01de102c0aa803a809b002401083b100fa00dc01e803500ba017c0008e5d01de102c6d8804d00aa45b411382a3236607241098065250a31b401186bb1ee2056c0b88ec280ab0024010803700163ce41888ab1001200841d8807d006e00f401a805d00be000472e80ef0816048401d404d801200841d8807d006e00f401a805d00be000472e80ef0816053c01dc23500cd000679c822100160c441328001101e0d6c1af873b01c20dc40fd85c6806b002401083b1009a01d419683010fee00d45dd916c806b002401083b1009a01d418087f71e86011c385832d023e00dc79c822100160c4401a803d14fe04841328e5d01de08d401d89b905b2019c7b889c308563a4c7ba80d71bc5013601b800b0012008479c8311007a01f41d8839d058601345b48b5701c21c941b881a5011600940768b64809b0154005800900423ce41328e5d006e0c446d8803d0762387c74980d71ee234841d3804d00ca45b455840558012008479c800b04ca397401b8e1f0c1a002c79c822104ca39747bc818903223c8c02c8ec4804300dc00580210622024c02a8221029200f403e839d0586067c3ea87d70fbe20441ad835f0e762b1c53e8d21074e2a5c072912128b6236c30087890301024e1d8807505fe01f41d782a90c1a015401b8021044200d40a483b1065a454c2058121049901fe2db871480ab4c5c02a4065a66a089c0e4899318d90156069803d001601f41d88055075e043469082a3023e0cb409081310209015601e8e99074e545a026c3a7266a2eec02683872332264c693404d8012050c0ca8b93026a41749b240018fbe2d8c188826500020292010c065007a00dc005807d07620e7400482c301520c8c7c0802105c20e9c15480931d2a02cc0758ef9029e01fa010c0a91f0200dc1918065007a002c03e8009075e024c01080552156013477c834107322ac2026c00900aa009401b803d00162eec7648313158a0134a2e8f93023a296a010c39d0586349c0758e9501d243740638f250042353c0988ef881d702f40598ef91776466402640b386822b6456e8eed0d261c6418440a980ca370401b8149007a002c1ce82c303ee089c15191b301524de486e8e95016631b41788e5f01ee021c133825d1f2230446dc86b9090e225a059c2a3076211a40fb8065006e002c03e839d004a02cc16180e58a060e6454b91f50d6e0392054c2a3076211a40fb8065006e052401e800b00fa0e741618cf501aa1c9405480250166069454d86b72cee039611d90d481670e6456240a9844e07dc161841918da0bc474a8e5f01ee021c12e8f911b7224ec873408b96fa2b12032c3b10116089c1518e8b00ca0dc401e80628127034c0548e1f1d29022e7c08037007a29fc1a08ef900ca0dc401e800b07622eec03fc32d1a41019601e8037001601f41d880651f0229fc1a08ef900fe0e9c5dd832d1d920c4c5ac407f94fe0d0477c800b075e25f45dd8ec9062629f2032c3b1044e0a8c74581f7006e052401e800b00fa0e740048a7f2366009c0328ec900fe02cc9bc90dd0126022a059ceaf16b101fe0128d27024501961898151169a2da407d80ff22421c947f6403d806e002c03e83b100120b0c12b82e505aa0ba401e8371048e02cc30680e10116052406980e501d646cc0fa802701263b241898151237e03ec4128821113e3be43d287d5232e04c403281a91f2601fc0c485bd0b8a3eaa075c0d300160e741918f8101d60c4c7648bbb1df20d047768ad915ba1c64076c685061103ae1b8825700160e6c41087d5270903960058035062208841cd882310221f843cb835f03b6102c39d86010c95022e0058e9506220e6c41187e101164c0c0dc87f71d2d03860058f3906220e6c41187e101164c0c0dc87f71e8502ce16a80ec81533ce406c8e5e8127034c0c2819f219a0192045c31104420752032ce9521d2397a026cf251d2a45cc764403d85aa01f41d74037876200dc73380ef00123d4c005807d0166387c74e80d3033e1f4c3ea87bf0f961edc0268f05007a0ba413a80b900ca3e240888ed7030a0644795812f14da022c86280a8807b0ec40268f0500123d4c05980371cce387c74e80d3033e1f4c3e587bf0f56024c7f5803d1e5629b498485a108c9024e1d8804d1e0a00247a980b3006e399c70f8e9d01a6067c3ea87b70fa61f2c3df800b00fa022c79581851dae15ec49b84f1144205dc2dd408b94da477423240658762013478280091ea602cc01b8e671c3e3a74069819f0faa1edc3e987ab01de002c17282751f12044476b81d7030a056c7ef8f2b14e6) (q (ReplayFast.packedGroup 6 0xbb40108007001900860088769001207ac13e82e9001201b45234011804a0004008859302ba00842c0887e8047000404740218022164c0ae80250002002401180270042023a013c5910c6d008e01382ed00120a042f6800d801a10b2008c0110046009463080012a0e01a45818b4b14b6474a013c001011e541c0128c610012164401380430b6e3fe2013c00905d2291c0368c5880470004008950705da0024140800d085a09f42f74011800205ec008800b004a002431b859105d200042dc85810005004601280010012018404780110b7600860fe8d168023000404782e905de00242c581e3148e12f403681ea801b000404782e90012056408e40078002002402183bc80073f0454a4001800601f41d8839d000e517400082f3070a0cac6758d8d2686054c2b3887e8003000c003945d00122eec000807d07620cc400682d504ea0ebc0d3803f243e02ac2c8400d801634841d3951700060024000800728ba002c69083a70022069c5dd822d233201dc178811d002a003465840118312545c097400780062eec000800b076200240c98275000e0cc469093792a7d001e0048003177606541d88001032609d400380ab002a08b4005807d073a48f4195896d19d64c1c0868d8d0d12054c20f887e801b01f41d781770cde16da003c155232e2594013953e8007008c000802104ea0ba416a8257001200dc9b1800b00fa0ec40169139000636c40088e5d1d26021c05287a30f721f0c730812d1d8a13c4003921b0c3e52d41e78b60800f10ac0a04003808a09d412b8ed30fa61efc3f3800700664a6c0938003001a00c4278821d040a454c30a83f70816101c7374033868200c2003c7d516c61f4c3df80a5000e021c09393a1020900b6000802104ee09d4016803301b213846a682ae806700040108275001200b492382771b620abc7b8402da1ba008c000802104ea0b9c16a8257006e0ec4004802d002239747918103287e461c093402d805a394c6a78031a742398a016ced30faa2d8c0528085018d008e000802104ea095c004803726c63bd472880d9033e1f545b180a52882021c77590dd1d0500860168023004242ac7414021801200b477a80211ca2036401b9363033e1f545b180331df60874023803121c2008c0438c1129b6126ca8b8f188067008c9d08000805b008c00093a1006e00cc10e805b005a008c01080011cc6545c7d680351d2e3b4c04387d516c652ac05386231f4900d601b8033043a008c6eb8001045a03a4178952f0daa26ea019c02d0042002401b936300020ec401991cd217a05f401a83411cc603640188dd3008a0004116800b0762002476990e10fa61f5420587ab16c600e474b80872146527ca6d80a517921ae4217825d0cc21e3c33340398242427201ac00100664734185802d0042002401b936306b6203440887bf0fae1074769810b227243747294033805a008c0108009006e4d8c000822d001600cc693905d05e2427406780f700723b4c3eb8811006a0d6a01cc04526c60d049d08e631f5a3a5c0ef92950c223e92019c02d008a008c0108009006e4d8c000822d00160bbc01983412742398c01880d91da643843ea840b0f6e019c7308ecd02b63ebc20b95171f5900ce01680230042002401b9363006644e49c6800b006b0e6453f403385de000401b90dd00660d6c18594512a7d00ce40688110f7e1f5c20e810b1ca500b60118021001200dc9b18001076200448558009000200dc016821d27423d0a016c0091cba44e4a8b8f711d26021c0228001006e00b420784131ed63d9c1e49340805b00c43c9946b16c60c2ca5590911ecd008e0108009006e000400583b1050e0b7c17083a705460aa40168033004600440864023a2724d8c0118e4d020a3a5c01880d5043a0c2c1ad837301ba20342de87e7025642bc10383f71d4d00ce9b18032805b002401082a9050e00dc9b1802d00673bd47418e51010e36e2016c00900420aa489c860d05460e9c17082df050e00dc9b18001045a002c1d8802d002239747a18e931ee22b6406a8031018a08741858e6128d63b142058082805b18340118e4d020a3a5c755803115b2035410e830b28d612ac1b94023821a36e41a080871cc50086004803726c6002c1d8802100460a1c1d382ab053e0a8c1548035020a034c0168033068236d45108db91e4e001c0c28b531d9900ce306800926c63bec78c821d1b1e034c0cf8db90fb20214a6b81711e2100b69b180331b1e00b2019c3411bae00b66dc80851755008e0108001006e002c1d880411c6a008c01693a1020a545c0698025001200e41a08fad1da61f543eb87b71cc23b3403681451f5e17140198b3506aa058a01cc60d00124d8c77d821d0072012c0368f1f1d7206241898b8f1dd500e678c92950c223c42016c001008238d401180250042002401b800b005a3a0c06995170c4e36ec77d821d00720dcc185831319423ae403691f118c100e6004804b00da3c7c75c8189062620dc9bb402d800201040108037004600b40c2951700124d8c3138dbb1d3201140798ed3253639f47668ee30fa61f64278821d29ae0afc76f907f135d00b602095171d3245e401680f300da3aea016ce9922f23cc402086c9001200b41858f331ffa32842228132805b3a6431391791b763c9c7fe81aa804700941d88009239a05f4657806d0046) (ReplayFast.packedGroup 6 0x15e01d805700fa19e400a86b700fe35fc0b29293073a391203ec03b00ae2b9456892ad154644844c4807e80af00ec3b4805715ca2b440a98b2b255a2a8c89088db0f1201f45938043018501f69568aa32242236c3c482ff11162c946bc92b51511015e00a876926864042026cc7100d100ee3b4803b009a015c037d101012d015e00a807d00ae01bc3b088c9208a01a42cf86b50ed602763b48041268501be3b088d1110a027202bc03b00ae00545108399072a02b456f806f01721a84b58800710ad01f601d80a91a4201f400a87611192411400e915a815301f4026803b0ed202a48808761119241143b1915a815301f4390803b00ae02a48ad89b511b6001c3c491db0ec2495c1ca8ae909962b7a054c01d002901f601d805715d63e9c56b404d8076015c0348c15222231c41ca868b15d20194b338aee8077015c00a803b009a01a403e8c150732082203eca890d260e644e6872515a1013603e803b15a201a48898c71009a2b2a03ec03b00ae1da417a872500d21d8c35a876b11ba236c3c491db007e2bdc94487808077015c8af8177077212842c9803b00fa2b2c8c98a830d264bf203ec69123b62324822915b00fa448497e8a7b15520e744f28129154d01f68ad8a99031e2b5c968839d025100ee00a8257015a45741ce83e102ee12842ba83b922be2b2c54e9121149e237c03e8891007611c202bc0ab152e015c558912111b61e24054803f123e2ad2054d2b514f9015e0558a970d6e02a400a876902d2015c722910080af02a4055876902d2045454b80c1123e293c02b8ab4815702a400a80ab156634841cb928b156a02b614a8068815744ec558816522be1c9455d86790ad902a60548ab3147e2ac2054c0a9004e457c55d40a9952e2ac43c59120814f273403440a5959e38c456840a1968a58cc590409d937e01a2049c1b3005d023e3c28068811b4ad453f4009829a0022045c0ad00110226a838008800f001c004402980520022043c0c9001102160468008810703d4004402f8d9200ba040ca2f001101ce039800880ff0344004407d85d6002203cc4f3001101de3648b8a80eb308c004406d841a0022033d6d300110196319800880c30984004405f9932002202eca3d0011016e4b8800880b32fb400440578702002202ac4a50011013e24b8008809b342c004404b94020022023d3bb0011011645580088087189c00440418c5a002201ec6bd001100ee35d800880731a6c00440378d32002201ac4b50011006e0bb86c900362cb434281650eba232488195d700d100ce05d801a80430084930803900150086010808f0df21c04385867f006a0db43ad8b5b00660efc005803705ce00e654b839914f500de1b5803b006e002401082f122ba00fc01c8aae80670dac1b681b3035e04e42b989b9006614ac21c8591027500ee0038583077d00e655182d1153900de01b803927e600ecb068aa280771694034403980362aba01bc01b155e2a842d38068803749dc1d480cd003607cc00480370f0e16cc0278009003649dc01c8021155a1a1487d8bb10eba1e242be8bbc807300840668c60806f008406692b3006e00545568c57119e21d487d955b176100de5e190fb177900d61828198803700843c3801b03e60ea43be85b3075245acb2f80cd001206c4034801501422c9c0f88ad0803300640d84033887e0222018c1491719009e60a8068803f1e2494488ae803b167c034400980122d2400e837115b24344392801f11924114663876c803f00740048b4915b23e9c561837121a20be40cb91db24ae2bfc1248b3a803b00240138b4915da2b6439290111652007446d878923b60ee457f401d80122d240138ad90e4a40445948aed22be1a1a004c06915b21d5c01385bd036e2aac0048b470e5a007c1ce800107522bb417c819720be2b0c1b292a5070607940d7809d03160074856400995b2009c2de873b14b6059c4c58009075201ac33990c700f1008e01183c2805b43fc0344027802a009c00d8b4908862ca40168b471892082c58e402d804e110c59484d100362d241b881b3001a2b64561872505ea00b40df86550c9e044c1cc92f715220e741d292a9155500b60138ad9001a2b0c17a801b16921c942218b2909a206cc2a6809503d601a466385930932131c3278495074a0e6405e8aab03ba2a42013caed01020034561839505ee2b640138b1d0346060c5948b4921f21344392908c804f2764b0e8b49073a0182012c723124500861d4801e8023042446e400d97a2000408d400994ee07ba003c00705d2009417780010012009c630808f005a00440068ff900ae04641f08062802300b40008009004e023c0128011000e1634018863f08ce04643b180208063163403f402d80020024013808f004a318400382e105da0bbc1f18161001a163408c814a804f009c0038009096e163c14085ee804f001c17780010012023c01384b70b1e17bc21583e2804f00040478011000e00940048c610ab218dc2c685b50b2a32c431f8467004305648104011800205ea006c4b508563162003c001001a1b7c012800718c200443b482e900120084523811700da16dc7b64021801a00043ad800705d200242c8816d2cc24a441c595c10df21c040c9831f011d003636f8025000e318400882e100020024047800d03a650e4855814700d100363b492e0800f))) (q (ReplayFast.packedGroup 6 0x411400d82b518dd00761b281bb0c72008c0f485ca802b004400a800b01ce0e6400e401180021d6c001870f254e153439887550c72070c0d9805101f2544409740038002000c008800d006a008401280010a9a00240d981eb012a008c00580690b260dac1b6844f03820e646388a88804b00042a6800d0012076432e81eb007e06b4b298077024659fa010c003000200440068035002a06cc07c800b00460e641b5836d003a06b4091819b016a16ec083401d94fe04f494c8a88802300040068011000600040048685002a00d400e8b2515ca2c542f885fa803b44b4009800a802b2b1c55c912d15750046001800100121a14953854d0366001e01780690b26335c037400380020024001854d0b52024a001c0010b160f8400680090d0a000c008800700d100465588ab3157e2ae400884a6800f001c0608ad5159e2b2421a8025119d001e7d3872515d22b8c2f884cf1be643fa001cb3f16422b1c5788add0be21cac8f4400180060004003803300c5004e57183951571001e0018007000200cc00a813f003a1a140e38013086a233c43a913514b61b4c3a086c1159206dc03582f71f460e741a540138a7a004a00ec003000200cc003813f007a020401c808303da01847d1839d001603041ca8aef14b6004c1a9868b00fa1b4a009c0c10dde1d02003c001004e01ca000c003003a0084003801d002a00ac009805f077245743428c5716060004468806904f620ec6994013800600745638add00562bc40098b03251602e455780e306f20112009c01d002a1a448ed801311a22abc41d82d5127e00e434f84a900f62cfa015c1cf000e000c00e801500d2002c06f83b922ba00ac58180010eba150c4688b3f107634cc61f402b8d220ee45814007803a000c0038b4b2686140c00580e701be00fc58191db119e21d46294007803a000c003802181ce002a003c015003a000c0188af1000e1a1462b88d1110a00fc58184a900560b0c00082d50da21ab4010402b803a2cb400a8c5711a220ec342803f160612a4b0a80a30b6e00aa003c01d000600c45788ac715ba0bd4003803900f201045578b450b6e02440118067069e0e748b24035802e2cb2018c01d01e22b1a002d2b524ae02c2001c01d0062009c001808b15e1000e1b88031004e001c00e800b000600e492880af000a320449f87e5167d00160038005155e0ebc036829125ae0efa018c0350066009c018800700862ba40428a810016001412f8cec806b00d40198027000e02140058167021900d6019802700e600c4399805d22d60e74003804315de2b6c59e8aad05f21a2c1a58397006d00c6013803d00e600cc0038035008e4764b2b80690b2600c45568b2b22f600de0428a928063009c01a8089073a00c40198007006e2bac17c954f010a2a3a01bc027006200d48ec803d2cae01a4044839d002a001c00280470b261c7c01b803b0e6a00cc2fa804915ca2b7c8bd805515010126100839d000e001401e80330eae05e417c954f068a016c043809f04d610a47938fb322ca1e8498a8e62807700cc54d8a9d05f2553c02a8a7a806f1ac42f9869123b610bc8e988d1119e226c2a285471076210c43a845720f6419c73d80db00920a2c91640358062009c019801500d206dc01d80350d22476c217830311a22b8c58d901b154100d603481b7007a01ac1ce803b0e3e001c00280330eae00d4571890512122c6c57a8aa105f21ac401b820101364d6cb7b861b1d2e45947d4888d017e0d541ab83f51ee60b4a01ac03515fa2a7447388911182172201ac59b0a7200f40198037010e126401a85c9009e230445d88c311221e343c885cd15d606747b98075151d00ee039803315de2c7c5a18aad11ce0f74446818d1ee62c0402a8a928063009c00a8ad700762b3c01880688077009c019803d000e011c8ec965700d2164c54c8ad122f6021453f403180e6413c56d4027804e005200ec015003a009e3428c5711a22214047401d802a00ec013801d00620dc40298ad524ae015c46490450ed201a40fc8c290096038a02bd2571192411434583710ed204340348a67139a456c04e8ad680a70dc43ac876900a6043453f869300ca4d0c05340538ed2019402c934315b6038c28240318062007417c83a106e2009c3ac803b0ed201fcaa7930704920164974891f1f4500c600a803b003a07ec1d0807f167a1a2c37992fc803b00745648027007605e400a876905fe00c403f8adb14b6014c19c8ad714ce456c44588db15aa1e246bc808c80a74ab454c817905fe00c403f8adb0ed24d0c35b8acf1c4a0c72018c5650ed2054c47c82c7159d007600e8031004e1da40924031802a009c01d92ad05fe1c942b281790ed20b1c19c815300d2167c35a8175030e40b443a88db0f12495c3ae92b50ca6015c6bc8a7b1526014c54788eb0402314c83486810061015e00a872502ea21d48ac8b3c806300c47af401d8076005400e8725136a015c57580690d6a1dac46d878924ae01f60218ae880af456c46d878924ae4ad457481571501009e01d805700fa009c5728ad1255a1d843028aa2804f015c013407d86e2015c3b48027012d015e01d805706e201f42a08ad10742293c03f407d86e200543b4867924ce47bc6698acb11b6043494580e30405015e00a807d00ae02a4564405780fa00ec00a92ad00ae2a64054c7252021) (q (ReplayFast.packedGroup 4 0x1aac24c868527a2315a002c003000202640398070800700040018019001200a400380010006006400480050052005c0218b450e3617cc0348ac70aca21fc56e82f5021e2fc454a8593056a003c0ec4009800a0004001801900122b1c56e93430a06054c17a84d1003e22ec39f40098006054c0008003000e0062002c001000600640028009000e054a004c0010052001eb338068800b000400180050aca054c0144005965a0004001801910fe0bfc00288cf10ea21440808b2111a22214268892702f20c2c045801b0676123c5a24003800200340008009002a002c001804d1575000e00580150022000c3878001000e440489681b3002603e40118e430e620db43178642800f002c00a80110002002421a88cf003a03e40038725147e0bd472b8ae4803b06cc000400780160054008800100121a1400e854d000d00760008009086a232482280a48017004406f800a802b004400180010012068c00a8ac701be2bc421a82f7119e18a405040158002068c0048015003a10d44649045005a2b8c7d38ace803b00040d181b300260e54011863b06da2b2431480b705ea2bac6fd8ade802b00040048ab315722ac431484a705f25b2456040118022110c00040118002000c00e8011001200540d981ad01f2008c314836d194a315c09188c9032a) (ReplayFast.packedGroup 0 0x1c00081eb000a000400180990d9a01c2003c00500d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36012 : (runProg 6 (evenMask 217) (s36012,get4 s36012 0) p36012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h79 h91 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36012 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u1 Z4 1)⟩,⟨Z935,Z4502,Z935,Z935⟩,⟨(R Z1813 u103 103),Z5297,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2560,(R Z6549 u94 94),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3775,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),(R (R Z4907 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1974,(R Z5489 u91 91),Z1974,Z1974⟩,⟨Z2753,Z6904,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4076 u15 15) u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),(R (R Z4999 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2208,Z5790,Z2208,Z2208⟩,⟨(R u121 Z2938 121),Z7243,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4242,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1472 u61 61),Z5129,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨Z3263,(R (R Z7500 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,(R (R Z7816 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z4552 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5354,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2646 116),(R (R Z6649 u64 64) u128 128),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z225,Z3823,Z225,Z225⟩,⟨Z1158,(R (R Z4928 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2036,Z5552,Z2036,Z2036⟩,⟨(R u117 Z2789 117),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4108 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,(R (R Z5028 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2234,Z5824,Z2234,Z2234⟩,⟨(R u57 Z3010 57),(R (R Z7291 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4294,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1566,Z5174,Z1566,Z1566⟩,⟨Z2412,(R Z6310 u94 94),Z2412,Z2412⟩,⟨Z3373,(R (R Z7604 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨(R u53 Z1038 53),Z4630,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z5399,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u116 Z2713 116),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z302 u15 15),Z3862,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1181,(R (R Z4947 u15 15) u79 79),Z1181,Z1181⟩,⟨(R Z2077 u103 103),Z5673,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2843 117),Z7076,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4157,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5047 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u42 Z2256 42),(R Z5990 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7420,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z833,(R Z4344 u91 91),Z833,Z833⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5214 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2461,(R (R Z6397 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3424,(R Z7674 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3727,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z4676,Z1088,Z1088⟩,⟨Z1955,(R (R Z5456 u91 91) u103 103),Z1955,Z1955⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6808 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 Z2138 42),Z5704,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2909 u128 128),(R (R Z7157 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),Z5081,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2293,(R (R Z6098 u64 64) u128 128),Z2293,Z2293⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7462,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z897,Z4398,Z897,Z897⟩,⟨Z1735,(R Z5261 u103 103),Z1735,Z1735⟩,⟨Z2495,Z6474,Z2495,Z2495⟩,⟨Z3491,(R Z7723 u46 46),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u1 Z13 1)⟩,⟨Z944,(R Z4522 u103 103),Z944,Z944⟩,⟨(R Z1817 u103 103),Z5306,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2598 116),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u1 Z180 1),Z3782,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1130,(R (R Z4913 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1982,(R Z5494 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2757 53),Z6934,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4087 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5005 u15 15) u79 79) u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2216,Z5797,Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4258,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1495 u94 94),Z5134,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2376,(R Z6218 u46 46),Z2376,Z2376⟩,⟨Z3331,(R (R Z7521 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4600,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5365 u103 103),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2694 116),(R Z6658 u46 46),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨Z1163,(R (R Z4932 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2044,Z5566,Z2044,Z2044⟩,⟨(R u53 Z2808 53),(R Z7023 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4118 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1330,(R (R Z5032 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2238,Z5839,Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4310,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1583 96),Z5189,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2428,(R Z6334 u46 46),Z2428,Z2428⟩,⟨Z3380,(R (R Z7617 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z4648,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,(R Z5419 u91 91),Z1928,Z1928⟩,⟨(R u116 Z2717 116),Z6718,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3873,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1195,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1195,Z1195⟩,⟨(R Z2081 u103 103),Z5681,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2859,(R (R Z7094 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),Z4161,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1361,(R (R Z5053 u15 15) u79 79),Z1361,Z1361⟩,⟨Z2267,(R (R Z6025 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u116 Z3087 116),Z7437,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4354 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5223,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6422,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3430,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,Z4684,Z1098,Z1098⟩,⟨Z1962,(R (R Z5463 u91 91) u103 103),Z1962,Z1962⟩,⟨(R u117 Z2740 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3938,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),(R (R Z4973 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z5724 u103 103),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u57 Z2926 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,Z4198,Z619,Z619⟩,⟨Z1436,Z5087,Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u61 61),Z6122,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,Z7468,Z3211,Z3211⟩⟩,⟨⟨Z905,Z4410,Z905,Z905⟩,⟨(R Z1760 u106 106),(R Z5267 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2503 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,(R Z7783 u46 46),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z4530 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5326 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2602 116),Z6582,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R (R Z4917 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1995,Z5524,Z1995,Z1995⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6941,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4094 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1299,Z1299⟩,⟨Z2221,Z5806,Z2221,Z2221⟩,⟨(R u121 Z2976 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4272 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1499,(R Z5145 u103 103),Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u126 126),Z6234,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3341,(R (R Z7556 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R Z7837 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4610,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u53 Z1879 53),Z5385,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2699 116),(R (R Z6672 u64 64) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u78 Z263 78),Z3837,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1172,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1172,Z1172⟩,⟨Z2056,Z5571,Z2056,Z2056⟩,⟨(R u53 Z2818 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4126,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1337 u94 94),(R (R Z5037 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,Z5847,Z2242,Z2242⟩,⟨(R u121 Z3028 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4326 u91 91) u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1637 96),(R Z5197 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2448 u103 103),(R (R Z6348 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3386,(R Z7627 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z4656,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),(R (R Z5443 u91 91) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4958 u15 15) u79 79) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5688,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2883 u64 64),Z7122,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4168,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1396,Z5065,Z1396,Z1396⟩,⟨Z2276,Z6042,Z2276,Z2276⟩,⟨Z3094,Z7441,Z3094,Z3094⟩⟩,⟨⟨Z865,Z4374,Z865,Z865⟩,⟨(R u65 Z1700 65),(R Z5247 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z6440,Z2481,Z2481⟩,⟨Z3446,(R (R Z7704 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,Z4700,Z1103,Z1103⟩,⟨Z1966,(R Z5477 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2744 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4054 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R (R Z4978 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2189,(R Z5731 u103 103),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7196,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4220,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,(R Z5096 u91 91),Z1447,Z1447⟩,⟨(R Z2321 u61 61),Z6140,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7478 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z914,Z4482,Z914,Z914⟩,⟨(R Z1764 u106 106),Z5285,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6508,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R (R Z7737 u46 46) u94 94),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4542 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5334,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2634 u52 52),(R (R Z6626 u64 64) u128 128),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z213 65),Z3805,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1151,Z1151⟩,⟨Z2030,(R Z5535 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2782 117),Z6976,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z440,(R (R Z4102 u15 15) u79 79),Z440,Z440⟩,⟨(R Z1310 u58 58),(R (R Z5023 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2225,Z5819,Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4286,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u62 Z1518 62),Z5165,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2404,(R (R Z6290 u64 64) u128 128),Z2404,Z2404⟩,⟨Z3355,(R (R Z7587 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4622,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5393,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2706 116),(R (R Z6686 u64 64) u128 128),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u78 Z274 78),Z3858,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1177,(R (R Z4943 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2071,(R Z5659 u103 103),Z2071,Z2071⟩,⟨(R u53 Z2822 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,⟨Z1342,(R (R Z5042 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2248,Z5970,Z2248,Z2248⟩,⟨(R Z3050 u91 91),(R (R Z7410 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z811,(R Z4338 u91 91),Z811,Z811⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5208 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6370,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3415,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3721,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1077,Z4664,Z1077,Z1077⟩,⟨(R Z1950 u46 46),(R Z5448 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2729 53),Z6787,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1212,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z5694,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2897 116),(R Z7131 u94 94),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u68 Z586 68),Z4178,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1410,Z5074,Z1410,Z1410⟩,⟨(R Z2289 u106 106),Z6076,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7447 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,Z4387,Z888,Z888⟩,⟨(R u42 Z1717 42),Z5255,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2487,(R Z6453 u94 94),Z2487,Z2487⟩,⟨Z3472,Z7715,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z4726,Z1118,Z1118⟩,⟨Z1970,(R Z5483 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z384,(R (R (R Z4062 u15 15) u79 79) u91 91),Z384,Z384⟩,⟨(R u57 Z1248 57),(R (R Z4995 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z5742 u103 103),Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,Z4228,Z644,Z644⟩,⟨Z1461,Z5108,Z1461,Z1461⟩,⟨Z2328,(R (R Z6168 u64 64) u128 128),Z2328,Z2328⟩,⟨(R Z3258 u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z919,Z4490,Z919,Z919⟩,⟨Z1782,Z5291,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z7748 u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z5 1)⟩,⟨Z938,Z4510,Z938,Z938⟩,⟨(R Z1814 u103 103),Z5299,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6550 u94 94),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R (R Z4909 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1975,(R Z5490 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R Z5001 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5792,Z2210,Z2210⟩,⟨(R u121 Z2940 121),Z7245,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4250,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1473 u61 61),Z5130,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2345,Z6208,Z2345,Z2345⟩,⟨Z3317,(R (R Z7511 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,(R (R Z7822 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4592,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5356,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2649 116),(R (R Z6650 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z228,Z3826,Z228,Z228⟩,⟨Z1160,(R (R Z4929 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2038,Z5555,Z2038,Z2038⟩,⟨(R Z2805 u126 126),(R (R Z7008 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4110 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,(R (R Z5029 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2235,Z5827,Z2235,Z2235⟩,⟨(R u57 Z3011 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4296,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1568,Z5177,Z1568,Z1568⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3375,(R Z7608 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),Z4632,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u103 103),Z5402,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u116 Z2714 116),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R Z303 u15 15),Z3863,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,(R (R Z4948 u15 15) u79 79),Z1182,Z1182⟩,⟨(R Z2078 u103 103),Z5674,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2845 117),Z7077,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4158,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1351,(R (R Z5048 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u42 Z2258 42),Z6000,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3076 u52 52) u58 58),(R (R Z7422 u64 64) u128 128),(R (R Z3076 u52 52) u58 58),(R (R Z3076 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4346 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5215 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2463,(R (R Z6398 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3425,(R (R Z7677 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,Z4678,Z1090,Z1090⟩,⟨Z1957,(R (R Z5457 u91 91) u103 103),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3898 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,(R (R Z4970 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u42 Z2140 42),(R Z5717 u103 103),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2920 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z595,Z4192,Z595,Z595⟩,⟨(R u96 Z1432 96),Z5082,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2294 u106 106),(R (R Z6100 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7463,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z899,Z4400,Z899,Z899⟩,⟨Z1741,(R Z5263 u103 103),Z1741,Z1741⟩,⟨Z2498,(R Z6478 u46 46),Z2498,Z2498⟩,⟨Z3493,Z7724,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7777,(R u1 Z14 1)⟩,⟨Z956,(R Z4524 u103 103),Z956,Z956⟩,⟨Z1818,(R Z5313 u91 91),Z1818,Z1818⟩,⟨(R u116 Z2599 116),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,(R (R Z4914 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1984,(R Z5498 u91 91),Z1984,Z1984⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6935,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4088 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R (R Z5006 u15 15) u79 79) u103 103),Z1288,Z1288⟩,⟨Z2217,Z5798,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z7261 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4266,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1496 u94 94),Z5137,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2378 78),Z6222,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3335,(R Z7525 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R (R Z7831 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4604,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5370 u103 103),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2695 116),Z6662,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z253 u14 14),Z3830,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1164,(R (R Z4933 u15 15) u79 79),Z1164,Z1164⟩,⟨Z2047,Z5567,Z2047,Z2047⟩,⟨(R u53 Z2809 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,(R (R Z4119 u15 15) u79 79),Z517,Z517⟩,⟨Z1334,(R (R Z5033 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2239,Z5842,Z2239,Z2239⟩,⟨(R u57 Z3015 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4312,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1588 96),Z5191,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2430,Z6338,Z2430,Z2430⟩,⟨Z3382,(R Z7619 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z4650,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R Z5423 u91 91),Z1931,Z1931⟩,⟨(R u116 Z2718 116),Z6725,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3874,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1198,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1198,Z1198⟩,⟨Z2082,Z5682,Z2082,Z2082⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7097 u94 94),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4162,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R (R Z5055 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2273,(R (R Z6026 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3088,Z7438,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z851 65),(R Z4358 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6424,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3441,(R (R Z7686 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1099,Z4690,Z1099,Z1099⟩,⟨Z1963,(R Z5473 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2741 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4049 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1224,(R (R Z4974 u15 15) u79 79),Z1224,Z1224⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z5725 u103 103),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z2927 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4206,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1438 96),(R Z5088 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6126,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z908,Z4418,Z908,Z908⟩,⟨Z1761,Z5277,Z1761,Z1761⟩,⟨(R Z2504 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3503,(R (R Z7731 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R (R Z7786 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R Z4532 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),Z5331,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,(R Z6585 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z207 65),Z3792,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1141,(R (R Z4918 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1998,Z5526,Z1998,Z1998⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6945 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4096 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1300,Z1300⟩,⟨Z2222,Z5807,Z2222,Z2222⟩,⟨(R u121 Z2981 121),Z7273,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4280,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1505,Z5158,Z1505,Z1505⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,⟨Z3351,(R (R Z7560 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4612,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),Z5386,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2703 116),(R Z6674 u46 46),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z264,Z3839,Z264,Z264⟩,⟨Z1174,(R (R Z4938 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2067,Z5572,Z2067,Z2067⟩,⟨(R u53 Z2819 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4128,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R (R Z5038 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u42 Z2243 42),Z5849,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3036 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4328 u91 91) u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1638 96),Z5200,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6350,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3390,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3712,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1069 117),Z4658,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1946 u46 46),(R Z5445 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3878,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z4959 u15 15) u79 79) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z5689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2891 116),Z7123,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u68 Z580 68),Z4170,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,Z5066,Z1398,Z1398⟩,⟨Z2278,Z6052,Z2278,Z2278⟩,⟨(R u116 Z3098 116),(R (R Z7443 u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z882,(R Z4378 u103 103),Z882,Z882⟩,⟨(R u65 Z1703 65),Z5250,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R (R Z6445 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3469,(R Z7708 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,Z4706,Z1105,Z1105⟩,⟨Z1967,(R Z5480 u91 91),Z1967,Z1967⟩,⟨(R u117 Z2745 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4056 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1235,Z1235⟩,⟨Z2191,(R Z5734 u103 103),Z2191,Z2191⟩,⟨(R u121 Z2931 121),Z7197,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4222,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1448,(R Z5099 u91 91),Z1448,Z1448⟩,⟨Z2322,Z6150,Z2322,Z2322⟩,⟨(R Z3237 u61 61),(R Z7479 u46 46),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z915,Z4485,Z915,Z915⟩,⟨Z1765,Z5286,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6524,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7804 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z4544 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5336,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2635 u52 52),Z6634,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z4923 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2031,(R Z5536 u103 103),Z2031,Z2031⟩,⟨(R u117 Z2783 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4103 u15 15) u79 79),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1311 u58 58),(R (R Z5024 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2228,Z5820,Z2228,Z2228⟩,⟨(R u57 Z3001 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4288,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5166,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨Z3357,(R Z7589 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R (R Z7847 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4624,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),Z5396,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2707 116),(R (R Z6688 u64 64) u128 128),(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z277,Z3859,Z277,Z277⟩,⟨Z1178,(R (R Z4944 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2072,(R Z5660 u103 103),Z2072,Z2072⟩,⟨(R u117 Z2833 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4146 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1343,(R (R Z5043 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u42 Z2253 42),Z5974,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3052,Z7415,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z814 1),(R Z4340 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5210 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6372,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3417,(R (R Z7659 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3722,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1079,Z4670,Z1079,Z1079⟩,⟨Z1951,(R Z5449 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2731 53),Z6790,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),Z5697,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z2898 116),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z587 68),Z4180,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),Z5076,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2290 u106 106),(R Z6086 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z890,Z4390,Z890,Z890⟩,⟨(R u42 Z1720 42),Z5257,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2489,(R Z6454 u94 94),Z2489,Z2489⟩,⟨Z3475,(R (R Z7717 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),(R (R Z4904 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1971,(R Z5485 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z6886,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R (R Z4996 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R Z5744 u103 103),Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,Z4230,Z645,Z645⟩,⟨(R Z1469 u61 61),Z5109,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2334,Z6174,Z2334,Z2334⟩,⟨(R Z3259 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z922,Z4492,Z922,Z922⟩,⟨Z1787,Z5292,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6533 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R (R Z7763 u46 46) u94 94),(R u1 Z9 1)⟩,⟨Z941,Z4512,Z941,Z941⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6553 u46 46) u94 94),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨Z175,Z3778,Z175,Z175⟩,⟨(R Z1128 u94 94),(R (R (R Z4910 u15 15) u79 79) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1976,(R Z5491 u91 91),Z1976,Z1976⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6931 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4085 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z5795,Z2212,Z2212⟩,⟨(R u121 Z2941 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4254 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1485,Z5131,Z1485,Z1485⟩,⟨Z2346,Z6210,Z2346,Z2346⟩,⟨Z3321,(R Z7512 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R (R Z7826 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4594,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5359,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2665,(R (R Z6652 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z249 u14 14),Z3827,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R (R Z4930 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2039,Z5559,Z2039,Z2039⟩,⟨Z2806,(R (R Z7015 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z493,(R (R Z4112 u15 15) u79 79),Z493,Z493⟩,⟨Z1328,(R (R Z5030 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2236,Z5831,Z2236,Z2236⟩,⟨(R u57 Z3012 57),(R (R Z7319 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4298,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1571,Z5179,Z1571,Z1571⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨Z3376,(R (R Z7611 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z4634,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z5407,Z1924,Z1924⟩,⟨(R u116 Z2715 116),(R (R Z6708 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨Z304,Z3866,Z304,Z304⟩,⟨Z1186,(R (R Z4949 u15 15) u79 79),Z1186,Z1186⟩,⟨(R Z2079 u103 103),Z5676,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2847 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4159,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1355,(R (R Z5050 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),Z7428,(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4348 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5219 u91 91),Z1659,Z1659⟩,⟨Z2472,(R (R Z6400 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3427,(R (R Z7681 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3730,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1093,Z4680,Z1093,Z1093⟩,⟨Z1959,(R (R Z5459 u91 91) u103 103),Z1959,Z1959⟩,⟨(R u117 Z2738 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3914 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2145 42),(R Z5718 u103 103),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2921 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,(R Z4194 u91 91),Z599,Z599⟩,⟨(R u96 Z1433 96),Z5084,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7465,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z901,Z4402,Z901,Z901⟩,⟨Z1744,(R Z5264 u103 103),Z1744,Z1744⟩,⟨(R Z2501 u128 128),Z6484,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3495,(R (R Z7726 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R (R Z7781 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R Z4526 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5319 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2600 116),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R u1 Z192 1),Z3786,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1134,(R (R Z4915 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1986,(R Z5500 u91 91),Z1986,Z1986⟩,⟨(R u53 Z2759 53),(R Z6936 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4090 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1291,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1291,Z1291⟩,⟨Z2219,Z5801,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4268,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1497 u94 94),(R Z5141 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2383 78),Z6224,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3337,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7833 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5372 u103 103),Z1871,Z1871⟩,⟨(R u116 Z2697 116),(R (R Z6669 u64 64) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1165,(R (R Z4934 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2052,Z5568,Z2052,Z2052⟩,⟨(R u53 Z2810 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4120 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1335 u94 94),(R (R Z5035 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2240,Z5843,Z2240,Z2240⟩,⟨(R u121 Z3026 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4314 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1594,(R Z5193 u91 91),Z1594,Z1594⟩,⟨Z2433,(R (R Z6345 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3384,(R (R Z7622 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3707,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z4652,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z5424 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2721 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3875,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4164,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z5057,Z1367,Z1367⟩,⟨Z2274,(R (R Z6028 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u116 Z3092 116),Z7439,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z859,(R Z4366 u91 91),Z859,Z859⟩,⟨(R u65 Z1694 65),Z5227,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),Z6426,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3443,(R Z7691 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,Z4692,Z1100,Z1100⟩,⟨Z1964,(R Z5474 u91 91),Z1964,Z1964⟩,⟨(R u117 Z2742 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4050 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z5727 u103 103),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 Z2928 57),Z7191,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4210 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1439 96),(R Z5094 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6130 u94 94),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7475 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z911,(R Z4470 u103 103),Z911,Z911⟩,⟨(R Z1762 u106 106),Z5278,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u128 128),(R Z6494 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3505,(R Z7735 u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z7787 u46 46),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z4536 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),Z5332,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R (R Z6597 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1143,(R (R Z4920 u15 15) u79 79),Z1143,Z1143⟩,⟨Z2001,(R Z5533 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2763 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4098 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R (R Z5021 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2223,Z5810,Z2223,Z2223⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7277 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4282,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u62 Z1507 62),Z5161,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,(R Z6254 u94 94),Z2402,Z2402⟩,⟨Z3352,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R (R Z7841 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4620,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u53 Z1887 53),Z5390,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u116 Z2704 116),Z6678,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u78 Z268 78),Z3840,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1175,(R (R Z4940 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2068,Z5576,Z2068,Z2068⟩,⟨(R u53 Z2820 53),Z7038,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4130 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1339 u94 94),(R (R Z5039 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2244 42),Z5856,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u121 Z3037 121),(R Z7392 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4334 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1640 96),Z5201,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2450 u79 79),Z6358,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3412,(R (R Z7631 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3713,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1070,Z4660,Z1070,Z1070⟩,⟨(R Z1948 u46 46),(R Z5446 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2726 53),Z6779,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3879,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2121 121),Z5692,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2892 116),(R Z7124 u46 46),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u68 Z581 68),Z4174,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1403,Z5069,Z1403,Z1403⟩,⟨Z2285,Z6054,Z2285,Z2285⟩,⟨(R Z3101 u128 128),(R Z7445 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z885,(R Z4380 u103 103),Z885,Z885⟩,⟨Z1706,Z5251,Z1706,Z1706⟩,⟨Z2484,(R (R Z6446 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3470,(R (R Z7711 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1968,(R Z5481 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z6878 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4058 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R (R Z4993 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,(R Z5735 u103 103),Z2193,Z2193⟩,⟨(R u121 Z2932 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4224,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1450,(R Z5101 u91 91),Z1450,Z1450⟩,⟨Z2323,(R Z6154 u46 46),Z2323,Z2323⟩,⟨Z3256,(R (R Z7482 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z916,Z4486,Z916,Z916⟩,⟨Z1771,Z5288,Z1771,Z1771⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6529 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,(R Z7742 u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7812 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4550 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5339,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R Z6638 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3808,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z4925 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2032,(R Z5539 u103 103),Z2032,Z2032⟩,⟨(R u117 Z2785 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4104 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1313 u58 58),(R (R Z5025 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2230,Z5822,Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z7287 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z758,Z4290,Z758,Z758⟩,⟨Z1553,Z5171,Z1553,Z1553⟩,⟨Z2407,Z6298,Z2407,Z2407⟩,⟨Z3359,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4626,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z5397,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2709 116),(R Z6690 u46 46),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨Z1179,(R (R Z4945 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2073,(R Z5662 u103 103),Z2073,Z2073⟩,⟨(R u117 Z2834 117),Z7071,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4148 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,(R (R Z5044 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u42 Z2254 42),Z5978,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),Z7417,(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4341 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5211 u91 91) u103 103),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3418,(R (R Z7666 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1084,Z4672,Z1084,Z1084⟩,⟨Z1952,(R Z5451 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2732 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1215,Z1215⟩,⟨(R u121 Z2128 121),Z5698,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2901,(R (R Z7144 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),Z4186,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),Z5079,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2291 u106 106),Z6092,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7460 u64 64) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z892,Z4393,Z892,Z892⟩,⟨(R u42 Z1726 42),(R Z5259 u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2491,Z6462,Z2491,Z2491⟩,⟨Z3485,(R Z7719 u46 46),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),(R (R Z4905 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1972,(R Z5487 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4066 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R (R Z4997 u15 15) u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2202,(R Z5746 u103 103),Z2202,Z2202⟩,⟨(R u121 Z2936 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4234,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1470 u61 61),Z5112,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨(R Z3260 u128 128),(R Z7491 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z924,Z4494,Z924,Z924⟩,⟨Z1793,Z5294,Z1793,Z1793⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6538 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R (R Z7755 u46 46) u94 94),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨Z942,(R Z4520 u103 103),Z942,Z942⟩,⟨(R Z1816 u103 103),Z5303,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2585 u58 58),(R (R Z6554 u46 46) u94 94),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,(R (R Z4912 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1981,(R Z5493 u91 91),Z1981,Z1981⟩,⟨(R u53 Z2756 53),Z6933,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4086 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z5796,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z7251 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4256 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1487,Z5132,Z1487,Z1487⟩,⟨Z2347,Z6214,Z2347,Z2347⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7827 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4596,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z5362,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2693 116),Z6654,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3828,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1162,(R (R Z4931 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2040,Z5560,Z2040,Z2040⟩,⟨(R u53 Z2807 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4117 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1329,(R (R Z5031 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2237,Z5838,Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4302,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),Z5182,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,(R Z6333 u46 46),Z2418,Z2418⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z4638,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,Z5414,Z1925,Z1925⟩,⟨(R u116 Z2716 116),Z6716,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R Z328 u79 79),Z3868,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1189,(R (R Z4951 u15 15) u79 79),Z1189,Z1189⟩,⟨(R Z2080 u103 103),Z5680,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2857 u103 103),Z7089,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z561 4),Z4160,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R (R Z5051 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2261,(R Z6014 u46 46),Z2261,Z2261⟩,⟨(R u116 Z3086 116),(R (R Z7433 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4350 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5221 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6410 u94 94),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3428,(R Z7682 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1096,Z4682,Z1096,Z1096⟩,⟨Z1961,(R (R Z5461 u91 91) u103 103),Z1961,Z1961⟩,⟨(R u117 Z2739 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3915 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2151 42),(R Z5721 u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2922 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z618,(R Z4196 u91 91),Z618,Z618⟩,⟨Z1435,Z5085,Z1435,Z1435⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R Z7467 u64 64) u128 128),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z903,Z4406,Z903,Z903⟩,⟨Z1750,(R Z5265 u103 103),Z1750,Z1750⟩,⟨Z2502,(R (R Z6489 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3498,(R Z7727 u46 46),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z7782,(R u1 Z18 1)⟩,⟨Z966,(R Z4528 u103 103),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5320 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2601 116),Z6581,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R (R Z4916 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1990,Z5523,Z1990,Z1990⟩,⟨(R u53 Z2760 53),Z6940,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4092 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1294,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1294,Z1294⟩,⟨Z2220,Z5803,Z2220,Z2220⟩,⟨(R u121 Z2974 121),(R Z7268 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4270 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1498 u94 94),(R Z5142 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2389 78),(R (R Z6232 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3339,(R (R Z7538 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7836 u64 64) u128 128),Z35⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z5383,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2698 116),(R (R Z6670 u64 64) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u78 Z262 78),Z3835,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1169,(R (R Z4936 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2055,Z5569,Z2055,Z2055⟩,⟨(R u53 Z2817 53),(R Z7031 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z523,Z4122,Z523,Z523⟩,⟨(R Z1336 u94 94),(R (R Z5036 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z5846,Z2241,Z2241⟩,⟨(R u121 Z3027 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4322 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5194,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2439,(R (R Z6346 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3385,(R (R Z7626 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3708,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z4654,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1940,(R Z5428 u91 91),Z1940,Z1940⟩,⟨(R u53 Z2722 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1205,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1205,Z1205⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5687,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2882 u52 52),(R (R Z7117 u64 64) u128 128),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u68 Z574 68),Z4166,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5059,Z1394,Z1394⟩,⟨Z2275,Z6036,Z2275,Z2275⟩,⟨(R u116 Z3093 116),(R Z7440 u46 46),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z864,(R Z4368 u91 91),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5228,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6434 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3445,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,Z4698,Z1101,Z1101⟩,⟨Z1965,(R Z5476 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2743 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4052 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z5728 u103 103),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7194,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4212 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1444 u91 91),(R Z5095 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6134,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7476,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z913,Z4480,Z913,Z913⟩,⟨(R Z1763 u106 106),Z5281,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2506 u128 128),Z6501,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3528,(R Z7736 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7790 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z970,(R Z4538 u103 103),Z970,Z970⟩,⟨(R u4 Z1836 4),Z5333,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2632,(R (R Z6598 u64 64) u128 128),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z4921 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2003,(R Z5534 u103 103),Z2003,Z2003⟩,⟨(R u117 Z2780 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z436,(R (R Z4100 u15 15) u79 79),Z436,Z436⟩,⟨Z1305,(R (R Z5022 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2224,Z5817,Z2224,Z2224⟩,⟨Z2999,(R Z7279 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4285,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u62 Z1509 62),Z5162,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2403,(R Z6278 u46 46),Z2403,Z2403⟩,⟨Z3353,(R (R Z7577 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,(R Z7843 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4621,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u53 Z1888 53),Z5391,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u116 Z2705 116),(R (R Z6685 u64 64) u128 128),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u78 Z269 78),Z3854,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1176,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1176,Z1176⟩,⟨Z2070,(R Z5656 u103 103),Z2070,Z2070⟩,⟨(R u53 Z2821 53),Z7042,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4134,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1340 u94 94),(R (R Z5041 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2245 42),Z5859,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3039 121),(R (R Z7396 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4336 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1649 96),Z5207,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6362 u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3413,(R (R Z7642 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3719,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1076,Z4662,Z1076,Z1076⟩,⟨(R Z1949 u46 46),(R Z5447 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2728 53),(R Z6783 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1211,Z1211⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,(R (R Z7127 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),Z4176,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1404,(R Z5073 u91 91),Z1404,Z1404⟩,⟨Z2287,Z6074,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7446 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,Z4386,Z887,Z887⟩,⟨Z1712,Z5254,Z1712,Z1712⟩,⟨Z2485,(R (R Z6448 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3471,Z7713,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨Z1969,(R Z5482 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2748 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4060 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R (R Z4994 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5737 u103 103),Z2194,Z2194⟩,⟨(R u121 Z2933 121),(R Z7205 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4226,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1453,Z5107,Z1453,Z1453⟩,⟨Z2325,(R (R Z6166 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3257,(R Z7483 u46 46),Z3257,Z3257⟩⟩,⟨⟨Z917,Z4488,Z917,Z917⟩,⟨Z1773,Z5289,Z1773,Z1773⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z4551 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5352 u103 103),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2645 116),Z6642,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3809,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1157,Z1157⟩,⟨Z2033,Z5551,Z2033,Z2033⟩,⟨(R u117 Z2786 117),(R Z6995 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4106 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,(R (R Z5026 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2233,Z5823,Z2233,Z2233⟩,⟨(R u57 Z3003 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4292,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1564,Z5173,Z1564,Z1564⟩,⟨Z2409,Z6302,Z2409,Z2409⟩,⟨Z3372,(R Z7601 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),Z4628,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1914 117),Z5398,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2710 116),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z1180,(R (R Z4946 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2076,Z5672,Z2076,Z2076⟩,⟨(R u117 Z2836 117),Z7075,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4156,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,(R (R Z5046 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u42 Z2255 42),Z5982,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),Z7418,(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4342 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5213 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2459,(R Z6386 u46 46),Z2459,Z2459⟩,⟨Z3422,(R (R Z7672 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3726,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,Z4674,Z1087,Z1087⟩,⟨Z1954,(R Z5453 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2735 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R (R Z4967 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2131 u106 106),Z5701,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z2904 116),(R (R Z7151 u64 64) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z590 68),Z4188,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),Z5080,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u106 106),(R (R Z6097 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7461,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z895,Z4394,Z895,Z895⟩,⟨(R u42 Z1729 42),(R Z5260 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2493,Z6468,Z2493,Z2493⟩,⟨Z3489,(R (R Z7722 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1125,Z1125⟩,⟨Z1973,(R Z5488 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z6902,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4068 u15 15) u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),(R (R Z4998 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z5789,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z7241,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4238,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1471 u61 61),Z5114,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2342,Z6188,Z2342,Z2342⟩,⟨(R Z3261 u128 128),Z7495,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,Z4498,Z926,Z926⟩,⟨Z1805,Z5295,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6546 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,(R Z7756 u94 94),Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36012 ok36012)
