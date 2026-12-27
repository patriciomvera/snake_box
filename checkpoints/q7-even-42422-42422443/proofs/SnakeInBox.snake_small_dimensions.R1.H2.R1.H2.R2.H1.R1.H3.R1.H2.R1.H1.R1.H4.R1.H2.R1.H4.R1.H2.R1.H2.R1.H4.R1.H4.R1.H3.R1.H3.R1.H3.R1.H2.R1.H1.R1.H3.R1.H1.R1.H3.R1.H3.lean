import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s14428 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 118756785979406) (lf 1138821) (lf 1138821)) (lf 1126003273486385306) (lf 1121531563521802424) (lf 927837192293302316)) (node (node (lf 1171471) (lf 13289095238) (lf 1171471) (lf 1171471)) (lf 121509793849485) (lf 8926167068) (lf 123159933468762)) (node (lf 120409073868947) (lf 1558296054712647754) (lf 123159933149274) (lf 123158994042956)) (node (lf 12550774955) (lf 614443) (lf 119852807913500) (lf 136354476015706))) (node (node (node (lf 303109) (lf 12349243412) (lf 303109) (lf 303109)) (lf 8338874188302428700867) (lf 3375389) (lf 1026922981165400108)) (node (lf 11879587985) (lf 1513254010118275088) (lf 94566925893676) (lf 126456320278580)) (node (lf 88521357615247) (lf 139103322218715) (lf 12483543068) (lf 136353804664918)) (node (lf 103915728511117) (lf 1958063) (lf 927836091842150444) (lf 1044959918052671508))) (node (node (node (lf 1384583) (lf 120956614574106) (lf 1384583) (lf 1384583)) (lf 8486466157489772093574) (lf 3227993) (lf 1117019162968637484)) (node (lf 10000416900) (lf 102762974726248130400632852) (lf 125356003598436) (lf 16913268788)) (node (lf 12013838499) (lf 1876195) (lf 15033810972) (lf 927853679062138956)) (node (lf 11879686313) (lf 2007251) (lf 125356540674148) (lf 1859772))) (node (node (node (lf 11476770955) (lf 107764488994884) (lf 11476770955) (lf 11476770955)) (lf 13758980291) (lf 3359091) (lf 16644522158)) (node (lf 10805780631) (lf 1777753) (lf 16912957573) (lf 126456051843156)) (node (lf 8486322021408760414342) (lf 131407277777095) (lf 16644489244) (lf 1135024767666667598)) (node (lf 1107986675685277862) (lf 16712114405) (lf 15033679956) (lf 87970326118412)))) (node (node (node (node (lf 1138823) (lf 96767761874964) (lf 1138823) (lf 1138823)) (lf 12685099180) (lf 2056411) (lf 1026916384095633452)) (node (node (lf 113811198828687) (lf 108864805060676) (lf 113811198828687) (lf 113811198828687)) (lf 990904631520952460) (lf 15033475100) (lf 125359359377508)) (node (lf 981886983952621714) (lf 121510733373595) (lf 125359359041636) (lf 113262180597838)) (node (lf 11745452171) (lf 1958091) (lf 16912121884) (lf 138555109883994))) (node (node (node (lf 1351813) (lf 9932767252) (lf 1351813) (lf 1351813)) (lf 1026930679425286276) (lf 3375413) (lf 7896125292435443646508)) (node (lf 12013707411) (lf 6107619411) (lf 981879285692973100) (lf 1035940071326974004)) (node (lf 87971601793174) (lf 138553499295962) (lf 125354929586204) (lf 136354073100378)) (node (lf 846771849111306380) (lf 16040927409) (lf 1026915283644481580) (lf 124809066578008))) (node (node (node (lf 1384581) (lf 1441952) (lf 1384581) (lf 1384581)) (lf 7047159881) (lf 3473755) (lf 16644423732)) (node (lf 118207768879251) (lf 1540279456911474758) (lf 16912859143) (lf 16644522166)) (node (lf 55528894308389) (lf 1876069) (lf 12214239260) (lf 136353132740684)) (node (lf 12550856883) (lf 2023635) (lf 927853684028194892) (lf 15235334214))) (node (node (node (lf 13624270987) (lf 1507504) (lf 13624270987) (lf 13624270987)) (lf 14698537163) (lf 3219847) (lf 981896880630480972)) (node (lf 12416393365) (lf 123709622509769) (lf 981896877879017548) (lf 123159933534298)) (node (lf 11879653543) (lf 131407143297191) (lf 119859250413596) (lf 1026938369496236116)) (node (lf 1107986125593821334) (lf 16712130743) (lf 123159933337690) (lf 101166882062348)))) (node (node (node (node (lf 1204363) (lf 828752501322055700) (lf 1204363) (lf 1204363)) (lf 16912982188) (lf 139105000128700) (lf 1035922479140732972)) (node (node (lf 7600842271574581174406) (lf 14496235600) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 113813078204559) (lf 16644104220) (lf 16913465518)) (node (lf 51129237069845) (lf 9224362949183415074970) (lf 136354743754852) (lf 117660227125332)) (node (lf 59926403915789) (lf 2056395) (lf 138553095569436) (lf 1022407284762116108))) (node (node (node (lf 581639) (lf 990879889287249946) (lf 581639) (lf 581639)) (lf 56630687948871) (lf 3342663) (lf 963864884029325356)) (node (lf 14161207443) (lf 14698569923) (lf 136350985658412) (lf 136353266909236)) (node (lf 123705863954585) (lf 123709890961569) (lf 123156845395996) (lf 16644833466)) (node (lf 792729753094504590) (lf 1949872) (lf 11678236756) (lf 1022424878559035428))) (node (node (node (lf 1646737) (lf 120958896832604) (lf 1646737) (lf 1646737)) (lf 14564270277) (lf 3424613) (lf 119858982666330)) (node (lf 118209782210711) (lf 118211661586583) (lf 15033475124) (lf 981896881167351884)) (node (lf 8412490009117514285188) (lf 107598678076771388835266596) (lf 119852807651356) (lf 1117012568046256204)) (node (lf 12550824083) (lf 1859795) (lf 138552156602444) (lf 720657313635139596))) (node (node (node (lf 1155085) (lf 1540280) (lf 1155085) (lf 1155085)) (lf 8043708269824413548682) (lf 11678031900) (lf 117659421818964)) (node (lf 14564139161) (lf 136903762043033) (lf 123159127842894) (lf 125359359443044)) (node (lf 12416524453) (lf 9076870067985174806694) (lf 16912957468) (lf 138553095569492)) (node (lf 136351858475176) (lf 136905775456441) (lf 125359359246436) (lf 12349177868)))) (node (node (node (node (lf 1597587) (lf 103366442254356) (lf 1597587) (lf 1597587)) (lf 14161584323) (lf 3260681) (lf 981884785868357676)) (node (lf 10805715087) (lf 130855776895118) (lf 12483543175) (lf 16644489268)) (node (lf 1279072873654468620) (lf 51133398294557) (lf 16913465479) (lf 16912957524)) (node (lf 103915728511147) (lf 7315693613) (lf 136354743484444) (lf 124805308383252))) (node (node (node (lf 1630343) (lf 103366442303514) (lf 1630343) (lf 1630343)) (lf 127008023044291) (lf 3244369) (lf 1026943871886327852)) (node (lf 29139004497941) (lf 51133264076821) (lf 112161864065100) (lf 123159932780596)) (node (lf 123156108132496) (lf 15101264032) (lf 12483674140) (lf 138553767444580)) (node (lf 1071952929991475342) (lf 1666395640378834994) (lf 15033679924) (lf 1859768))) (node (node (node (lf 7379454317793767374980) (lf 13154648132) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1663051) (lf 3457383) (lf 12483674196)) (node (lf 7896026205551489900678) (lf 1108004270019068054) (lf 112162400936012) (lf 138552291016782)) (node (lf 100617059360931) (lf 1099004218327990436) (lf 16911859740) (lf 138555109769292)) (node (lf 1387172460461588500) (lf 7852564565) (lf 1026933975342153806) (lf 84671790792716))) (node (node (node (lf 774698310208405636) (lf 990910677626093656) (lf 774698310208405636) (lf 774698310208405636)) (lf 51132727140365) (lf 12214902812) (lf 16912859220)) (node (lf 120407194820755) (lf 1008925627905540248) (lf 16644087892) (lf 138553767411812)) (node (lf 15637881001) (lf 16712016101) (lf 138552155930652) (lf 1008926177660452950)) (node (lf 103916399648923) (lf 136905641107641) (lf 138553767215204) (lf 81373390077966))))) (node (node (node (node (node (lf 1204357) (lf 720660612706942996) (lf 1204357) (lf 1204357)) (lf 9224218816401005428890) (lf 1121531562716496056) (lf 95669055029292)) (node (node (lf 9961593089371192508422) (lf 1540176) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 120960038027460) (lf 9060384796) (lf 1026940573485662298)) (node (lf 120409073868939) (lf 1558296054712582170) (lf 1026940570734198874) (lf 1035940076964331596)) (node (lf 11611234443) (lf 1630362445313294378) (lf 15033073692) (lf 138553499271258))) (node (node (node (lf 565253) (lf 12617678868) (lf 565253) (lf 565253)) (lf 1613893) (lf 3522845) (lf 136351925501996)) (node (lf 1543675923) (lf 1728595) (lf 100067101941804) (lf 16644522036)) (node (lf 88521357582479) (lf 139103053766861) (lf 112160789856284) (lf 138552827920470)) (node (lf 846773498580123812) (lf 16040911055) (lf 94568603877420) (lf 15234940950))) (node (node (node (lf 1646727) (lf 11007164452) (lf 1646727) (lf 1646727)) (lf 8486466157489704943750) (lf 3277145) (lf 112161863598132)) (node (lf 10201768068) (lf 102762974726246480931749908) (lf 16644423813) (lf 12483739732)) (node (lf 12013854883) (lf 1892579) (lf 125356003328028) (lf 1117005970976391244)) (node (lf 11879686289) (lf 2007219) (lf 12483543124) (lf 1022425980218163268))) (node (node (node (lf 13624254603) (lf 108864000622662) (lf 13624254603) (lf 13624254603)) (lf 14698520779) (lf 3424627) (lf 16912957614)) (node (lf 12416393367) (lf 12691760790363645214744) (lf 16912957575) (lf 16644489300)) (node (lf 8486322024707362447494) (lf 131407277777063) (lf 16912924700) (lf 1008926177123582030)) (node (lf 1107986675685277846) (lf 16980549861) (lf 16644292692) (lf 990879888347725836)))) (node (node (node (node (lf 1204359) (lf 103364831641620) (lf 1204359) (lf 1204359)) (lf 138551150198956) (lf 2056379) (lf 136351120195628)) (node (node (lf 6420178585566483398790) (lf 13153992772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 120960037978252) (lf 15033491484) (lf 16644833454)) (node (lf 981886983952621706) (lf 1126020867820241098) (lf 126458870685798) (lf 1026933977221201998)) (node (lf 12550758563) (lf 1958059) (lf 136353803845660) (lf 138553767755876))) (node (node (node (lf 1613957) (lf 120956211920916) (lf 1613957) (lf 1613957)) (lf 1026932878448541828) (lf 3424565) (lf 8486421102795223040044)) (node (lf 14161191059) (lf 14698602707) (lf 123156846125100) (lf 136353132675124)) (node (lf 87971601793166) (lf 1135030266232520908) (lf 16644292636) (lf 138553096355930)) (node (lf 97318524510351) (lf 1949928) (lf 136350985863212) (lf 124809335013468))) (node (node (node (lf 1646725) (lf 12617973920) (lf 1646725) (lf 1646725)) (lf 13490512069) (lf 3539291) (lf 16912859188)) (node (lf 100615985504407) (lf 1540278906820018198) (lf 112159112134708) (lf 16912957622)) (node (lf 55528894341157) (lf 57731139018789) (lf 112155286732828) (lf 138552155996236)) (node (lf 12282388643) (lf 2023603) (lf 112160789921868) (lf 1859664))) (node (node (node (lf 11476885643) (lf 1540272) (lf 11476885643) (lf 11476885643)) (lf 13893197963) (lf 3383707) (lf 113261375291470)) (node (lf 14563877013) (lf 136904298930391) (lf 123158993608780) (lf 1026940574022533210)) (node (lf 12416524455) (lf 135805189808295) (lf 15033909276) (lf 136353803845716)) (node (lf 136901614297257) (lf 16577781943) (lf 1026940572411920474) (lf 103365905317900)))) (node (node (node (node (lf 1335435) (lf 7231862348601457147924) (lf 1335435) (lf 1335435)) (lf 4765294659) (lf 139104999932092) (lf 918834391085056044)) (node (lf 1140973581) (lf 131405532684431) (lf 16912523292) (lf 119858981978164)) (node (lf 51129237069837) (lf 1126020317460381850) (lf 138553767010404) (lf 15033909332)) (node (lf 1351139264859291684) (lf 1663147) (lf 125359358771228) (lf 124807187365900))) (node (node (node (lf 1171591) (lf 10738679834) (lf 1171591) (lf 1171591)) (lf 98530627489893313900199942) (lf 3440973) (lf 136350985257004)) (node (lf 12013756563) (lf 14698569875) (lf 138550008913964) (lf 117653516222516)) (node (lf 123705863954577) (lf 15101296856) (lf 136350984929308) (lf 16913268922)) (node (lf 1071953480082866342) (lf 1900720) (lf 15033811102) (lf 124805576261668))) (node (node (node (lf 1384601) (lf 1540256) (lf 1384601) (lf 1384601)) (lf 15638012101) (lf 3457381) (lf 15033876654)) (node (lf 6715326495144419672198) (lf 135804116066455) (lf 125353251864628) (lf 138552156799052)) (node (lf 1026913085091496068) (lf 128108474179749) (lf 15032811548) (lf 1135026966555738188)) (node (lf 837769598262853778) (lf 1859763) (lf 113260301549646) (lf 7305577262904345001996))) (node (node (node (lf 42334217805837) (lf 972885284000301124) (lf 42334217805837) (lf 42334217805837)) (lf 1679437) (lf 11678048284) (lf 119858445107284)) (node (lf 7969822190145161576596) (lf 136904298930377) (lf 119855693643860) (lf 126458871070822)) (node (lf 15637749925) (lf 1908841) (lf 112155823800348) (lf 16644833364)) (node (lf 136351858475160) (lf 136905775325369) (lf 16644833438) (lf 12617613324)))) (node (node (node (node (lf 1597603) (lf 882806691967041556) (lf 1597603) (lf 1597603)) (lf 13624729795) (lf 3326223) (lf 123157517533228)) (node (lf 11879456911) (lf 130855776862350) (lf 15033680007) (lf 16912924724)) (node (lf 10478164980977407000588) (lf 51133398229021) (lf 94568603549724) (lf 123159665131606)) (node (lf 97318390292621) (lf 7315497005) (lf 138553766739996) (lf 1022407285298987028))) (node (node (node (lf 79791760605869320014184452) (lf 12349292570) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 127008023109831) (lf 3424597) (lf 136354475638828)) (node (lf 46732801187861) (lf 48933972254741) (lf 11678031956) (lf 136354072313908)) (node (lf 1008894837821472912) (lf 123709823844512) (lf 112161863598108) (lf 136354878406758)) (node (lf 11879702701) (lf 2023669) (lf 16644292660) (lf 2056376))) (node (node (node (lf 1812062219) (lf 120957017227344) (lf 1812062219) (lf 1812062219)) (lf 6107537483) (lf 3457387) (lf 117660227846230)) (node (lf 1253401) (lf 9076770979996205891734) (lf 125356540469348) (lf 117659958689876)) (node (lf 127005338427555) (lf 1612345848116297798) (lf 12214501404) (lf 963883575726997582)) (node (lf 101717107957927) (lf 7852564533) (lf 138552290820174) (lf 96767761809420))) (node (node (node (lf 918813498284261508) (lf 14497022040) (lf 918813498284261508) (lf 918813498284261508)) (lf 51132458639373) (lf 12214919196) (lf 981902378188619862)) (node (lf 102815008776331) (lf 1117015867454570648) (lf 16912523348) (lf 927853685907243084)) (node (lf 1400875) (lf 16712016073) (lf 113255335444508) (lf 8412697199984778100822)) (node (lf 103916399583387) (lf 136904835801273) (lf 138553901432934) (lf 101166882078734))))) (node (node (node (node (node (lf 1335429) (lf 84672327663636) (lf 1335429) (lf 1335429)) (lf 1126002723126591642) (lf 1121530463204868280) (lf 981880387821846572)) (node (node (lf 113810124972175) (lf 14497054808) (lf 113810124972175) (lf 113810124972175)) (lf 112713499443340) (lf 117656804573212) (lf 136354073002074)) (node (lf 837756402512576650) (lf 12765561280206010400794) (lf 1026940570868416602) (lf 136353133576268)) (node (lf 11745452195) (lf 1958115) (lf 126450682986524) (lf 1117018066544001114))) (node (node (node (lf 1155205) (lf 8117450179329202356244) (lf 1155205) (lf 1155205)) (lf 55531042086981) (lf 3440941) (lf 138550948757548)) (node (lf 10134659219) (lf 5839167571) (lf 918828890909671468) (lf 16912957492)) (node (lf 87421577519247) (lf 139103322218701) (lf 10603888668) (lf 123159933567066)) (node (lf 792728653582860428) (lf 16040911023) (lf 981879287370694700) (lf 15235219616))) (node (node (node (lf 1187973) (lf 12349472928) (lf 1187973) (lf 1187973)) (lf 4899528773) (lf 3359067) (lf 119858445107252)) (node (lf 1237015) (lf 1761367) (lf 16912859141) (lf 117660227911766)) (node (lf 8338730055520019054755) (lf 1859779) (lf 16644423708) (lf 963882476215369804)) (node (lf 797232803100295312) (lf 2056439) (lf 15033909406) (lf 15235317828))) (node (node (node (lf 10403045515) (lf 12349472848) (lf 10403045515) (lf 10403045515)) (lf 13758980235) (lf 3252619) (lf 927853685101936716)) (node (lf 14563877015) (lf 1549287205854838808) (lf 112159112200268) (lf 136353804632150)) (node (lf 7046766631) (lf 135805324288199) (lf 12482936860) (lf 1117012568180473934)) (node (lf 9076626847213796245654) (lf 16712130791) (lf 16912728148) (lf 10738565132)))) (node (node (node (node (lf 1335431) (lf 990879888884596756) (lf 1335431) (lf 1335431)) (lf 16912982202) (lf 139104664395965) (lf 927836086473228332)) (node (node (lf 7600770206283894702214) (lf 120959433146436) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 44535523106831) (lf 125353251864604) (lf 16913268910)) (node (lf 981886983751221386) (lf 1126020867820241050) (lf 16644833413) (lf 136353267793998)) (node (lf 12550758539) (lf 1859787) (lf 138552827101212) (lf 16913465568))) (node (node (node (lf 122887) (lf 12617695254) (lf 122887) (lf 122887)) (lf 1026932878649892996) (lf 3350935) (lf 927836086876094508)) (node (lf 10403111059) (lf 14430134467) (lf 1026915281966759980) (lf 113255335444532)) (node (lf 87971601760398) (lf 138553297944780) (lf 16912728092) (lf 125359359475812)) (node (lf 97318524477583) (lf 15973810352) (lf 12483674270) (lf 1859744))) (node (node (node (lf 1253521) (lf 120958628397148) (lf 1253521) (lf 1253521)) (lf 14564270279) (lf 3514795) (lf 12483739822)) (node (lf 118208171548823) (lf 119311441748119) (lf 8926167092) (lf 927853685638807628)) (node (lf 125905424130211) (lf 107598678076773038304280644) (lf 5637570588) (lf 8043744298613848326220)) (node (lf 12282388627) (lf 2056419) (lf 981896879556739148) (lf 15235481688))) (node (node (node (lf 13624369291) (lf 107764757495876) (lf 13624369291) (lf 13624369291)) (lf 14698504387) (lf 10604306460) (lf 123159128162382)) (node (lf 12416458905) (lf 123709622509721) (lf 1026932874152804428) (lf 136354073067610)) (node (lf 15637749927) (lf 9076870068535266394310) (lf 126456320278556) (lf 123159932780628)) (node (lf 136901614297241) (lf 16577650871) (lf 136354072871002) (lf 103366442188812)))) (node (node (node (node (lf 1597579) (lf 101166882127892) (lf 1597579) (lf 1597579)) (lf 13356277955) (lf 1139548161054572732) (lf 927841590339813420)) (node (lf 5435957263) (lf 130855776895174) (lf 16912539676) (lf 15033876532)) (node (lf 51129237020685) (lf 1810525) (lf 138553767026788) (lf 126456320278612)) (node (lf 1351139264859291660) (lf 1126030763894587562) (lf 16644833308) (lf 1022425976460066828))) (node (node (node (lf 1237127) (lf 101166882177050) (lf 1237127) (lf 1237127)) (lf 118210990497987) (lf 3457357) (lf 1117010366875484204)) (node (lf 14161240211) (lf 981902380672499858) (lf 11678031924) (lf 981902372551442484)) (node (lf 88521290481808) (lf 123709823844512) (lf 11677368348) (lf 1035953271103864932)) (node (lf 1071953480082866318) (lf 811059) (lf 113260301500468) (lf 15235055652))) (node (node (node (lf 1646745) (lf 107762877595716) (lf 1646745) (lf 1646745)) (lf 15638143177) (lf 3506533) (lf 16644489390)) (node (lf 7895918115861830975622) (lf 1108004270019068102) (lf 16644087860) (lf 123159128227918)) (node (lf 1026915284316102788) (lf 1099005867797004484) (lf 125351036878876) (lf 136354475901004)) (node (lf 1387172460461703188) (lf 1728691) (lf 981897979068366926) (lf 81373255860236))) (node (node (node (lf 112711552835723) (lf 990899682509815876) (lf 112711552835723) (lf 112711552835723)) (lf 51132727140421) (lf 8925904924) (lf 15033811028)) (node (lf 1269787) (lf 136904298930329) (lf 15033475156) (lf 16644833462)) (node (lf 12416589993) (lf 15638257893) (lf 123158993141788) (lf 16913268820)) (node (lf 136351858360472) (lf 136905641238745) (lf 16913268894) (lf 8117450174931155845132)))) (node (node (node (node (lf 7158066364012550996100) (lf 972878684514615316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 14161600707) (lf 3195157) (lf 1026920782142144556)) (node (lf 10805715085) (lf 1071970524325265550) (lf 16912728199) (lf 113262180548660)) (node (lf 1279072873654419468) (lf 51132995575837) (lf 10603626524) (lf 1026938375267713110)) (node (lf 103915728511141) (lf 1958119) (lf 136354877718556) (lf 1022424877485293588))) (node (node (node (lf 1187975) (lf 12617728026) (lf 1187975) (lf 1187975)) (lf 8486430125394151096454) (lf 3490133) (lf 1117018063456993324)) (node (lf 83418980732527781374738436) (lf 51132995510293) (lf 15033811077) (lf 138553095569460)) (node (lf 123156108083344) (lf 827491) (lf 11677630492) (lf 138553901662310)) (node (lf 11879702697) (lf 2056437) (lf 112162401140812) (lf 124807724630084))) (node (node (node (lf 9597722763) (lf 1310800) (lf 9597722763) (lf 9597722763)) (lf 6107553867) (lf 3285391) (lf 119859251101786)) (node (lf 1677910037) (lf 1108004270018969750) (lf 16912924805) (lf 119858981978196)) (node (lf 127005875364007) (lf 1612345848116297766) (lf 119858981978140) (lf 1026933971449708622)) (node (lf 101717107957911) (lf 7852433461) (lf 117658348077140) (lf 103364831576076))) (node (node (node (lf 918828891447050372) (lf 14765457500) (lf 918828891447050372) (lf 918828891447050372)) (lf 100344827939107644646129676) (lf 112159112134684) (lf 136353804566614)) (node (lf 120407194820747) (lf 1117012018962432152) (lf 123159664713814) (lf 112162668970060)) (node (lf 11745468587) (lf 16712016041) (lf 136353266909212) (lf 1117012568717344854)) (node (lf 1126003273486450858) (lf 1121531563521933528) (lf 16913465502) (lf 12617629710))))) (node (node (node (node (node (lf 1597573) (lf 738678309751390228) (lf 1597573) (lf 1597573)) (lf 139100906021037) (lf 2072827) (lf 123156980662316)) (node (node (lf 113810124955787) (lf 14765490268) (lf 113810124955787) (lf 113810124955787)) (lf 120960038027404) (lf 119855693643804) (lf 138553096257626)) (node (lf 981871590588432522) (lf 121510733439131) (lf 138553095921754) (lf 138552156831820)) (node (lf 12550791339) (lf 2056431) (lf 16643686428) (lf 1117019166055645274))) (node (node (node (lf 1220741) (lf 108861583835156) (lf 1220741) (lf 1220741)) (lf 918844288368394372) (lf 3457325) (lf 7600977387255553949740)) (node (lf 10403094675) (lf 6107603027) (lf 94566926155820) (lf 963882476215304244)) (node (lf 720663361889681550) (lf 123160135155916) (lf 15033679900) (lf 1035947773545726042)) (node (lf 846773498580123788) (lf 16040714415) (lf 123156846329900) (lf 124807724400708))) (node (node (node (lf 1253509) (lf 120958091526236) (lf 1253509) (lf 1253509)) (lf 5973352521) (lf 3440987) (lf 15033810996)) (node (lf 1252013892092182534) (lf 48934106488855) (lf 16912859269) (lf 15033909430)) (node (lf 1351717) (lf 1859747) (lf 16912859164) (lf 1035940071327039564)) (node (lf 1466419) (lf 2023651) (lf 16644522142) (lf 124807857963078))) (node (node (node (lf 11476787339) (lf 120958628528220) (lf 11476787339) (lf 11476787339)) (lf 13893198019) (lf 3449251) (lf 112161863663692)) (node (lf 10805780629) (lf 1549287205720621080) (lf 112159246417996) (lf 138552827887702)) (node (lf 11342766245) (lf 128108608413863) (lf 117660227125276) (lf 1117018065738694734)) (node (lf 1107986675685179542) (lf 16712130775) (lf 138552827691094) (lf 90169349013516)))) (node (node (node (node (lf 1597575) (lf 10738630676) (lf 1597575) (lf 1597575)) (lf 138551150198956) (lf 139105000128732) (lf 963864884029063212)) (node (node (lf 7600842263877932630150) (lf 118760544075846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1504245711217672206) (lf 16644087836) (lf 138553901564006)) (node (lf 15944730714125) (lf 1126020867820175514) (lf 16913268869) (lf 138552291049550)) (node (lf 24741897609229) (lf 1859755) (lf 136354072313884) (lf 138555109965924))) (node (node (node (lf 188423) (lf 103364831690778) (lf 188423) (lf 188423)) (lf 1630279) (lf 3547567) (lf 1117005968828907564)) (node (lf 12013723795) (lf 14430134419) (lf 1035922481221517356) (lf 1026933971449659444)) (node (lf 87421510402190) (lf 138553499295948) (lf 95669054701596) (lf 126458871103590)) (node (lf 131403519221903) (lf 15973810352) (lf 113261375897678) (lf 138001327095844))) (node (node (node (lf 1384593) (lf 1507488) (lf 1384593) (lf 1384593)) (lf 15638012103) (lf 3375461) (lf 12215238740)) (node (lf 118208171532435) (lf 119311441649815) (lf 119855693643828) (lf 112162400534604)) (node (lf 774711505958748292) (lf 107598678076773038304280612) (lf 117653515960348) (lf 1117010369022967884)) (node (lf 12550824099) (lf 2056403) (lf 136353133346892) (lf 15235514460))) (node (node (node (lf 7453250302387237781643) (lf 118759873773656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 14698504331) (lf 94566925828124) (lf 138552290951246)) (node (lf 14563942553) (lf 136903762043081) (lf 1035940073407561804) (lf 138553096323162)) (node (lf 11879653541) (lf 9076870068535266394278) (lf 16644522012) (lf 136354072313940)) (node (lf 101717040758936) (lf 136905775456473) (lf 138553096126554) (lf 990893082487259148)))) (node (node (node (node (lf 1335443) (lf 103365905383444) (lf 1335443) (lf 1335443)) (lf 13624713411) (lf 3449251) (lf 100067101540396)) (node (lf 9731956877) (lf 1071970524325265550) (lf 11678236807) (lf 125356540198964)) (node (lf 1279072873654468628) (lf 51133398294605) (lf 16913465477) (lf 16644522068)) (node (lf 11068532857727317475340) (lf 7315693645) (lf 16913268764) (lf 15234875406))) (node (node (node (lf 1368199) (lf 103365905432602) (lf 1368199) (lf 1368199)) (lf 118211393151171) (lf 3457359) (lf 1117012565898772524)) (node (lf 7748434236364146507923) (lf 51133264076869) (lf 12483674245) (lf 136353803845684)) (node (lf 123156108132504) (lf 15101296800) (lf 12215238684) (lf 136354744189028)) (node (lf 1071953480082833550) (lf 679987) (lf 119857371365428) (lf 16845865144))) (node (node (node (lf 1646761) (lf 990899680899203140) (lf 1646761) (lf 1646761)) (lf 1044953874296258756) (lf 3359079) (lf 16912924846)) (node (lf 7896026202252887867526) (lf 972895731106496662) (lf 16912523316) (lf 136353267761230)) (node (lf 1368103) (lf 1099005867797004452) (lf 16643424284) (lf 138553499156556)) (node (lf 11363716796102272647188) (lf 9224480056518695862450) (lf 123159128031310) (lf 720660612170072076))) (node (node (node (lf 112711552868493) (lf 13154844740) (lf 112711552868493) (lf 112711552868493)) (lf 44535388872717) (lf 9060122652) (lf 16644423764)) (node (lf 102815008776339) (lf 1117015867454570696) (lf 125353251864660) (lf 16913268918)) (node (lf 15637815465) (lf 16712016103) (lf 136353132675100) (lf 16913465428)) (node (lf 103916399648939) (lf 136905641238713) (lf 136354743959652) (lf 120955675049996)))) (node (node (node (node (lf 172037) (lf 990893083024130068) (lf 172037) (lf 172037)) (lf 14161633475) (lf 3211543) (lf 136351657066540)) (node (lf 11879456909) (lf 44535523155985) (lf 95669055430700) (lf 15033909300)) (node (lf 88521357615255) (lf 123709890977997) (lf 12215107612) (lf 1035945574522470486)) (node (lf 97318390243469) (lf 1958095) (lf 94568603615276) (lf 15234924564))) (node (node (node (lf 1253511) (lf 8117450182627737239578) (lf 1253511) (lf 1253511)) (lf 8486466154191170060422) (lf 3424599) (lf 1135032461966475308)) (node (lf 83572884127876) (lf 102762974726248130400632900) (lf 15033811079) (lf 16644833332)) (node (lf 11208532131) (lf 843875) (lf 119858445107228) (lf 16913465530)) (node (lf 11879702673) (lf 2007267) (lf 12215107668) (lf 15235252304))) (node (node (node (lf 10403029131) (lf 14765260892) (lf 10403029131) (lf 10403029131)) (lf 13893214411) (lf 3482023) (lf 15033909422)) (node (lf 5972893717) (lf 1108003719927611542) (lf 15033909383) (lf 15033876564)) (node (lf 8486285992611741450374) (lf 1612345298024710182) (lf 15033876508) (lf 136353266958414)) (node (lf 828762948696850582) (lf 16980582645) (lf 119857371365460) (lf 882793497290637324))) (node (node (node (lf 918828891648401540) (lf 13154877508) (lf 918828891648401540) (lf 918828891648401540)) (lf 121509793849541) (lf 113258757996572) (lf 138552827822166)) (node (lf 120409073901723) (lf 1794139) (lf 123159933132890) (lf 963882482926272588)) (node (lf 11611234467) (lf 9150634525732254580904) (lf 117653516222492) (lf 1035951074228093018)) (node (lf 1126003273486450842) (lf 1121531563521933496) (lf 95669054767148) (lf 107761669537806))))))
set_option maxRecDepth 524288 in
private def p14428 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe6c1c0491b8072246a48bc033122d0f1601a83c48693101c1a441b582fa06d203cc09f00f122fe01c88be91930e9c46448cd880e2332055c409015505460b38150915f05b4457415f806e057a0b0c03702c108fe01c823e848700e4121423d807208f2120c0390481224e01c889282c700dc0b14895806e2252187c409061d0c36204830c86271024189430b88120c2a188c409062101f6012807c80f7009403d4145868e0512110c3450441030601380c0811f00cc04740a5804e029206ac03501a9035e01a80d681b300d406c409180660242045c03301150236019808c80ff009403f40bf804e02fa069c03501a50d5e1a0835686df0d0c1b7436d86860db20a7c029029d0556014815482a700a40a942278056089a115c02b045508a60158228845b00ac11641fd881607f20ffc40b03fd080620582008407102c101435986820d6220ac4070829104e20384128823101c208440f880e103a47bc40911ed236e01b88da924f022c033806980d20e52492c3d7016e247a491c38f031a062c1eb8921855a0abc00e491f871e0e3403788ce923b087c13880110569246e10d823c92330efc1e383fc922f01a404644dd8686057426e490d87c20d041ab83ff02e2243248ac3e106f20ff216ec1c905b923e61f3839f06860ddc47c421d843a244e01c82d692230d1c1c78153034920fe0e184b28ea707b441f440587ce0b641e08400843b0f9c16b82d9043a08f2201c403077610123a5c0ef0279118e17984628b2316442bc874b06321d4a487c0e501c61002486c3fd07fe03c40f7490b85ea0ce2484c39f04be0a62480c825002e02b40af81e8907f07ac02c482987d20df40f583fe8ff320a43fc828d104d209601a803703d11e2e18e82250f151fd6004800b020d16462c8831d06361dc22c8c589062e16423c5c825107e043c3fa40cb87d207b406581e28eaf0e7c232451387820b34200442788be109a270c2310f910a6e1cf829a89bb0ddc1f2875689af06641ca44c786ee1eba259c39f076110de22f843688a31f74087882e832700ac1aa8513098e241c3c5834908a2064c26e44519202131a212c3311175064e259839906e60cf426b83db069e11442338425032605ec27081c9042207f2480c907096600ac1aa89010a25241e0128029037605f40d2490587160ec2481c385075524060a584d6840b06ac10248ff87421eee0c381b88f5f0e741d5478b898e0e841d54757873a0dba28ac3e705d60ff21aac34107c20de41aa43498692102c270445388be114a282c0e300b10b3e167812c89c7033416c44698f6e1074200446385ea016220ec0ed0f150e1e234841c86930e1c1a483b088331e0c3ab83170ee90f1607280d2824f043409343bd87b6119c23183b88693145420c8505078a102c1de87bb08020d240f686ca86930df4205834909c601621a4c3490816070c10581550c4a1a940a587ae8f7714541fd87ba8f6f03bc3c5c0a100b114561c383aa88330e1c20c844186f20eaa20cc505070e1064220817506fa0eb2282c38708cb0dec1d54441870e11041d8444387f60ce2220c41908820e1c289851500b202841d583fb0885106620c87b6888311941bc844088cb0f141de83fd01e20ffa220c3c5077a110407680f108870ce43c5444188020bd43c544398a0a140c02c441988160832173c2e7007700ec20c844285430a842208465087123f601981b8821703c402c41098216004408441b583760e840da48fb83a2073c46a413b814204ea21fc467087d116622f845891f308ec1b648f3881623ca461c33f118523de1c683d1062123d6118835a91e707f41e1841091e305d40fa48ef80e6089413e445b87420ec21c1c45b0705235e20583d5039e074446b831291db0ac400e48eb83922312465c25b119523a60c3839491cf23541ca48e581120a62222c46b0889238e1cf83aa916b0e7c45a48e1881607240fe42fb881607240ff42f785ee015417d48df82ee07120f9c40b03e50b761f680d103d10b5e16e83c905ad09ae135826700390d7e19f835e91bb097c45a48db86860d1c0af48d98816081246bc26d0039235613282610039234e00c810691a301b410f80b50039233e1a28347003910d622f8434919b0c9420948cb854e0c5c180445d86821172464c089118f061c0da48c587da03440f141f381fe07ca461c23106bd23061c1844908be116a22ec3e306ad106622e8418917f085411e48bd8052059c09f81529177028409e4079804a068403c40ab85560c32054c0ab01520f5a0c4c3a100f2018c0c483949173009c061413987d604e245bc3cb07aa0b52457c367049e22ba0a8c13f02a122d62058181072922ce12f8394915f00dc45748b184c60e52457c161003608fa456c0ed026922ae01c824f00b122a60d18432914f027409a4433804a01e21c0c14b0701105e20383e30821029605280c087030c7411283d900e60cf41a88451082e065e2128433032e0e0413e48a5809a0be244bc2ab0812225c189826d04790ace1598312914708dc00e41978736065a44cc33d07b60e6444c48a181a20b6244fc34106a922761f683d69137102444b419780e6065a44cc14b06a1225e13481f385560c4a0f8c1f300a607c244ac1c9039e05821b8c07302310ace15882b3003904e61a183a502ba0dc209bc137009a04e2449c21b0485) (q (ReplayFast.packedGroup 6 0xbac16b49cd813e2242036c3e705bd01ae036806b072922ce1cf88b285670acc080801c88bf097c48481ab0136117a4e5c3df128527261e083c9080106de16b83e706b60b520d8c1b7071606c24e3c1c91261023604c808c93430274448c05f0865223e1ea89a080df060c037480190022244146888e938b0f24051c3c107f900be051802e9303165c18c8774816b02d44c049c180a6013c09a405b849a0162016c05b005926ce078879e86c70d8c1d0815e933b094c1144961849e08fa452c0f107f6095417e47b5813a01ea06ec09d086502f610a824b044d00be06e80bd005d1ea608f896081ab02bc06a47a380ba025c03d479f82f207d23b4c00300160162149c001001201620b3c06100c60e5209fc167027d00b6146802c8523025c21941af85220a4c1ca41ab835606bc1ca415380a2013c114801b02a50e1e02888a4817b0e1c05e406780ce06ac04746b3835a057c009808e89e30f8c0a9401f877e007c2084457834606a404f807a805f028c017408b80ba022a14fc009007a01ea0a4c05d011d007e3dc801f0f52037e1c283fb0755007e00f8339136500ee027804d03e900c602a805703e9007e1df89b31382115c3dc80ed026a26f4103894309fa1f34018803b003e1f2a01dc343068a08fc02b84f103e900c61e883bf133a10740f8401f86820d141158385078e0e341e8829505aa27141a083450456007c3cf87c90f6a037c018803b058e1e8c0918797051a1c2201dc2470e8a1acc3b4875b02920a7c01d49c58f8a270e15d879e93830cc42074457808a115a4dfc0e71171029e05380c0937b0d041a389b89377004405f493d878e0f4416c47a9870a0d041a183ab0762070412a837e8f4f021414c43978a260b02063c397044a031a285c7a705761ea223bc341068a08a223ac1c3076111ce23a847700b111c6238847300b113f607488b889e30f1c1df893c89c303f407c88ce853b0f1c1c2838d07a20d0c01a80330072142c16f829d09fa138427849b982e2054a4dbc385076126d63e487cd058e1e8a4d9c2070cbe0e144d8c1bb076126be0bc81ee88af013c050809d08ad0b8e1df840e807700ec17149ad842a08a21b5c26905310b4e16882d307ad0d9e1b3836b07f904fe09f814e913f027c21941fd839e062c0fe417386b205cc44f49ab813e0a124d4c035006604ba4d3c0ff0a8a26824d2c9490405268e131831f061d268607f894911b115161ea854492930e4c0c5818d056523d6050874a91af0f7c4b245478a8211ac2a34897867e23d23d7c3df08211516189826f11ad150e15582d48a7f0fa429d453d83e603fc1c988d88a77102c4a4453984d20a5229bc16f038911ae23583df0a8914d61ba87ae88d711ac2a2452f82620bb419c446b928614ec29e846b044608941aa854288d7250c29d846b073614bc4b2853888d7103c190853f062a14f44a1853b04b60a9c29a8301112e1124170845308d60fa429b446b8a6a24541fe846b0a85267e0998338933b0f9c17583fd080205e416c841d121e07ba4cdc45308912666129822c8a6b14f41ee8534885b0df40c9805881930fd41f783d68163005c00880c912f902be05880af07ad106e216841a932f0e940d9499587120a124c9c281072926460e581ee931f073c0c58202931b039c05f436186c20a4c11e498b87260a1a4c4c24f06ce22cc11e498780ae01540f7498581da04f24c1c24f04810dbe1c4828683cf0fac1d2815d06dd077e0f383cb03bd02ce059805f03f204324c0c0b307ad25fe02f807a914709a41894813924225f416a80cf1145008e1f481e080430aac16c401f803e008c010881292fb248416c497b87aa0b62165c22f059525e60c0897912c9227620581c9113903ae07588b892f30f0c101497780e604724bac1c912dd25ce04e807e883f038406c4091813202421c3c387083d25c605d81d492df061c46c496d81760b0a210c445084125ae05a82b5002a041a4b4c3df07f9259e49181fc92cb081c208496382ba07a24b0c0ad01a91136226815f0026041a4afc14703b125260e483d687b70b844a4434f82960f6c1a7495d87be10024adc1cb02bd25660be839492af07e41eb495584d60e521d1c25f04770e8c11d495380ba00724a8c09d0509253e07080d2929b0184219494b81da0162494c263125108ee11d829492930dcc1fe49478026074a4a2c0bb022d250e192840e928304d419c493f87c6103a49ec24d049e0ff249dc225112d24461ef891104aa100249cc019047924de0ba81ee926b0b2421f8446926703a405f4931830e07f2230c39708c1225e18b8897119511561f1889e811b019404642bf8662100a063c0c7057e10ee21d8454925f0c8c207492d886e1122495c25b060124a618f830a924f05bc0aa491187be0ffa480c2a7114309741804897857e144e218844688d70dcc063446785560c2a230c225018d117e019892688af0d04488444d839a24020c4c02503110ace20482b2887b00e444b435d867e0d7220ec3ed11410d6e1e48512840b102c102434d82ea1072061c0250185031e19e834c81070cfc1ad402f805e031a016c02d010502f600f80bc846700c411943b988d60ee2217c46b08ad108e21784228877113421e438388be0e0a215c467085510c6233843a885b10b421843b988c20ee21a7c33d069d0d4619e83508703) (ReplayFast.packedGroup 6 0xb74475816b02be01141f688f906ee28344c282eb0146107211dc00505ba23ac0b581c901a225bc46c815f07260114000812f0476023a0a8c151138e127a0a8c151113a12c423781c90a7a12a407a82a305ba055c06883ed042212ac4e589cf07fa12941b3837313ca12bc224845906b9054647582dd01a20d044fb8151095a00ac01384b1094211bc25380bb0f3a1e6c1a587a107f624f2496c37b06fa016247fc3bb07821d52473c8970ad91e061908a328ee70e7c01c803304be0a5a1b6c37706d91d5601a803905bd016e01c805a8e63055c50e41d5854e0f740ea46f584ba28c4496828e8d7f0dcc44b468b88421cc231dc34306820dfa188c92f04c60c8c18845f3839e062c46c459582ce01e2136c25b04d9143621581d8842f0984474417383fa23a44988217078605ca210c9a30c76143434586f5039225d407a85950be628444fb87810d7e23a412c826d0eaa239c3b980a711fe02ec090880e84db0c6c181842106e10886136822083af0f7405d81d69347268c103878c9347060447086f4911b017c00e473d8812268a39dc31907711cd609480650259138e1c5806100f20ec2176c3c107760bb4271472f813606b4503408d82420232393c32d066d069e084897f0302069a1b5c32d06650c5e1cf836a85870a9c112831705851c7e1e083bb05bd1c5613183128e070de41d946a1817601cc08d456d8e5e1cf438a89e70e3e223439382a90e760f7c4e5840f0e060c54465856d088e10c439a8a3701761a8251bc2c307ba1a8239ac223044a0d5439a488d8e5e1cf450283210e060ac449f856d0e6a1c54115831d044a22324f3c73b0e5e0bac1f389e7122a1cd24f3c73d0e2a1a8439789e707be1cea4f3c3d91286103c3818315064208942b687270176232c15389e7088d28d616b81230535005e0098017021903661eb80b5060e0432057c0d901a60f9c0574a3387be103a4ebc1a11399065e039839b032d080e03e89d7031a080a47dc96f07a623ec4744a3185522282474c40b11d123ce0c588f29163102445840b1807e02c24fdc40713f527de1c789f688c30f64230434f87320d3a226c207089905060a089b8945f22ac02c85eb80660a6a2e6c67f0d1e08c433745a58b9a17ac1c085a486df0a1c145836f04c226741d54955873e2552516c321082528ae0be83a1037606ca514c1bb0965279618d89e4861b0c341e0840e944f0ba419c43ad87120eb2512c1810389280e501840e941f0e7c22f44298816080c1e988b2817f002c01f80be877302ec41543b5802e04120eac0bb07720752055c2ab062602ac131832e83ab10a40ea438384c6283a0c8c0ff0a8a14f20c7c3b5031e06441c14a2380d60432510c05f0f69287e155889c8a270b042898300943b02040dc4a1b811204b24eec9c703fa057a233c26308cd095e11582568d6705a435949b193ba0dd402c41cd874226c20e5c1cb039928661128856942f265c1d8491b85be093448d4a1587861052509c9990755284607f896e940b098c5024a0f8646119a506c12d0252019404748e7806e102c1d08975030e056407b89f711cd23a61d088e892b30e844ac498193021e0a505c24f05ad282616c82d7055a08f2503c1690389117e22f84b2940b0c8c4978a0387820c2a080c1030202233a4f9c9f311b128060fd839493ff097c14249fd844a1cb24b3c20712cd0ae603582b893f7007c4ac49f984a208b21bac02b00520d6204ac2a70129079e1ba81e693ef0f1c0e489db01f6209407b88ce93eb0fb449149f383020842010c2eb07ce00824f8c21104010c461e0831093df043c3f1436d87ca0db24f6c393034927ae07a8974815302a406049d5839627524f3c4310585268e15583d681e70bb407941cd839a0072476c22905150ae605a810c82370ae4210811a903f268c49480fd01f223b215cc31713cd0ade15c82b7103d27a6153831904ba0c12439c015003204121a8c31706a100ee01d88ac832b01cc1cd8194903b014c02681c4903705d40e242bd822a214215cc81f05720af443942b790360adc40e435187b208941a889e7854e279612d830490df059c03d4457903221bc15d886c8353115c02f81a886a3266c1a849e384be23924cbc09f00fd258e1c4828291a70944114484582e627741134815802a234a3f4c05100aa04d2061c835022604443f488450186205211cc0390472007243cc16b02bd21d6050813482bb05744cb43eb87d6258a40fc879103e0aec43a49e1806a00cc09649df843e0ad2479c1cf11e623624eec17300ae094c0a7835682e70d640b9814e93b7072446c49d9837623220a4c39f04be242414a829102920a12472c3a711c9275e02f807c810b021414d49a581fe26924eac18502b205124e9c5870e9201cc31942b1856209b4185498f84c624a41e88394917b23cc4c741a3874205f40dd81b3117a068a4d6c2ab0839259e0c088e0916b09a445a48f38026005c083444d830223ca0b1c44d02c510b61bd842c9277102c4b349238816248a058c047016102561ec893a805b0254016436382da0d8a359c09b0d650d86127836092f3081c4bc40c381ce030a148c05d0521052612589ac812f025c0a448bf849622fa0a8c02902a127461d380890371042e0ba810a87c3015c02883a1038901a61f0835680cf026c047806700d10ebe1cf83ae939f))) (q (q (ReplayFast.packedGroup 6 0xc6c180400387ca000c1bb822f07fa0b8416444e1880e0e741ca41cb8e6a072a26dc3e705d624520cbc431032d136626688e289ab04c4099805889a70de447144d187ce150a000c00109fd133e00084ee88e7000423944cd800224b202dc00100b5132e00088fa8987000451744c1800225520e5c001039506460008190897b00044fb44bb8002207a25cc001134d12de00089a485670004159410b8002042a25ac001111d12c60008948895b000427044ab80021512254c0011025129e000897c894b000449044a38002248a250c0011249127e000891e891b0004468448980021d4a231c00108c511a60008468890f00043db434d80020d32135c00104d5120600088d488fb0004455401d8002007202cc00100b111e61e5840088e30bac19942c38262242a0b4c4f10821019e0b4806684bf097c3d3424587b20b0a109c2450425085e1a2821682370c6c08d445f87ba25c221cc409131d0ef6000825502ee1eda1bac21913390406000810111ed0db63f1885b04ee215a036c039006a0aac03642979196266c230408b91c612cc12f839f068a0d0c287896104460a5c4ff89ab011606ec14842958002238c2598177073e097c484829508be026c12788ab077e0f441e3863b05e2243c16c41eb83d6008a10dc00107920ff44e481791295064e0ef895b03c5060e04483a70f7504fe00081010e79041e00a8019021901d60c180750349012e07181ee8093000402c810b02ee0ffa023c37900d1011610d89608053000401a8504804f16143ff4001804e00040838029097a272c25c4029804e041c1ef802906ea000402380450092012c25b84c108e212ec4b28381093d041e00084c28053000425a40278326145a012c39f0a71001e18c890080070e741b64001877a064c01283bd008e0114013802906ea00044e58509120e12ac09e848909a2052c2504001877a0f7c4838a33082210e4275832109b211f4252837509da0ef41ef8025004e000c000800700520fa42658209029602ec083879b027e0ad429d4439877a0f7c2088a33062a241c1ba8025008e01140018001000e0124025847909020c841048975020e03d409f82b50a7e143c11284ad09a6123435084388903241c1ba8481004911e61de8a33120e0dd4012847906421206244850909560e042684479920e0dd401284790952140c2438381099d11e61de8a33062a241c1ba802504b6232c224843508f2128c26d802b873623ba012c4f5005613dc1de84cd120e129c0a584fb004a00a44e584e5090201cc3f3402b80560ef2247c3e506ee0ff21dec4b10a2e0ef4024804709aa07d40a58027005213e424780bb10210ef61ba8510867b0cf41de4775901a27bc41844b1920e12c2015c02b06a9031e1ec80c68e77089444c437587c60dd2083c10712e91ace01b803507aa0f240f445eb806e00cc1c9838903710da601c85ea835b03dc0e8896e80cf06b40d786b306d2019a38ac19b12991b062b783df0ae11a26197871506511616445828d111115fe0d082108a1b143c4e187cc846700941a383450a1900be15d802e8427084c119457b8afe1614118857a8ceb00fc09e466d870a0e3414c450f8f8a0e1428783aa8c8f0274077813486cf0e141b383b08c0f1f2c14687c88a7b03843d44507806a02b4283450f86820d144ce42db878e0f4401a803905b5143601989528a1726ec2194507868e0d14012888c82d305a40d688da895f05d425744ff89fe00dc1c2838f11fa13fe1e984fe884b03bc21244ff89de25ba279c50b0f3113be07b80fb119d13a6142832c895f03b40f7449381422612239c179078e0efc23489b688df0a4c219442184aa0d9e0bb863a86bf1ecc3c882770f610d4604f83b082db1e4c3de82770f7d057e0b6815e86970f1c1df840085bb1f1c3e182770f2908ee175896882d70e844634005800a0b74475816b03ea14bc2104151831a03ec4ed40a38142206a002c00505ba23ac0b581c90a7a032c09f89671172054405185970f061b04194873a82a304fc4b380050392032c47582dd0eea05ac051413f800a07241f6882502a20f7c4fa89f708160b74475816b0196028c29e813f113a276c15680fb055e00740ac8a33064e22cc11d80f50696191c1ee85470d121a043368607017627a40a584e882a3084400283ed0392209447580d105f6238449d815107820fe416d434b85ba0fb40e48825000a27dc1ef889d055e27d44ed80fb055a00740ac88eb019605ac051867484770de422e423993e607fa0a8c0f701f6001416e88eb02d607ec0c5823913b9028e06883ed139e0bac20e83c107fa267c455400585ba23ac0b5834b06ce08ec07a8047008a012c16e88eb02d60fb40e488250146124c239848112ce0f7c002846f091a12240a5839913960d4423e40a391d60fb40e4882505ba05ac11d80f50146271c1b380d1095e0fac02582eb083a0f4415183c1000e273c11e89e3045e055c279896702a2103c474831504b20c14224844b08b2108c1af837109dd13ce4838210895f01144c2850f09a2259c1ef80050a1212ac0a584ae89d3143422344af804e00a427a84a18176201a1b3c04705ba23ac0b583ed0392209429e84870a0e259c25484cf03ea0f7c002850309fe13cc4e5838109d100160238045000a26c2051c8eb05ba05ac051834b808e07d2051c0d1000a) (ReplayFast.packedGroup 6 0x9e420a415b82ae230a029c05305ed03960c38a24812f0e8404b40d782b609aa05ac2111095016e0e0805680a70c3c02d80d7091602d41c380530b2e28cc19380e5038a132c2b540e58376150206bc30f0a0a035c1c38053016a1ebc0d581c5074204a4072846505f106ae0d08220816b014c1c380d700b60c3c282823f038a0e8423283870a2e0c3c08580d70a0a016c11f87b900a60e1c0e283a114660c9c05a83ef075502d61d083df080e06ac05a82b9042e0ad211fca33064e1ebc4eb84070376235c00f8199033a041c459804711a608fc4ca8464847f0e1c17c80e5141906ae3d783df0c72082206bc05b0a0a186a02dc30f0a2e0e1c02980d700b608fc0d5856a847f035c2cb41ab92f212ac4b781c481af14141878517070e016c0d580d706221ebc2a2822181d604ea0d5c0eb047d035e197868904c60f4407580d7073e0e841d482cd0216094414280970255035e1318409116212c406b820f129a114206bc1990336114202dc409061e141407f80f901fa0a7411087af14660c1c184805b01ae0e7c3ab84d705f220740728a1a81af0e1c06b82f901ca28340d5812c81af244423283e90742035c50642218a0a0884429430f87220eca11fc8f7022208fc187439791a60a0a110c0ff0419036602f86311121016e1ef840700a60e1c28b80f107e60be402d80d904a22644110439187f621a21c4c419110d0a7614e84ac86cf027c0cf846e839727840e542e387120eaa166c3c107920ffa14cc7ed1032043c41c423f88120e24131886e8427143c1118212841708fc10583ae847f0e7c14c83af06ee08fa0afc37702bd0a4e1f4840107860792137c3f707e20f5a105c24f053507de1f4819283a30f7c29f41cf899a0ff20c8c391132a0ae209fc077058104ee40787e5021e20ca093c01313aa023a080c38506ce0eaa064c0f111e101261f380c907a21d5406481010092007c1c683d107a60efc1f38209027e0c4a024c10101920b8c17780c908ee0e141c683bf05e20f9c19380490761040606483d107ce1d5417780c905e2049c09d8101041626da09dc981024e03244db88f50f55049e19780c905de11dc17883e7071a0efc4db804993560122064c2f107ce0bbc064812708120aac09d83df0e7a131c14981cf0412287c31c81d103ee24dc44d819107fe0f141d48395093609bc27b429380da0eda09dc0c905e20bbc10881bb097e0eda093c3e705c2049c09d83df052628cc18a8327094617841cb85e88527032409d812711ea0f9c1ef82f105de150c166413b81920a4c09d861b8652260442f42938dee049e06482f105de049c24d83b70411049e06482f105de23d410481c103860edc1468769052600d409345d7876e0842289c2a70a25128e20588b30ee607dc25142cd88160b321ecc1bd037e0162105c20b076f07040e180588397072c0f140c98192116c2d94397854e175c2dc852711420f741cb41d787f60eca064c3b70816075c15580ff03e601b425580c883af0edc00286df076e00141f382e10e96081c25986d50e6a28cc18a86e91202111c218842b0de2157c34a861b07b2075a3a5c3b70def001437b473586f2243232fc38907610ede22d865e875b27f438042c1932a0ec2064c0c907590646036819083af02ec0a582c1076e075a1dac013076913ae48b81aa859b04b409589e1059a034430484ea84c3098414345438066150a09dc0ef0275098613088ec83c30fb416f83d503c1073e0e7820887230e4414240ab81560ca2167c2cf053500ae18e802a8d430e7c3d3463f87f626ca0b3c39102cd13861a184e089a30bac268417182e2053a11dc3e7047505ce1a081728c7b18e4084463b8a7e02ba0d9c1b3012d18c620382070c62043231cc40b12ad182620581f9099e0f5a1b6c93f04a218244fc427b86da09d613a827a8c3b202c30e88508227273415e41118eea04443eb81151005044608981110fa109e6207820c84eb09e413a87de8c63007c05a4621809e07ba30ec111105d1826145893f050e098411445ab82fe069220ac3df082916a604f80488b0b0f2c05b45458342265a2a1c09b009114ee4f8820e8a730e341414517808600fc17c42fd80a2013417e44ed860e0ca206bc0e501ad106e0bb828c83b7211c0ed88088337066c1ca42bd8fba0af440541db822a1f6a0a1c1db0285099e14c823f8536099c11f428d806613b2125c0390496016206bc0ad01ad085610a801c84270e34142402d851a00b420d82128a23039402d45098a5601cc2d5445188a2202a282c3870e95088608682210039140e1548935146113fe175833889f70f744b644f9840e233227bc91b094d0e961d289fa86a706640d7414186a6050427ac37507ad13be15284ee818f0dcc06344ef863a031a0b0c3210619004600980108287050c0b0427b90aa09ec3f04085810a130a276c09b00b1077e0ef87f70faa04443ec41df83be210408a880483bf043c089882a83a700d401b81de802300440e944eb816a0f5c4a3810c89cb0aa41538630852b0f9c50583fc80af0a4c3b4810c80a7015c02982f881170a540458a0e87cb18f431f86390c4228cc1ef83210b520f9430e8609097a06b447489df0a7d0f96310861d000a16a21edc04d03dd0e5e05d8396872723941c9826b02b227420b3c3890502059c3da4095852e0f6c04a42c984b6)) (q (ReplayFast.packedGroup 6 0x4540ac83dd0176045c28986290c2618ac17083e901510566308860f0bfe051e0c381398742061208bc0bb09f60914111835507c9045630b84bd03a2051c3014095812a045408b8665000223a448e81d10d99045e1cd807304b6232c224844b086a108c015827d04460d5435780bb12ed0456356875b0e820aa4164866b0892000447482e308a60dcc1bc834f0eb90256313862d0c1a02ec465844b0846180404a86148197032c36884bd03a2247447486688197045c09c80cb0d6a0e0433d877b00020452065c1170272032c322800111d224740e8869281970a941c080cb0dd61a0c25e81d1028f247447441398ce60004474891d03a21b7208bc619097a074448e88e90c0904561bc82e311d1032e1aa80470446051c0cb84fa812b27ac08b407d91220bf4199401380fa01fc2a28a17002a004c028804f07660e74422837e811320843f8811510f902160298003008a113404280cb03a902160298003008a1134044808502660e7c25988df07550216001808900a6000c022844d073e12cc1d58339010a025440e817704aa130a085c32101fe0c32065c369097a102c0c381ad0306056426040898112060c472829b115e0b8a05cc1ed0ca1011605c8003008a032c348404580a602e4001813906d2011206bc2f30215032e1b481ad0306032c06b40458492084402241398272056a06bc9d91192060c10881bd112a24c2065c0d711c902e60658003017205940e68211138e1b9a0b2c1650636073410889c704a21b4a0b2c2a9030e000417f81651462111c0e6821113e2271c498825101f6071c0b986f9067a1a6a0b9c17304e223a20b2c1cd0422271c36c40c58392031207bc38b031a03da0a8c15113b60e2c07bc98b113e0ec205cc67f019602e418c86788173032c00180b9042219bc518844b0846192c32b82fb01ea251433c40b9830219bc518844908961164211864b098a132432b869113b6131c07a868f0b9a045c08c88971186140c37a80b90176024c0b282208197000c0f681f901ee1bbc3c481c90d7a032c45c87710b220cb41dc41f983da1a1a0c2c231086e11641478731118503de0e6821104a1011607f84ab096d000e02980f7000607e4203818503aa02241d384b311c60a6c1b488e50cda06fc0de8045049e13541b28339066e144409482b9081a214a0eac4b311c602140ea42178176144a0fcc08514521982042c0850965075604a88de83570824466408591c605dc1b48084830b0c841348a02810b238c3ab84c70586133404280450d41055e1f48986812b0bf44cf400381ee014c00180950e4103e61f1895f06b1025602980f70006025438b870d000e112422c80f9064a233449f836f041206841d883b3073a0dcc47340f9800e111c218831901f21c143648661074207340f386230ada0e6c04040f986320a9c38286a303aa1cda04ac717012a281439440958e520c8418680f90182025418e8704812b20ac05d86a280070f7c4e581ab00061c4437f86c507d2025438e84410742196a001c9cb07be0aa40c28157000e0c64224844708b210fc001856d0462225c281837305c20ff41d583e9074219320abc2a90dfa1ebc16484490d86116432c81570411061615487090df60c640c282c9088e10c427d869c83571e043d78209039a19720d1c1cd041105761ef81aa81ef03dc029866302ba1cfa0bec4630671057604483690586082c3ab83d882b70cb419b813102660da426c4139873e097c1b482c3085a238a07bc05301ee056c33140c5827203141f5415b8e561c3c36587230e7e0e8426e856d0882083439c81a30c4a0e640fc808184620cfc15488a10dea0b2c224808102f611640ad81b882af05f40dd8a2b02ba055c461856c83f30c6438c40f78cc61cfc07b87070e320e8422087390d4a07341c0862483ab089427d4185844608941aa870a81ef0e84204892904c60c7c21c83d112b20a1c0c2894d007a12ea054c6bf07f9014e0ea80f70152014c3458a3303f20c9c2af88d7091612f42a082f7099507e605480f70d16075411f855e83ab02a42b540f78b2e02a60ea82e701ee02a400088e90bd6132a054c2cd03aa1a2c07b86530f5e0f7c20581c9097a276c1f480cb0716138c05483b1117604ea07bc1d5053a0b34173868b0f5e09ac2638a33062a014c07a80f701f6029c0fd81f905f20864000821711d217ac17b801d04b209fc32f82e306060d5449383730892051422c815706ba1bca10cc68b0ca60f7c20584bd03a20fa406589df056a086435983fd039e0e541d4895110910be620587790a021ae43b6877f099e02ec45987630462209c340821704850b9e166829d05cd0bde47483df03a20fa4414848d122a05544ea42e78d160c9c519426b83aa09ac166c2cd053a075410882e704a21a32173c21106560e22166c1cd0d190b2e12e88c114610a760f681d482e30de40238171080509ae46b868a84a300040d688e903fa17ac240424981fe22d41e888a2818b031416541e990f207a211fc4bd03a21acc25a422184920b9a0f6c0ff135212e20eac0530e661c6c34587af0442082451983230e4a0f7c247856d067e1c4c26f8407003e1a7c36383e908020ff448a81ed06f607541db81cf038e13d409f42218e261a2c1ef8a33062a0a9434f822107d21b1a110c70107fa24541b9872d075a118421d84fa8357) (ReplayFast.packedGroup 6 0x3e446283311429016e0008011000a001c037802d00c602940838138805b01bc0008011005a034425988e3107e070429784c308fa0ba416b402d800e0044037800100c60fb407b8005005a018406880f300b500b651683210059016e19c82e9000a041c00b805b01a201b41d883b306c60782031c00100de001c008811500c303e446283310786103a008c00100de004425988e30a5e0da40bb806102660ef423e8a3480c312cc47181770a5e0ce4174828d059d0046000800700de00440858a2d06420294016c27911fe058419082b105da0eec155802d023e0b7c0a8824d076e01b2016c321066d0046427806f026200b445c8089000e213c0088061089a00040378131023e00b403188b9011e0cc416b80bd0fe221ec43b88210576274a031c943064a0a2c1b6815080c3213c008811f00de001c00080610412104c208833102a101864278011024206d4326402d8002213c008811f000e01bc51089a100be23344a184f900f21c7c083806c8023001c008897900de213c09888b9026600b43f8883b021e2082016c9730866250c192801504ca0f8c1cb833280230004003806f109e04c445c808f00220a6410481cd0ca90046000800700de213c09982c500220cc449f80610f4601ec4b989f9002a104c0d0806d00590186037884f0662001c03781ab119a06840614011800e101c427806f06660c944b9801f0f6a018403183950022005414f87a3000204c445c82c509c204bc07d80fd05a602f420684570d8503f643485450752105c12b40fb847a089c1db802c81530e841ec83b080df001c000806f0d15029608582091459023e1f382eb12b901be1f383df0f5e0124200406d87660ec4127839d0479015e26a84fe800f00040368057000e0294066803510d2023c08f8123047217cc05482110afe077c19888b70bae08d412782e300dd02a60368007011e047c43480a1014a08040c180a8811f000402b8007019a00d4434884b144e175a036c001000e03443654057800e0004066803510d2015c3c683e700920d6c16a8403049e175a02bc8690002001c06688bb1095001e434887104220704000820d000e15fc03680a100ae0224098833105ae092c23e82e303e613a2036c9bf000f015c434806d025203fc07d8853042204b40dd81c3011e001c393406d841a214a02dc1c300b5015e00088690f1a05640b2840511ea0bc4177817b02fe05ec03682bd0226027c4bf81c108ce015a036c3e706520cbc15580fd00da0c2416f83b7098e227c0c286a109b1061645f82848187030c4334183830225320bfc0ff0652260442640978966025c1d8417b815618720b9c0ab022105960248404805b219443188350ff600b4430415b89da0b6200ec03305ae0b6450483cf07a200720acc3e701ed05562058a00810f0b5c01c84a6803b08dc04381af02fe00720a2c2d9055e0f540358a230c62129c0fd8155028905461dd83c105b1051e06880cd03dd04e606883ed039501d64f680750b560854142401d894a12a42c2801c823b0e8c1d2808e81f30fb407c4067833a019c0a2411b80be04340058117802e129c067810c822b0344094406f825e033c037801c81f303444bd88c481ef22e406080eb0161032e12382e4818b2214163882c815320f4411810f0fe5025604f87151325021602783da80fb205c3f5810f106d00ae4c280ed0c410006022805300022334001810b010a113401587af08260c5405486bb0d6e0314358402b80a6000446684170006042c042844d01ee104c20883150786080c054802b01961d3404a876e805700ac062807c80571dbc0158764815302a431b40f780021eba05cc03d0ce901f63b3875f07021d0a003c773073e060446e84cf042606842144001808a000449f800300a602142268a330172045407b8319081e0f0c003807d01f1001e3b386b107021d0c00386d681ef045449f840f07861d7c3b5811700fb03dc1b7807d11b1045e062831b0e9104563198319015302a431740b9927e042c009894307860dbc03e815112de02e2009c63700261dba04ac3810ef5004e35d878507021d42003c15100fa0dba000c0450006014c0858085089a0c54192840d0002004c0038095015203e606280cb8e9e1dac35b80730176046c37289eb0cf9031612e8a310892111c225842b0846031408e86ab0d3219244f5826c818b28c4223843f05521b8c3a48677018a0452054c4e50c6a2284223843f08920974305861f030e0e8406281850c81025631b876f0efa00ae35d875101760e0403987850dda1a141a081e712ea23a43c38893014e08c43e940078eca18bc3af874304b601cc1cd88cb0892111c21a842b04fa00ac11186b10ece0f7405d80f8800301142068053064a0c54001810b010a113426380cb012a09740548001000e1124223844b086a109c2158423022e04e408e86a68273001c2258423088e10ac224825d023a190c0a386a8823b0f7405d845f03b2063c08e411780e60e6c015827d04460d544bb826d032a02ec07a817b13b61a5a000c003008a014c0858315064a032c04a80010e8a139c3a382310a061b3c17084bd0392199c17b896e8003000c022805302160c5419280cb012a0454338800111d224740e886da822b09745188449084e0654136817b01ea276c37081390c9d02a612e84e50602112422384590862)))) (q (q (ReplayFast.packedGroup 6 0xe841d989cb01e6151c022849d076e273403780ca81e70bd445c82eb063e272c1d583a10a8e011419882f305ea0ecc429813b0fea175a078c3b307560e8419c80a3057d03a648780a481bf081c46680c281b300d448940d58bc200042c140d192860c941d883e306de258c1d9839d133a094c00a837f009e10ca04ac4071286233419283b107c602541b740cf8766229443440cd873e099a065c20f10a503261a483e907660df41fa83fb014a07da058c96b0161031606185250a46147428d88cb0892114c39d85290a5600ae1bc804702e22454201814d07d2261c01540c3840e22f40c08979035205a4027816f034d018606288808007000c030405f8006017a060c00302a902f6001826e8173000c0cd40b780060642059c00303a102c6001863c815f000c31c40ab800618ea052c00301a9026e00182b8812f000c0b3409580061652044c003015d021e00188e880d7000c0354085800614fa03ec003031101ee00183d680ab030445c801900aa089a03ac5d30bb216841c085b480df0e2c4f8406d8006026c2754067878611e200fc3c10435000e001850f044614e400183bf081e007a032c577044a1662001c003008601940804003800601943454003800626dc03284211205007e032850f06821d643c782250eed000e0338325067201bc45c83bf0822007c4b983c7136e01bc43a850f04460f441a1834500da047c30481210a1a0b64001866d0ae6090c2bd82dc80df019402a810080db007c1c783d300da01bc28688d90ac901be0708973071e0f4c4db88750246236424f80cf000501b61c283c7077e104400f897307a20f4c1e684a1013226dc1d5820902ee08140e2406780ce084c1c683d1065a0c4c03a820d04260194287822302da1d62033c7c106720e3c03780670a0e01b429d406f813a039c285806d834226da033c06713ae26da033c3d1078e0b641e98343068a02dc119866d048626d4036876080cb01bc0328067070a10941d8406580f60b6c01c803500ca26d4242407b920601ec0338385077a0ec2037ca330a1e088c29c806e80f70f1c1df840100ce26dc05083c7077e03b40e7406f871a0f44185806e80cf1e9406f834b00ca0ce403e80670a1e088c1c6828502da15d2033c50f04460e3403e828500f626f419c80650682154c2ba859306be052c298801f00cd01f603d8339078e0efc03e80e900ca122c0e7407b8672019403d858280fb0e141a8407b8a1e088c27940658f5a01ec03288f5136d019e1e383bf07fa24cc00580e90422019c216407b878e0efc20087ad00f6014401e8473123101ee032898480cf0e1423a406580ce143c111838d07a201941858289146601ba032c06506621eb203ac38d068e0d1408182b280cb0f1c1df833908020004076838500c9019e1c683d100ce0c2c2878223146614e4037c5910f9d019e1c283ab00ce0cc41fd87a480db181c3cb4067878e0f441df83fd080205e419c809d01da019c23e82d5008a22b2033c9cb003e01fa032c8750761018e0cf853680c3027c04a886e80bf0ea41ca404983d2078a015c45d08aa053c00d8226802f0ec41d98011873a0dfa003c5090b9d00060008007002203b400b805f00560bac11d813300b603444d7402b8002001c0088985013a005c1f3805f07be00ac00280610412007c02489ad02ba0c9c1fe840701a20b6415780b909260b5c03a8141027d018602f87af002d017e000801702b2001c00880ed00be0184175813300b6034408f8937135e14541e18239041a01f2030c001000e00440158493000a0834030801d135901861948981110d017e0008007002e0044076809d130a0bac02d80d100c5016e1f382d702a20b6401c82950435005e003801101da1e7c47883b280230004008801705de001c1fc83e701e2017c0ba854300b5017e00b801103ae001a00ec63f0765005e00380110c7e03241d9401186720004003801702ea051c16b803902a2007404d8011080e017c1f3829507fa0b6424483d105560ab43d783610252019431887350e5e051202fc011080e005c00e809b0002001c0ba814705ae00e40a881f1006223c41f68005135a02c416c83d10822082413c819d03320d4c1938127141212042704011803a0004003801702ea051c16b803900221e341f3815905b205cc1e783d5055601940308087022e0af40c5806704210076003801702ea016c000401786720004003801707ce00440ac801d00be0f7c1fe8179028e0b5c16c82ad06c20ec202fc173024a01840ed405b828e04b200ec001025a0344000812d019a001c4d783b2802f0ce43454011800e000400e805f00b607c4042897f002e0ce4008401787ce017c092815105ae0b6404383fd079e0f4415582ad002e062c0fe8361035e275c4c481b28023000400e800700be016c0f883e7010a25fc03684670236102c0378981110e275c059812d0a0e0042036c05f00b607c4042806d00df25fc1f383df08220e0c06c406d83e201840668063935e017649b83b280b703441f68005135a018a00ec339003a0a44095401d800e000402d81150256007430e81a1012d00760f887a300ba0f9c4c38085050202ac1ef811d07fa007406689ae80c7005c043406187ce056a02dc4fd000d00b612382a10195004648a83b30cbe09bc1ba8282800f0004003806f00220014016820900b6) (q (ReplayFast.packedGroup 6 0x253402f828308ba08a2024c325012a0dbc06883e10196258a023c047009200042c340498bc6011e519831511ae131c1ef8043080e035400180190096011c32788f307d207240748048808f0104023804d12560aa42ee404d8896108c2d185bf13d60dc2025c0d500320004235855b010e06b44ef80b2808f15cc00085ca8087160400085de808314b4010852b00820c841ef85210f5e006428f83e90a8e02c44ba4041946614aa004c009072500fe00480a8807b00240e7403780120f6201ac009076d00ce00485d6805300241de402780121332007c009090d002e1a680098052002c24e800b0012011400785188017002c013849880530084013c0010011002e0048001089a002c01980370362125a005c03d008203940e2803700660e840dc4009892a00fc01e8029027a002c01a8009026a26a40868321004d00d62a385eb010d00a64f0846c804f28cc24840238b7600042ab401f803e00842af80050ad50086010868b0bea235c2e240218d1616cc09b83a108820e842dc85a70be2052c1d889271085007e0298526801f0bac0078515078213fc20180ed083a017200cc2eb0672003c28a82eb080603b41e08019014224dc20e88ac80330ecc007c0030052007c007847106421742007c01f0052000c26d837b045a003c1be837705d60d2401183df011e0ce427e834d115a12cc04c8019043a0b442e5800d0b91007e00184db06ee0dec11680290042007c01a8a33062a003c175833907be0df4047834d120a12cc1a483b10742006415183d5043a0b444568099004e00e646c85ac804f096c07a8109060a030c2258423018a046403a8073004e0f9411285a2806b0084011c003065a11c2010c37b06ee0bac1a484d100420aac21e8029015a00d411e80150036041419c80e1011a253c055887502d607241fb815f004500d6010800f09fe0c5c07080990999007e1758003003e0f7c1b5401f8052000c26d837b045a003c1be837707ce0bac1a4840100320abc15684ff08d2263400f8099096608f42ef800d0ba900a6007837b06fa015a00cc3e705d601ec16c80e303ba00a44cf8088801f0bac06c400380860df41bd801900060bac27f80d909a9000e00c800f0006010c1bd837d1396011401a83fb08f6118c26a8077016900d623d84d5067100b60e685468033010c00c83ef06720d24007804300320fbc1f883cb0006272c04e8333050200b44d08046805b00b443440198032003c0218349006a0c7c1408339013a00e44d087f5005a133407688688073000c00c83490672003c04e80431396229c07680670072011e03e894d0a7607fc3264039839a011a01ac019066500b61d480b88033003c021837b05ea0fd417580190b52033a00cc9cb0939003e001804306f60df41bc84c713960d241b7831f006a00b419c800f09aa022c025803901ce263443a8019133a0b02025c21d009603840698939036d00e61bd83790072267440a80478c9a08e403380ed135d00e61a4808b098e09040488062801f010c1bc89cb006a0ce4007803f0ee603644ce82c10072011443a4039817e00e40198483001a11fa016c3a1076206fc01a8043067200b402d80d901c21332016c04306f207340a4803506720e841d8800306f6131c4e58273069209042b1804500da21d420f80db0422221403087f311061ff4049802c806b010c1bc836f063e000c4e582eb07de0fd419880eb0ac6011442980b10275000e021837b06fa272c01a800309aa05f427f804d008a02a42a34003806a0fa4021837b06fa131c1a4800302fa0ce402682eb07ea0fec05280a90325000e01a83e900860dec1be804706620164001804306f2272c05089050582054c0d2821110d5011e001804306f60de41304035808e00fc01e8039006a272c09a89cf008a1252023c03f006e003c01a800307d2010c1bc806f008e07941b7899d07ea072418f88b9016e04ec034406f8886010a034c9cb0929000e001833900d2272c1758495008a1272034c0431396000c1be817d06720bac026809f07620e8426380c9008a151a001c3e900860dec1be809d0006118c02cc0590912038403381e280c717942ed800d804e1fe415d88008007018c00183b100860de4007800d066226744b1400d8072002c004800d001e00d40318003120a027402183791396011c4dc83f706660c7c45489cf041a0ad40424063813a0d240e6807c80070fa4021837b06fa000c234806305d622940e9406387d2010c00183a90692100405180b9012e0cca001c04307520d241fa80030665011e01a80370525010e1d982e300de0a1c141804305c601bc14383b3008e0fa404f83ab0742035c1e18063038a281c0f5406387660b8c0378287013e07040794047808e0ecc171806f050e027c14183ab074203c4031806901ba070423184af080503761f08229002a0372031c09f00c5035e1fe80d707fd03ce231833281e30ecc171806f050e0a0c021c043001e03c4034822881e300fc020804306cd011e1d982e300de0a1c141833b05ea0bcc0788041001e234c1b3804681e30ecc037833b05ea0bcc1db82e3050e0a0c04f846302de01a4065c229002a227a037c06f0806032c0768338819701bc20183b301e2070c0658515078224dc20e894081970ecc03780f103860eac1d089cb0a8e01144a0406f86620bcc17a82eb0756) (ReplayFast.packedGroup 5 0x5a006c00d12e60072007c0010b8e003c00a8034801f000400785ce806b0004010402f8016100a00ec0ed0fe10036006800110ea21a2006c00110ea04dc4e081f5003a002e19c8019001600340508099041500361cf80ed004e0eaa005c33901da13f40018019066600340138135138a0ecc17181750016000401a832d062614f407f8567041a208c442882d00c200bc125887e806b0f7c0ab803c801b0ce40508133013200d400c800307661c0c1bb8983036213f42d78999001a16c201ac33906660284099804f06920ecc1bb8143017a0fc4482845b00720c1c0b1403390ea0cdc00dc019019e00cc17a82f3007e0c843d783df0662000c00c8035008a00dc028835702de006a028c99700a227e44cb83df0a8e216442e800101620fa41f985bd04ee1fc2028c0eb0276151a01bc035132e0d241f783a9083622e401b805102560102028c06b01360304057821f04e1011626382f305ea0064066841b11c500de09d8001016100ce17982f5006e00d401940378032033a019c2f500060c5417982e1003200cc2c4858d0af20a9402280370a8d011638183b3018e166a019c2f500060cb4075833105e60b8400c80450066265c38183b30bce17e42e885e506e613ba019c85302760c1c0288033076501461fa83ef015e083a01dc023007615644e5801e8077008c01d854f0032007a01dc03b058a01442a38559010e2474059854880a3007c028803b0aa20e7c2ac8325075615342a58373052e1554269802280a315645198022807715640118a330642007a00bc319042d005649f836f082613e449f840701a2004604a892707c20052007c0010022104c10385c30022104c00781a1063a211c0078017146609cc000893f0fd200ec323822d056d003e0088413040e09cc000893f00a221cc115800f000204dc13d400f801e09cc008893f0826081c000805900a1003e008840f07820004209820700a204241da89c10fd213c4199830b001e27b2028c93f1466005c000811104e61fa411685f70f16178a00bca33137e03ac19a868a8023005c18e8273127e014402a80d51466004419a89f904e90156039827312e628cc000803b0fe1014600b831d146618ca00bc051127e000409b8a33002e04d4077833280a3014403980550002167c2d180bb014e203202ac05100e209cc088805500020144039893f00ae0f9202cc873045609ea02bca190b45014649f8273146600443f1893f1466005c000813501da1fba00bc051009e028400b4011932e01fc50b83b300a2013c008404d93320eca00dc14f124e006c1138354805300a4199404b85d6016a00ac54500f2099400a809f0342))) (q (q (ReplayFast.packedGroup 4 0x21b2008c0110016003c2b74011801600442bb800f801e0032008c00d0016001c00580050b3200ec00682ff008e081c00582250022112422988990a65004600682ff1196011a007c007001700440098a3300820b0c00d800b005e003c05080268027004411d808f02f20bac19c80410266051c025401193960034519801b002e00bc1b980110026003400288cb0892114c230801480270bfc02386c2802300042de400d801a00a40118005080e163c00988cd064a0344008836e801b00344e580290046001402185b70b4a0102014c0290046073400b86508053008c00680df0b8d008e1908a03066e197c01482e2801b003408580010aba042c00080170b1d0036000856900020c8451686c104f10026509822d07c20132002c00507c60024006854680130f8c0008005001a16b2002c005000224fc1908417040e008c00385ec800b24fc20b820700460c942bb893f0642105c10380230b1e010420b8207004614cc49f8535082e081c011839b0b3a0c54002858b0ac2151c1d081ad001202042be4005800a1582011c93f064a006c015401d80ca161a005c01b001621a200bca3307be0fa400d800b0801005600085c0801f0ce4029400d83461042003c0010bfa008c000803505fe003c19285e30b9e0f7412d85c70186001c006833905c2) (ReplayFast.packedGroup 2 0x179200dc0050bcd005e00285da802b00142b14013800a15c2008c0050bdd003e00285fa801b0014108400b800a1742004c0050bf1001e2fe8005800e001401a4007803e0016005800d0012250c003800509f21b02002c00b0012001402440098022002c002800f003a0024018822d10fd002600e802d0012)) (q (ReplayFast.packedGroup 1 0x1c0028003005e0bd401940058766000e1bb837906e6000c00c80050012002c00d800f08c2113c222842f1196225c0418011002e08bc0124005800a) (ReplayFast.packedGroup 0 0xc0008005002a151c0e48931039a0032001c0030041001600080128007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14428 : (runProg 6 (evenMask 217) (s14428,get4 s14428 0) p14428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h31 h32 h63 h64 h78 h90 h96 h104 h106 h111 h118 h120 h127
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u30 := (R u64 (R u32 (R u31 Z1610 31) 32) 64)
  have u28 := (R u64 (R u32 (R u31 Z1613 31) 32) 64)
  have u24 := (R u64 (R u32 (R u31 Z1615 31) 32) 64)
  have u16 := (R u64 (R u32 (R u31 Z1616 31) 32) 64)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u59 := (R u64 (R u63 (R u31 Z3218 31) 63) 64)
  have u55 := (R u64 (R u63 (R u31 Z3220 31) 63) 64)
  have u47 := (R u64 (R u63 (R u31 Z3221 31) 63) 64)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s14428 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7028 u47 47) u111 111),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1497 u95 95),(R Z3101 u128 128),(R Z5062 u23 23)⟩,⟨⟨Z281,(R (R (R Z7751 u30 30) u47 47) u111 111),Z281,Z281⟩,Z1959,(R (R Z4010 u78 78) u106 106),(R (R Z5285 u23 23) u48 48)⟩,⟨Z644,(R (R Z2316 u47 47) u61 61),(R Z4624 u48 48),(R (R Z5525 u29 29) u48 48)⟩,⟨(R u117 Z1058 117),(R u53 Z2735 53),(R (R Z4860 u78 78) u106 106),(R (R Z5820 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z7125 u28 28) u47 47) u111 111),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1706,Z3451,(R Z5109 u29 29)⟩,⟨(R u68 Z377 68),(R (R Z2056 u48 48) u56 56),(R Z4126 u90 90),(R (R Z5335 u29 29) u90 90)⟩,⟨Z733,Z2377,(R (R (R Z4737 u15 15) u29 29) u78 78),(R (R Z5556 u29 29) u60 60)⟩,⟨Z1116,(R u120 (R u117 Z2836 117) 120),(R Z4910 u15 15),Z6162⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7392 u47 47) u111 111),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1816,Z3727,(R Z5184 u60 60)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z2159,(R Z4230 u23 23),(R (R (R Z5401 u48 48) u62 62) u90 90)⟩,⟨(R u65 Z845 65),(R u121 (R u117 Z2538 117) 121),(R (R (R Z4777 u23 23) u48 48) u78 78),(R Z5653 u106 106)⟩,⟨(R u120 Z1221 120),(R u121 Z2933 121),(R (R Z4960 u15 15) u27 27),(R (R (R Z6558 u30 30) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7635 u24 24) u28 28),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u117 Z1903 117),Z3833,(R (R (R Z5232 u23 23) u29 29) u60 60)⟩,⟨(R u68 Z577 68),Z2242,(R (R Z4414 u29 29) u62 62),(R (R Z5468 u27 27) u106 106)⟩,⟨Z967,Z2645,(R (R (R Z4810 u27 27) u60 60) u78 78),(R Z5723 u62 62)⟩,⟨(R Z1389 u95 95),(R u121 Z2974 121),(R (R (R Z5014 u15 15) u48 48) u106 106),(R (R Z6787 u16 16) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7070 u16 16) u24 24),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u121 (R u117 Z3148 117) 121),(R Z5067 u23 23)⟩,⟨⟨Z327,(R (R Z7800 u47 47) u111 111),Z327,Z327⟩,(R Z1975 u118 118),(R (R Z4022 u48 48) u78 78),(R (R Z5292 u23 23) u48 48)⟩,⟨(R Z648 u78 78),Z2330,(R Z4650 u48 48),(R (R Z5532 u29 29) u106 106)⟩,⟨(R u117 Z1065 117),(R u117 Z2744 117),(R (R (R Z4866 u62 62) u78 78) u106 106),(R (R Z5835 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z7160 u47 47) u104 104) u111 111),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1762 u106 106),Z3563,Z5129⟩,⟨(R u65 Z421 65),(R u57 Z2095 57),Z4158,(R Z5358 u90 90)⟩,⟨(R (R Z754 u95 95) u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z4745 u15 15) u78 78),(R (R Z5563 u29 29) u60 60)⟩,⟨(R Z1127 u118 118),(R u120 Z2892 120),(R Z4915 u15 15),(R Z6330 u16 16)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R (R Z7431 u16 16) u24 24) u47 47) u111 111),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u4 Z1838 4),Z3738,(R (R (R Z5205 u23 23) u60 60) u90 90)⟩,⟨Z523,(R (R Z2210 u47 47) u59 59),(R (R Z4247 u23 23) u62 62),(R (R (R Z5428 u27 27) u29 29) u60 60)⟩,⟨Z879,Z2560,(R (R (R Z4784 u27 27) u78 78) u90 90),(R (R Z5669 u60 60) u106 106)⟩,⟨(R u121 Z1274 121),(R u121 Z2937 121),(R Z4991 u15 15),(R (R Z6642 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z7640 u24 24) u28 28) u47 47) u111 111),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u117 Z1911 117),Z3868,(R Z5250 u23 23)⟩,⟨(R u68 Z586 68),Z2273,Z4482,(R (R Z5481 u27 27) u48 48)⟩,⟨(R u68 Z1002 68),Z2658,(R (R Z4818 u29 29) u78 78),(R Z5755 u106 106)⟩,⟨(R Z1393 u95 95),(R u121 Z3029 121),(R (R Z5029 u15 15) u48 48),(R (R Z6818 u24 24) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7084 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z3206 u118 118) u128 128),(R Z5083 u90 90)⟩,⟨⟨Z332,(R (R (R Z7834 u47 47) u104 104) u111 111),Z332,Z332⟩,Z2016,(R (R Z4040 u60 60) u78 78),(R (R (R Z5310 u23 23) u60 60) u62 62)⟩,⟨Z659,Z2346,(R Z4682 u60 60),(R (R Z5542 u29 29) u106 106)⟩,⟨Z1095,(R u117 Z2749 117),(R (R Z4881 u62 62) u78 78),Z5974⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7303 u16 16),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1782,Z3651,(R Z5148 u106 106)⟩,⟨(R u65 Z428 65),(R u121 Z2126 121),(R Z4178 u60 60),(R (R Z5370 u60 60) u90 90)⟩,⟨Z791,Z2493,(R (R Z4761 u48 48) u78 78),(R (R (R Z5569 u29 29) u48 48) u60 60)⟩,⟨(R Z1176 u95 95),(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),(R (R (R Z4927 u15 15) u23 23) u106 106),Z6370⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7449 u16 16) u30 30),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u68 Z1859 68),Z3778,(R (R Z5214 u23 23) u27 27)⟩,⟨Z538,Z2230,(R (R Z4286 u48 48) u90 90),(R Z5446 u27 27)⟩,⟨Z913,Z2585,(R (R Z4791 u78 78) u90 90),(R Z5684 u60 60)⟩,⟨(R u121 Z1280 121),(R u121 Z2942 121),(R (R Z5000 u15 15) u62 62),(R Z6733 u16 16)⟩⟩,⟨⟨⟨Z228,(R (R (R (R Z7694 u28 28) u30 30) u47 47) u111 111),Z228,Z228⟩,Z1919,(R (R Z3982 u23 23) u78 78),(R (R Z5268 u23 23) u106 106)⟩,⟨(R u68 Z592 68),Z2278,(R Z4528 u48 48),(R (R Z5488 u27 27) u48 48)⟩,⟨(R u68 Z1010 68),Z2665,(R (R (R Z4824 u29 29) u62 62) u78 78),(R (R Z5766 u62 62) u106 106)⟩,⟨(R (R Z1442 u90 90) u96 96),Z3087,(R (R Z5036 u15 15) u48 48),(R (R (R Z6836 u28 28) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7118 u28 28) u30 30),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z1694 65),Z3355,(R Z5094 u27 27)⟩,⟨(R u68 Z365 68),(R (R Z2027 u104 104) u111 111),(R (R Z4068 u15 15) u29 29),(R (R (R Z5324 u27 27) u60 60) u90 90)⟩,⟨(R (R Z676 u16 16) u30 30),Z2355,(R (R Z4724 u60 60) u62 62),(R (R (R Z5549 u29 29) u62 62) u106 106)⟩,⟨Z1104,(R u53 Z2760 53),(R (R Z4891 u60 60) u78 78),(R Z6110 u16 16)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7343 u28 28) u30 30),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1805,Z3691,(R Z5172 u48 48)⟩,⟨Z452,Z2149,(R Z4206 u23 23),(R (R Z5390 u48 48) u90 90)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z4770 u23 23) u29 29) u78 78),(R (R Z5575 u29 29) u62 62)⟩,⟨(R Z1181 u95 95),(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R Z4945 u15 15) u48 48) u90 90),(R (R (R Z6522 u28 28) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z7465 u16 16) u47 47) u111 111),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1871,Z3789,(R (R (R Z5225 u23 23) u29 29) u106 106)⟩,⟨Z544,(R Z2238 u111 111),(R Z4322 u27 27),(R (R Z5462 u27 27) u62 62)⟩,⟨Z954,(R Z2611 u118 118),(R (R (R Z4797 u62 62) u78 78) u90 90),(R (R Z5705 u60 60) u62 62)⟩,⟨(R (R Z1314 u28 28) u30 30),(R u57 Z2954 57),(R Z5006 u15 15),(R (R Z6776 u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z7723 u28 28),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1939,(R (R Z3990 u27 27) u78 78),(R (R (R Z5275 u23 23) u62 62) u106 106)⟩,⟨Z638,(R Z2290 u106 106),(R (R Z4578 u60 60) u106 106),(R (R Z5497 u27 27) u62 62)⟩,⟨(R u68 Z1016 68),(R u120 Z2703 120),(R (R Z4847 u62 62) u78 78),(R Z5789 u48 48)⟩,⟨Z1479,Z3094,(R (R Z5045 u15 15) u62 62),(R (R Z6898 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7053 u16 16),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1498,(R Z3103 u128 128),(R (R Z5063 u23 23) u106 106)⟩,⟨⟨(R Z303 u15 15),(R (R (R (R Z7756 u30 30) u47 47) u104 104) u111 111),(R Z303 u15 15),(R Z303 u15 15)⟩,(R (R Z1971 u104 104) u118 118),(R (R Z4012 u78 78) u106 106),(R Z5286 u23 23)⟩,⟨Z645,(R (R Z2319 u47 47) u61 61),Z4626,(R Z5527 u29 29)⟩,⟨(R u117 Z1059 117),(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R (R Z4861 u48 48) u78 78) u106 106),(R (R Z5821 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z7134 u30 30) u47 47) u111 111),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1712,Z3458,(R (R Z5112 u29 29) u60 60)⟩,⟨(R u1 Z389 1),Z2083,(R Z4130 u27 27),(R (R (R Z5337 u29 29) u60 60) u90 90)⟩,⟨Z736,Z2382,(R (R Z4739 u15 15) u78 78),(R (R Z5557 u29 29) u62 62)⟩,⟨(R Z1124 u118 118),(R u117 Z2844 117),(R (R Z4911 u15 15) u106 106),(R (R Z6222 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z7408 u16 16) u47 47) u111 111),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1817,Z3729,(R (R Z5196 u23 23) u90 90)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z2161,(R (R Z4242 u23 23) u60 60),(R (R (R Z5421 u27 27) u29 29) u106 106)⟩,⟨(R u65 Z851 65),(R u121 (R u117 Z2544 117) 121),(R (R Z4778 u23 23) u78 78),(R Z5660 u60 60)⟩,⟨(R u120 Z1224 120),(R u121 Z2934 121),(R (R (R Z4969 u15 15) u29 29) u106 106),Z6602⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z7636 u24 24) u28 28),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u117 Z1905 117),Z3837,(R (R (R Z5233 u23 23) u29 29) u62 62)⟩,⟨(R u68 Z580 68),(R Z2264 u48 48),(R (R Z4416 u29 29) u62 62),(R (R (R Z5470 u27 27) u60 60) u106 106)⟩,⟨Z968,Z2646,(R (R (R Z4811 u27 27) u62 62) u78 78),(R Z5725 u48 48)⟩,⟨(R Z1390 u95 95),(R u121 Z2977 121),(R (R (R Z5018 u15 15) u60 60) u106 106),(R Z6789 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7072 u16 16) u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1548 u90 90) u96 96),(R u121 (R u117 Z3149 117) 121),(R (R Z5070 u23 23) u60 60)⟩,⟨⟨Z328,(R (R (R Z7805 u47 47) u104 104) u111 111),Z328,Z328⟩,(R (R Z1976 u104 104) u118 118),(R (R Z4024 u48 48) u78 78),(R (R (R Z5295 u23 23) u48 48) u60 60)⟩,⟨(R Z649 u78 78),(R Z2342 u111 111),(R Z4656 u48 48),(R Z5536 u29 29)⟩,⟨(R u117 Z1067 117),(R u117 Z2745 117),(R (R Z4873 u60 60) u78 78),(R (R Z5841 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7167 u47 47) u111 111),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1763 u106 106),Z3566,Z5133⟩,⟨(R u65 Z422 65),(R u121 Z2121 121),(R Z4162 u48 48),(R (R Z5360 u60 60) u90 90)⟩,⟨(R (R Z755 u95 95) u111 111),(R Z2398 u78 78),(R (R (R Z4748 u15 15) u60 60) u78 78),(R (R Z5564 u29 29) u62 62)⟩,⟨Z1158,(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R (R Z4918 u15 15) u60 60),(R Z6334 u16 16)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z7434 u16 16) u28 28) u30 30),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u68 Z1848 68),Z3741,(R (R (R Z5206 u23 23) u62 62) u90 90)⟩,⟨Z525,(R (R Z2215 u47 47) u59 59),(R Z4266 u90 90),(R (R (R Z5429 u27 27) u29 29) u62 62)⟩,⟨Z882,Z2576,(R (R Z4787 u78 78) u90 90),(R (R Z5670 u62 62) u106 106)⟩,⟨(R u121 Z1276 121),(R u121 Z2938 121),(R (R Z4992 u15 15) u106 106),(R (R (R Z6662 u47 47) u104 104) u111 111)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R (R Z7649 u24 24) u30 30) u47 47) u111 111),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u117 Z1913 117),Z3881,(R (R Z5258 u23 23) u106 106)⟩,⟨(R u68 Z587 68),Z2274,(R Z4486 u48 48),(R Z5482 u27 27)⟩,⟨(R u68 Z1004 68),Z2659,(R (R (R Z4819 u29 29) u48 48) u78 78),(R (R Z5758 u60 60) u106 106)⟩,⟨Z1429,(R u121 Z3040 121),(R Z5030 u15 15),(R (R Z6819 u24 24) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7087,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u1 Z1663 1),(R (R Z3208 u118 118) u128 128),(R Z5090 u27 27)⟩,⟨(R u4 Z335 4),Z2022,(R (R Z4042 u62 62) u78 78),(R (R Z5319 u27 27) u90 90)⟩,⟨Z661,(R Z2347 u111 111),(R Z4686 u62 62),(R (R (R Z5544 u29 29) u48 48) u106 106)⟩,⟨(R (R Z1098 u24 24) u30 30),(R u117 Z2751 117),(R (R Z4883 u48 48) u78 78),(R Z5990 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z7304 u16 16) u47 47) u111 111),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1787,Z3674,(R (R Z5154 u60 60) u106 106)⟩,⟨(R u65 Z430 65),(R u121 Z2128 121),(R Z4182 u62 62),(R (R Z5373 u90 90) u106 106)⟩,⟨Z793,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z4765 u60 60) u78 78),(R (R (R Z5570 u29 29) u48 48) u62 62)⟩,⟨(R Z1177 u95 95),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R (R (R Z4930 u15 15) u23 23) u48 48),(R Z6378 u104 104)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z7450 u16 16) u30 30) u47 47) u111 111),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u68 Z1860 68),Z3780,(R (R (R Z5215 u23 23) u27 27) u48 48)⟩,⟨Z540,Z2235,(R Z4290 u90 90),(R (R Z5452 u27 27) u62 62)⟩,⟨(R Z914 u90 90),Z2602,(R (R (R Z4792 u48 48) u78 78) u90 90),(R Z5685 u62 62)⟩,⟨(R Z1282 u90 90),(R u121 Z2943 121),(R (R Z5002 u15 15) u106 106),Z6741⟩⟩,⟨⟨⟨Z248,(R Z7707 u28 28),Z248,Z248⟩,Z1924,(R (R Z3984 u23 23) u78 78),(R (R Z5269 u23 23) u106 106)⟩,⟨Z595,Z2285,(R Z4558 u106 106),(R (R Z5489 u27 27) u48 48)⟩,⟨(R u68 Z1012 68),Z2666,(R (R Z4839 u78 78) u106 106),(R (R (R Z5771 u48 48) u60 60) u106 106)⟩,⟨(R (R Z1443 u90 90) u96 96),Z3088,(R (R (R Z5039 u15 15) u48 48) u60 60),(R (R (R Z6845 u30 30) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7120 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z1698 65),Z3390,(R (R Z5095 u27 27) u48 48)⟩,⟨(R u68 Z366 68),(R (R Z2028 u104 104) u111 111),(R (R Z4096 u15 15) u48 48),(R (R (R Z5325 u27 27) u62 62) u90 90)⟩,⟨(R Z677 u30 30),Z2357,(R (R Z4733 u15 15) u78 78),(R (R Z5552 u29 29) u48 48)⟩,⟨Z1105,(R u53 Z2763 53),(R (R Z4892 u62 62) u78 78),Z6114⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z7350 u28 28) u47 47) u111 111),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1808,Z3710,(R (R Z5175 u48 48) u60 60)⟩,⟨Z459,Z2151,(R (R Z4214 u23 23) u106 106),(R (R Z5394 u60 60) u90 90)⟩,⟨(R Z809 u96 96),(R (R Z2506 u104 104) u128 128),(R (R Z4772 u23 23) u78 78),(R (R Z5578 u29 29) u60 60)⟩,⟨(R u120 Z1212 120),(R u121 Z2930 121),(R (R (R Z4949 u15 15) u60 60) u90 90),(R (R (R Z6524 u28 28) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7475 u16 16) u104 104),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u53 Z1879 53),Z3806,(R (R Z5226 u23 23) u29 29)⟩,⟨Z546,Z2239,(R Z4346 u27 27),(R (R Z5464 u27 27) u106 106)⟩,⟨Z956,(R (R Z2634 u55 55) u59 59),(R (R (R Z4803 u27 27) u78 78) u106 106),(R Z5708 u106 106)⟩,⟨Z1369,(R u57 Z2955 57),(R (R Z5010 u15 15) u62 62),(R (R Z6781 u16 16) u24 24)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R (R Z7724 u28 28) u47 47) u111 111),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1942,(R (R Z3992 u27 27) u78 78),(R Z5277 u23 23)⟩,⟨Z639,(R Z2291 u106 106),(R (R Z4582 u62 62) u106 106),(R Z5521 u29 29)⟩,⟨Z1023,(R u120 Z2709 120),(R (R Z4849 u78 78) u106 106),Z5790⟩,⟨Z1481,Z3098,(R (R Z5049 u15 15) u62 62),(R (R Z6971 u24 24) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7065 u47 47) u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1499 u95 95),(R Z3104 u128 128),(R Z5065 u23 23)⟩,⟨⟨Z316,(R (R (R Z7760 u30 30) u47 47) u111 111),Z316,Z316⟩,(R (R Z1973 u104 104) u118 118),(R Z4016 u78 78),(R (R Z5289 u23 23) u60 60)⟩,⟨(R Z646 u78 78),(R Z2320 u61 61),Z4628,(R (R Z5529 u29 29) u60 60)⟩,⟨(R u117 Z1062 117),(R u117 Z2742 117),(R (R Z4863 u78 78) u106 106),(R Z5825 u60 60)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7148,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1729,Z3530,(R (R Z5113 u29 29) u62 62)⟩,⟨(R u65 Z415 65),(R u57 Z2086 57),Z4142,(R (R (R Z5338 u29 29) u62 62) u90 90)⟩,⟨Z742,Z2388,(R (R (R Z4741 u15 15) u78 78) u106 106),(R (R Z5559 u29 29) u48 48)⟩,⟨(R Z1125 u118 118),(R u117 Z2845 117),(R Z4913 u15 15),(R (R Z6306 u16 16) u28 28)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z7423 u16 16) u24 24) u28 28),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u4 Z1822 4),Z3733,(R (R Z5200 u23 23) u90 90)⟩,⟨Z493,Z2189,(R (R Z4245 u23 23) u62 62),(R (R Z5422 u27 27) u29 29)⟩,⟨Z859,(R u121 (R u117 Z2550 117) 121),(R (R (R Z4781 u23 23) u60 60) u78 78),(R Z5663 u106 106)⟩,⟨(R Z1229 u96 96),(R u121 Z2935 121),(R (R (R Z4972 u15 15) u29 29) u48 48),(R (R Z6618 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z7637 u24 24) u28 28) u104 104),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u117 Z1907 117),Z3854,(R Z5247 u23 23)⟩,⟨(R u68 Z581 68),(R (R Z2267 u48 48) u60 60),(R Z4474 u106 106),(R (R Z5478 u27 27) u60 60)⟩,⟨(R u4 Z980 4),Z2647,(R (R (R Z4816 u29 29) u78 78) u106 106),(R Z5729 u60 60)⟩,⟨Z1391,(R u121 Z3027 121),(R (R (R Z5019 u15 15) u62 62) u106 106),(R (R (R Z6790 u16 16) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7078 u16 16),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1549 u78 78) u90 90) u96 96),Z3203,(R Z5077 u90 90)⟩,⟨⟨Z329,(R (R Z7812 u47 47) u111 111),Z329,Z329⟩,Z1984,(R Z4026 u78 78),(R (R (R Z5296 u23 23) u48 48) u62 62)⟩,⟨(R Z650 u78 78),(R Z2344 u111 111),(R (R Z4662 u48 48) u60 60),(R (R Z5539 u29 29) u60 60)⟩,⟨(R u117 Z1069 117),(R u117 Z2747 117),(R (R Z4874 u62 62) u78 78),(R (R (R Z5850 u48 48) u60 60) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z7254 u30 30) u47 47) u111 111),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1764 u106 106),Z3613,(R Z5138 u106 106)⟩,⟨(R u65 Z424 65),(R u121 Z2123 121),Z4166,(R (R Z5363 u90 90) u106 106)⟩,⟨(R (R Z756 u95 95) u111 111),(R (R Z2399 u78 78) u106 106),(R (R (R Z4749 u15 15) u62 62) u78 78),(R (R Z5566 u29 29) u48 48)⟩,⟨Z1161,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R (R Z4923 u15 15) u23 23) u29 29),(R (R (R Z6338 u16 16) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7440 u16 16) u28 28),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u68 Z1853 68),Z3763,(R (R (R Z5208 u23 23) u27 27) u29 29)⟩,⟨Z526,Z2219,(R (R Z4274 u90 90) u106 106),(R Z5443 u27 27)⟩,⟨Z894,Z2581,(R (R (R Z4789 u78 78) u90 90) u106 106),Z5672⟩,⟨(R u121 Z1277 121),(R u121 Z2939 121),(R Z4994 u15 15),(R (R Z6678 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7689 u28 28) u30 30),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u117 Z1914 117),(R (R Z3976 u15 15) u78 78),(R (R Z5261 u23 23) u48 48)⟩,⟨(R u68 Z589 68),Z2275,Z4490,(R (R Z5485 u27 27) u60 60)⟩,⟨(R u68 Z1006 68),Z2660,(R (R Z4821 u29 29) u78 78),(R (R Z5761 u48 48) u106 106)⟩,⟨Z1430,(R u121 Z3041 121),(R (R Z5033 u15 15) u60 60),(R (R Z6829 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7107 u24 24) u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u65 Z1689 65),(R Z3209 u118 118),(R Z5091 u27 27)⟩,⟨(R u4 Z341 4),(R (R Z2024 u104 104) u111 111),(R (R Z4044 u62 62) u78 78),(R (R (R Z5320 u27 27) u48 48) u90 90)⟩,⟨Z670,Z2348,(R Z4688 u62 62),(R (R Z5546 u29 29) u106 106)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R u117 Z2752 117) u118 118),(R (R (R Z4886 u48 48) u60 60) u78 78),Z6002⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7332 u24 24) u28 28),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1793,Z3675,(R Z5162 u60 60)⟩,⟨(R u65 Z431 65),(R Z2131 u106 106),(R (R Z4190 u23 23) u90 90),(R Z5382 u90 90)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z2503 u111 111) u128 128),(R (R (R Z4768 u23 23) u78 78) u90 90),(R Z5572 u29 29)⟩,⟨(R Z1179 u95 95),(R u57 Z2927 57),(R (R Z4941 u15 15) u90 90),(R (R Z6390 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7462 u16 16) u104 104),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u68 Z1864 68),Z3782,(R (R (R Z5219 u23 23) u27 27) u60 60)⟩,⟨Z541,(R Z2236 u111 111),(R (R Z4302 u60 60) u90 90),(R (R Z5457 u27 27) u48 48)⟩,⟨(R Z916 u90 90),(R Z2607 u118 118),(R (R Z4793 u78 78) u90 90),(R (R Z5690 u48 48) u60 60)⟩,⟨(R (R Z1311 u28 28) u30 30),(R u121 Z2944 121),(R Z5004 u15 15),(R (R Z6745 u47 47) u111 111)⟩⟩,⟨⟨⟨Z264,(R Z7708 u28 28),Z264,Z264⟩,Z1935,(R (R Z3986 u78 78) u90 90),(R (R (R Z5270 u23 23) u48 48) u106 106)⟩,⟨Z599,Z2287,(R (R Z4562 u48 48) u106 106),(R (R (R Z5491 u27 27) u48 48) u60 60)⟩,⟨(R u68 Z1013 68),(R u120 Z2693 120),(R (R Z4842 u48 48) u78 78),(R (R (R Z5772 u48 48) u62 62) u106 106)⟩,⟨(R (R Z1446 u90 90) u96 96),Z3092,(R (R (R Z5040 u15 15) u48 48) u62 62),Z6859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7123 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u65 Z1700 65),Z3413,(R Z5096 u27 27)⟩,⟨(R u68 Z371 68),(R Z2029 u111 111),(R (R Z4116 u15 15) u62 62),(R (R Z5329 u29 29) u90 90)⟩,⟨(R (R Z678 u16 16) u30 30),Z2366,(R (R (R Z4735 u15 15) u78 78) u90 90),(R Z5553 u29 29)⟩,⟨Z1113,(R u120 (R u117 Z2833 117) 120),(R (R Z4895 u60 60) u78 78),Z6138⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z7359 u30 30) u47 47) u111 111),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1814,Z3713,(R Z5180 u60 60)⟩,⟨Z462,Z2154,(R (R Z4226 u23 23) u48 48),(R (R Z5395 u62 62) u90 90)⟩,⟨(R (R Z810 u78 78) u96 96),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4774 u23 23) u78 78) u106 106),(R (R Z5579 u29 29) u62 62)⟩,⟨(R u120 Z1215 120),(R u121 Z2931 121),(R (R Z4954 u15 15) u27 27),(R Z6538 u30 30)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z7476 u16 16) u47 47) u104 104) u111 111),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u53 Z1885 53),Z3823,(R (R Z5227 u23 23) u29 29)⟩,⟨(R u4 Z548 4),(R Z2240 u111 111),(R (R Z4362 u27 27) u62 62),(R (R Z5465 u27 27) u106 106)⟩,⟨Z961,(R (R Z2635 u55 55) u59 59),(R (R Z4805 u27 27) u78 78),(R Z5711 u106 106)⟩,⟨Z1370,(R u57 Z2956 57),(R (R Z5012 u15 15) u106 106),(R (R Z6783 u16 16) u30 30)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R (R Z7727 u28 28) u47 47) u111 111),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1949,(R Z4002 u78 78),(R (R Z5282 u23 23) u60 60)⟩,⟨Z640,(R Z2292 u106 106),(R Z4596 u48 48),(R (R Z5522 u29 29) u106 106)⟩,⟨(R u117 Z1053 117),(R u120 Z2710 120),(R (R Z4856 u60 60) u78 78),(R Z5793 u60 60)⟩,⟨(R Z1495 u95 95),(R Z3099 u128 128),(R (R (R Z5054 u15 15) u60 60) u62 62),(R (R (R Z6998 u30 30) u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7068 u16 16),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1535,(R u121 (R u117 Z3136 117) 121),(R (R Z5066 u23 23) u48 48)⟩,⟨⟨Z322,(R (R (R Z7763 u30 30) u47 47) u111 111),Z322,Z322⟩,(R (R Z1974 u104 104) u118 118),(R Z4018 u78 78),(R (R Z5290 u23 23) u62 62)⟩,⟨(R Z647 u78 78),Z2328,(R Z4642 u62 62),(R (R Z5530 u29 29) u62 62)⟩,⟨(R u117 Z1064 117),(R u117 Z2743 117),(R (R (R Z4865 u60 60) u78 78) u106 106),(R Z5829 u60 60)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7155 u47 47) u111 111),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1760 u106 106),Z3531,Z5127⟩,⟨(R u65 Z418 65),(R u57 Z2089 57),(R Z4150 u106 106),(R Z5354 u90 90)⟩,⟨(R Z753 u111 111),(R (R Z2396 u78 78) u106 106),(R (R (R Z4744 u15 15) u48 48) u78 78),(R Z5561 u29 29)⟩,⟨(R Z1126 u118 118),(R u117 Z2848 117),(R (R Z4914 u15 15) u48 48),(R Z6318 u16 16)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7430 u16 16) u24 24),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u4 Z1836 4),Z3737,(R (R (R Z5201 u23 23) u48 48) u90 90)⟩,⟨(R (R Z514 u15 15) u27 27),Z2198,(R (R Z4246 u23 23) u62 62),(R (R (R Z5424 u27 27) u29 29) u48 48)⟩,⟨Z864,(R u121 (R u117 Z2551 117) 121),(R (R (R Z4782 u23 23) u62 62) u78 78),(R Z5667 u106 106)⟩,⟨Z1235,(R u121 Z2936 121),(R (R (R Z4976 u15 15) u29 29) u60 60),(R Z6630 u104 104)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7639 u24 24) u28 28),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u117 Z1909 117),Z3861,(R (R Z5248 u23 23) u106 106)⟩,⟨(R u68 Z583 68),(R (R Z2268 u48 48) u60 60),(R Z4476 u106 106),(R (R Z5479 u27 27) u62 62)⟩,⟨(R u68 Z999 68),Z2649,(R (R Z4817 u29 29) u78 78),(R Z5740 u60 60)⟩,⟨(R Z1392 u95 95),(R u121 Z3028 121),(R (R Z5027 u15 15) u62 62),(R (R Z6803 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7079 u16 16) u47 47) u111 111),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1550 u78 78) u96 96),(R (R Z3205 u118 118) u128 128),(R Z5079 u90 90)⟩,⟨⟨Z330,(R (R Z7824 u47 47) u111 111),Z330,Z330⟩,(R (R Z2003 u47 47) u55 55),(R (R Z4038 u60 60) u78 78),(R (R Z5305 u23 23) u62 62)⟩,⟨Z657,(R Z2345 u111 111),(R (R Z4666 u48 48) u62 62),(R (R Z5540 u29 29) u62 62)⟩,⟨Z1082,(R u117 Z2748 117),(R (R Z4880 u60 60) u78 78),(R (R Z5860 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7297 u16 16) u30 30),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1765,Z3620,(R Z5145 u60 60)⟩,⟨(R u65 Z427 65),(R u121 Z2125 121),Z4170,(R Z5367 u90 90)⟩,⟨(R (R Z757 u95 95) u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z4751 u23 23) u78 78),(R (R Z5567 u29 29) u48 48)⟩,⟨Z1165,(R u120 (R (R Z2908 u104 104) u118 118) 120),(R (R Z4926 u15 15) u23 23),(R Z6364 u30 30)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z7441 u16 16) u28 28) u47 47) u111 111),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u68 Z1854 68),Z3775,(R (R (R Z5212 u23 23) u27 27) u106 106)⟩,⟨Z532,Z2224,(R Z4282 u90 90),(R (R Z5444 u27 27) u106 106)⟩,⟨(R Z911 u90 90),Z2582,(R (R Z4790 u78 78) u90 90),(R Z5677 u60 60)⟩,⟨(R u121 Z1279 121),(R u121 Z2940 121),(R (R Z4999 u15 15) u60 60),(R (R Z6690 u47 47) u111 111)⟩⟩,⟨⟨⟨Z225,(R (R Z7692 u28 28) u30 30),Z225,Z225⟩,(R u117 Z1917 117),(R Z3978 u78 78),(R (R Z5266 u23 23) u62 62)⟩,⟨(R u68 Z590 68),Z2276,Z4494,(R (R Z5486 u27 27) u62 62)⟩,⟨(R u68 Z1008 68),Z2661,(R (R (R Z4823 u29 29) u60 60) u78 78),(R (R Z5765 u60 60) u106 106)⟩,⟨(R (R Z1441 u90 90) u96 96),Z3086,(R (R Z5034 u15 15) u62 62),(R Z6835 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7108 u24 24) u30 30),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z1692 65),Z3333,(R (R Z5092 u27 27) u106 106)⟩,⟨(R u68 Z361 68),(R Z2026 u104 104),(R (R Z4056 u15 15) u23 23),(R (R Z5321 u27 27) u90 90)⟩,⟨(R (R Z675 u16 16) u30 30),Z2353,(R (R Z4722 u60 60) u62 62),(R (R (R Z5548 u29 29) u60 60) u106 106)⟩,⟨(R Z1101 u30 30),(R u53 Z2759 53),(R (R (R Z4887 u48 48) u62 62) u78 78),(R (R Z6090 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7333 u24 24) u30 30),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1802,Z3684,(R Z5169 u60 60)⟩,⟨Z436,Z2147,(R (R Z4198 u23 23) u29 29),(R (R Z5387 u60 60) u90 90)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z4769 u23 23) u27 27) u78 78),(R (R Z5574 u29 29) u60 60)⟩,⟨(R Z1180 u95 95),(R u57 Z2928 57),(R (R Z4944 u15 15) u90 90),(R (R Z6496 u28 28) u30 30)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7464 u16 16),(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1865 u104 104),Z3784,(R (R (R Z5220 u23 23) u27 27) u62 62)⟩,⟨Z543,(R Z2237 u111 111),(R (R Z4306 u62 62) u90 90),(R (R Z5461 u27 27) u60 60)⟩,⟨Z917,(R Z2608 u118 118),(R (R (R Z4796 u60 60) u78 78) u90 90),(R (R Z5691 u48 48) u62 62)⟩,⟨(R Z1313 u30 30),(R u121 Z2945 121),(R (R Z5005 u15 15) u48 48),(R Z6764 u16 16)⟩⟩,⟨⟨⟨Z270,(R (R (R Z7709 u28 28) u47 47) u111 111),Z270,Z270⟩,Z1937,(R (R Z3988 u78 78) u90 90),(R (R (R Z5274 u23 23) u60 60) u106 106)⟩,⟨Z637,(R Z2289 u106 106),(R Z4566 u106 106),(R (R (R Z5492 u27 27) u48 48) u62 62)⟩,⟨(R u68 Z1015 68),(R u120 Z2697 120),(R (R Z4846 u60 60) u78 78),(R (R (R Z5786 u60 60) u62 62) u106 106)⟩,⟨Z1478,Z3093,(R (R Z5044 u15 15) u60 60),(R (R Z6878 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7124 u28 28),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u65 Z1703 65),Z3424,(R (R Z5099 u27 27) u60 60)⟩,⟨(R u68 Z372 68),Z2034,(R Z4122 u23 23),(R (R (R Z5333 u29 29) u48 48) u90 90)⟩,⟨Z732,Z2376,(R (R (R Z4736 u15 15) u27 27) u78 78),(R Z5554 u29 29)⟩,⟨Z1114,(R u120 (R u117 Z2835 117) 120),(R (R Z4905 u15 15) u90 90),(R (R Z6158 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7373,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1815,Z3719,(R Z5181 u62 62)⟩,⟨(R (R Z490 u90 90) u106 106),Z2157,(R (R Z4228 u23 23) u48 48),(R (R (R Z5400 u48 48) u60 60) u90 90)⟩,⟨(R u65 Z840 65),(R u57 (R u53 Z2518 53) 57),(R (R Z4776 u23 23) u78 78),(R (R (R Z5584 u29 29) u60 60) u62 62)⟩,⟨(R u120 Z1218 120),(R u121 Z2932 121),(R (R (R Z4956 u15 15) u27 27) u106 106),(R (R Z6546 u30 30) u104 104)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z7483 u16 16) u47 47) u111 111),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u117 Z1900 117),Z3830,(R (R (R Z5228 u23 23) u29 29) u48 48)⟩,⟨(R u4 Z561 4),(R Z2241 u111 111),(R (R Z4396 u29 29) u48 48),(R (R (R Z5466 u27 27) u48 48) u106 106)⟩,⟨Z966,(R (R Z2639 u55 55) u59 59),(R (R (R Z4806 u27 27) u48 48) u78 78),(R (R Z5714 u60 60) u106 106)⟩,⟨(R Z1388 u95 95),(R u121 Z2973 121),(R (R Z5013 u15 15) u106 106),(R Z6785 u16 16)⟩⟩,⟨⟨⟨(R Z280 u78 78),(R (R (R Z7745 u30 30) u47 47) u111 111),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1955,(R Z4008 u78 78),(R (R Z5283 u23 23) u62 62)⟩,⟨Z641,Z2295,(R Z4622 u48 48),(R Z5523 u29 29)⟩,⟨(R u117 Z1056 117),Z2716,(R (R Z4859 u78 78) u106 106),(R Z5818 u48 48)⟩,⟨(R Z1496 u95 95),(R Z3100 u128 128),(R (R Z5057 u23 23) u90 90),(R (R Z7013 u47 47) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14428 ok14428)
