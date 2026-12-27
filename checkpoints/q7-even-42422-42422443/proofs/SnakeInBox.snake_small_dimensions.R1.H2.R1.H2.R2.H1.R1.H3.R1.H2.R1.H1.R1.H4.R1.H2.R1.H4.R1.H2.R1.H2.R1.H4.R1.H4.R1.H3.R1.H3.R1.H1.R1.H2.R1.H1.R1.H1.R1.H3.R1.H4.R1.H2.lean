import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s25947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033171996) (lf 90117) (lf 90117)) (node (lf 16174686383) (lf 9298077849736501100602) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007638) (lf 15235268670) (lf 136354476007638) (lf 136354476007638)) (node (lf 1139548161054703836) (lf 118759872987196) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5436219409) (lf 8855247898978539700270) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504349) (lf 9150548944137946316878) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805189808295) (lf 108861046964236) (lf 135805189808295) (lf 135805189808295)) (lf 3309873)) (node (node (lf 10478020867438799912972) (lf 9298276001523035996206) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630405) (lf 8855473108646722584676) (lf 1630405) (lf 1630405)) (node (lf 15906676941) (lf 101165002326036) (lf 15906676941) (lf 15906676941)) (lf 3506533)) (node (node (lf 2751782949) (lf 117660227125306) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 1022405086678351898) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859795) (lf 108862389141536) (lf 1859795) (lf 1859795)) (lf 16107044869))) (node (node (node (lf 106501) (lf 1008918473160097820) (lf 106501) (lf 106501)) (node (lf 31339638579237) (lf 1144016568389894202) (lf 31339638579237) (lf 31339638579237)) (node (lf 140202833862863) (lf 122060287008856) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 14899789894) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 837765193840148526) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 1008923970718318676) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404901) (lf 6493974567954688507918) (lf 132506789404901) (lf 132506789404901)) (lf 3342661)) (node (node (lf 14966841499) (lf 7896044232040197341236) (lf 14966841499) (lf 14966841499)) (node (lf 614411) (lf 1022398488668962828) (lf 614411) (lf 614411)) (node (lf 16175194343) (lf 87970996813846) (lf 16175194343) (lf 16175194343)) (lf 3457393)) (node (node (lf 1400971) (lf 123159127523406) (lf 1400971) (lf 1400971)) (node (lf 1080987069898670284) (lf 1022435873407041568) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712114405) (lf 114360215797796) (lf 16712114405) (lf 16712114405)) (lf 1080977167783411717))) (node (node (node (lf 9740061028098951397380) (lf 125351037141020) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 134702591025301) (lf 9372026955618059157562) (lf 134702591025301) (lf 134702591025301)) (node (lf 123710025179297) (lf 999877191997177868) (lf 123710025179297) (lf 123710025179297)) (lf 3211535)) (node (node (lf 14429642899) (lf 9150512897748741242926) (lf 14429642899) (lf 14429642899)) (node (lf 12685090993) (lf 1080990361923141716) (lf 12685090993) (lf 12685090993)) (node (lf 909355) (lf 104463134605326) (lf 909355) (lf 909355)) (lf 3342673)) (node (node (lf 1297089471455658008) (lf 9150512901047276126260) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 114912724033677) (lf 1022425976594284558) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 90170288537626) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3219847)) (node (node (lf 1062952877965000844) (lf 125358687682646) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12618104419557713788950) (lf 1022418281623388198) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 127554489745446) (lf 17114783959) (lf 17114783959)) (lf 1135024762163740679))) (node (node (node (lf 13691363466) (lf 1144039658134208540) (lf 13691363466) (lf 13691363466)) (node (lf 33539064422427) (lf 9371909871923351961676) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859747) (lf 6936696424625011425292) (lf 1859747) (lf 1859747)) (lf 3522845)) (node (node (lf 3959644171) (lf 9298122879135705120814) (lf 3959644171) (lf 3959644171)) (node (lf 11953940561512599404548) (lf 9150621006130030886998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2056395) (lf 6051252713483388846100) (lf 2056395) (lf 2056395)) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 9371909858729212428340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122609573945543) (lf 120956211978260) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 14899429402) (lf 974899) (lf 974899)) (lf 229383)) (node (node (lf 97318524477583) (lf 139653278580836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777753) (lf 1022420481854636088) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 990895284463042616) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1144052852273938437)))) (node (node (node (node (lf 286731) (lf 16643981340) (lf 286731) (lf 286731)) (node (lf 3959857203) (lf 8265069188806141919290) (lf 3959857203) (lf 3959857203)) (node (lf 190221015138330) (lf 1022435875957178438) (lf 190221015138330) (lf 190221015138330)) (node (lf 9335178535360133824700) (lf 127555966140476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422724115) (lf 102266258800686) (lf 3422724115) (lf 3422724115)) (node (lf 12685107381) (lf 9150593980134220103758) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (lf 3227961)) (node (node (lf 14966595739) (lf 113261777895476) (lf 14966595739) (lf 14966595739)) (node (lf 1712325) (lf 9298276031209849946212) (lf 1712325) (lf 1712325)) (node (lf 1941709) (lf 990896381558767636) (lf 1941709) (lf 1941709)) (lf 3457383)) (node (node (lf 3288670245) (lf 131953878499386) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632502292496) (lf 1022431474957811738) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007157) (lf 122060555943968) (lf 2007157) (lf 2007157)) (lf 16912449543))) (node (node (node (lf 122887) (lf 1144026463994478620) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 9150548933142830039098) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038159) (lf 15235530972) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 122060556402776) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 9297996778346138517550) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17114325167) (lf 1117010363385823316) (lf 17114325167) (lf 17114325167)) (node (lf 16712016103) (lf 90169483231246) (lf 16712016103) (lf 16712016103)) (lf 3293511)) (node (node (lf 14966841487) (lf 9150422829054728552500) (lf 14966841487) (lf 14966841487)) (node (lf 13893198019) (lf 1022407284762116108) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 101165136543766) (lf 17114718439) (lf 17114718439)) (lf 3424627)) (node (node (lf 12550758539) (lf 136353267253326) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 990888686185218086) (lf 16443547829) (lf 16443547829)) (lf 117653516222469))) (node (node (node (lf 2885804043) (lf 138546787287068) (lf 2885804043) (lf 2885804043)) (node (lf 9002839869819446395028) (lf 927853679062138956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890896033) (lf 6051198665889813790732) (lf 123709890896033) (lf 123709890896033)) (lf 3178773)) (node (node (lf 3825410071) (lf 1008901980485746734) (lf 3825410071) (lf 3825410071)) (node (lf 855787295642878112) (lf 1117024657037197396) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 13355938164704931299370) (lf 122060555796494) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3490133)) (node (node (lf 1843361) (lf 1008905279020630068) (lf 1843361) (lf 1843361)) (node (lf 130306960629901) (lf 15234875406) (lf 130306960629901) (lf 130306960629901)) (node (lf 1085498367919587536) (lf 990893083426488346) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3441021)) (node (node (lf 26941189349415) (lf 138552827412566) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804653084887) (lf 1022431475763118118) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528440164409) (lf 103365904662576) (lf 66528440164409) (lf 66528440164409)) (lf 1080989262411497479))) (node (node (node (lf 13892706443) (lf 1117024657037197340) (lf 13892706443) (lf 13892706443)) (node (lf 11584834534455804051498) (lf 9372062994310682837068) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 107598678076771388835266596) (lf 90169349013516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277089)) (node (node (lf 102264984453258) (lf 8855446057362144362542) (lf 102264984453258) (lf 102264984453258)) (node (lf 125358017388738) (lf 9298239994716249522262) (lf 125358017388738) (lf 125358017388738)) (node (lf 1941613) (lf 999887088138846228) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 125356406513826) (lf 9371972909123995729972) (lf 125356406513826) (lf 125356406513826)) (node (lf 131405666967695) (lf 1022401787874983958) (lf 131405666967695) (lf 131405666967695)) (node (lf 13651122103079349665842) (lf 6789149504627947126816) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 139646432673799)) (node (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 1044959920468590648) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121530463204868280) (lf 122060556140600) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1116988373152940060)))) (node (node (node (node (lf 548899) (lf 102260219002908) (lf 548899) (lf 548899)) (node (lf 3959840787) (lf 9298086856935755857978) (lf 3959840787) (lf 3959840787)) (node (lf 15034196172) (lf 15235334214) (lf 15034196172) (lf 15034196172)) (node (lf 210015244697662) (lf 118760007204926) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10134659219) (lf 123156980039726) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 9150621001731984375886) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 990873291411587086) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 12819112079) (lf 126455917625396) (lf 12819112079) (lf 12819112079)) (node (lf 1908945) (lf 9372026979807314968678) (lf 1908945) (lf 1908945)) (node (lf 7584211023) (lf 990910675210141716) (lf 7584211023) (lf 7584211023)) (lf 3391851)) (node (node (lf 7046832169) (lf 13690896460) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573325) (lf 15234973722) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131061) (lf 7674638258362913259556) (lf 8121131061) (lf 8121131061)) (lf 927843783054671879))) (node (node (node (lf 57349) (lf 1026933971449659420) (lf 57349) (lf 57349)) (node (lf 101716973740197) (lf 8855446063959214129210) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843297) (lf 2056412) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1818844) (lf 3227913) (lf 3227913))) (node (node (lf 1220754) (lf 7896125293534955274286) (lf 1220754) (lf 1220754)) (node (lf 17114325179) (lf 1080987063388209236) (lf 17114325179) (lf 17114325179)) (node (lf 16712081641) (lf 990888684574605326) (lf 16712081641) (lf 16712081641)) (lf 3490125)) (node (node (lf 999903581619568782) (lf 7896125296833490157620) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12249124497688531386436) (lf 1022431474018287628) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 108861718052886) (lf 17114718383) (lf 17114718383)) (lf 3252619)) (node (node (lf 12685025421) (lf 15033172052) (lf 12685025421) (lf 12685025421)) (node (lf 12544308436063486623812) (lf 1022431475628900388) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 103365233573926) (lf 8121147479) (lf 8121147479)) (lf 125351037140999))) (node (node (node (lf 13624254603) (lf 1135024762163740700) (lf 13624254603) (lf 13624254603)) (node (lf 66524279119897) (lf 1008918473160163404) (lf 66524279119897) (lf 66524279119897)) (node (lf 1013431976714698912) (lf 81373255860236) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326229)) (node (node (lf 5972893717) (lf 1116988373153251374) (lf 5972893717) (lf 5972893717)) (node (lf 104465954111648) (lf 1144050653250650196) (lf 104465954111648) (lf 104465954111648)) (node (lf 1941707) (lf 5903633724897170210836) (lf 1941707) (lf 1941707)) (lf 3424599)) (node (node (lf 11208532131) (lf 1135006070466052148) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367650955440) (lf 990896381961420826) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3359103)) (node (node (lf 34637904994319) (lf 131956428636256) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976533143) (lf 1044959919260631078) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 108863462883376) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1144040757645852679))) (node (node (node (lf 2214731791) (lf 1144052852273938460) (lf 2214731791) (lf 2214731791)) (node (lf 11584834533905444192282) (lf 1080977167783460942) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9003056068993060733092) (lf 999895883695128588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407)) (node (node (lf 15944730714125) (lf 9298185929530488422446) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 9372081014206750490710) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389501029) (lf 990882087907393556) (lf 8389501029) (lf 8389501029)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 9298239976024551850036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 1022418280549646358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007251) (lf 96767761055776) (lf 2007251) (lf 2007251)) (lf 1144013269854748677)) (node (node (lf 8781505959233624260750) (lf 138555109113976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691792317210438565912) (lf 972880880249536572) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2072701) (lf 999903583497863228) (lf 2072701) (lf 2072701)) (lf 1026919677798285340)))) (node (node (node (node (lf 1597579) (lf 1080966172666970140) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 1026922976333430842) (lf 12148170899) (lf 12148170899)) (node (lf 138553499295948) (lf 124809469624400) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678910) (lf 118760409858116) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403111059) (lf 138550143057966) (lf 10403111059) (lf 10403111059)) (node (lf 2072765) (lf 9372026966613175435342) (lf 2072765) (lf 2072765)) (node (lf 66528037642281) (lf 82472901722126) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 12819062935) (lf 139650057355316) (lf 12819062935) (lf 12819062935)) (node (lf 5302231115) (lf 9298276037806919712880) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 990876590483390486) (lf 7449927727) (lf 7449927727)) (lf 3285391)) (node (node (lf 3959775243) (lf 138552156323916) (lf 3959775243) (lf 3959775243)) (node (lf 15101206733) (lf 1022418281220735008) (lf 15101206733) (lf 15101206733)) (node (lf 7852564565) (lf 7674692301558441803812) (lf 7852564565) (lf 7852564565)) (lf 927853678659469317))) (node (node (node (lf 204805) (lf 1135020364117164060) (lf 204805) (lf 204805)) (node (lf 103916265447573) (lf 9150611983537613340730) (lf 103916265447573) (lf 103916265447573)) (node (lf 193520556703776) (lf 15571116136) (lf 193520556703776) (lf 193520556703776)) (lf 3195149)) (node (node (lf 1237015) (lf 7896134300734210031662) (lf 1237015) (lf 1237015)) (node (lf 12819341473) (lf 1035953265466703956) (lf 12819341473) (lf 12819341473)) (node (lf 893003) (lf 101164599672846) (lf 893003) (lf 893003)) (lf 3457359)) (node (node (lf 53328528777241) (lf 927840484922605620) (lf 53328528777241) (lf 53328528777241)) (node (lf 12249124497688531337228) (lf 15234859020) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129722695761) (lf 14899396630) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)) (node (node (lf 15906349197) (lf 16643981396) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 118758396592166) (lf 17114800375) (lf 17114800375)) (lf 138546787287047))) (node (node (node (lf 9887580933094851559428) (lf 1035953265466703900) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11511308765289616048152) (lf 1135019264605585484) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 843875) (lf 6936669403027247153164) (lf 843875) (lf 843875)) (lf 3277079)) (node (node (lf 1269787) (lf 8412679163596036030510) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 5903651739295679725588) (lf 1958091) (lf 1958091)) (lf 3211609)) (node (node (lf 12013854883) (lf 8486466143189543338036) (lf 12013854883) (lf 12013854883)) (node (lf 12322920481182758551622) (lf 1022420479438716948) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 114359544709146) (lf 958547) (lf 958547)) (lf 3473791)) (node (node (lf 91277957943850287122169894) (lf 126459138850916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571222) (lf 124809469362224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238713) (lf 14765391920) (lf 136905641238713) (lf 136905641238713)) (lf 1144046255204073479))) (node (node (node (lf 3288473613) (lf 810743596075876398) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150619963546) (lf 8265105228598277226574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 990895281510252556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 33537319477269) (lf 9298194936729743179822) (lf 33537319477269) (lf 33537319477269)) (node (lf 15503909063) (lf 9372026976508780085344) (lf 15503909063) (lf 15503909063)) (node (lf 16980517101) (lf 999895884231999508) (lf 16980517101) (lf 16980517101)) (lf 3375461)) (node (node (lf 126455515504802) (lf 9372080995515052818484) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750412365) (lf 124809334931478) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 990895282852429856) (lf 2023635) (lf 2023635)) (lf 688133)) (node (node (lf 1369121227842846736) (lf 7896125300132025040954) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272279) (lf 15235252284) (lf 15101272279) (lf 15101272279)) (node (lf 208915598770236) (lf 990906279847919676) (lf 208915598770236) (lf 208915598770236)) (lf 13690830876))))) (node (node (node (node (node (lf 155653) (lf 15301640220) (lf 155653) (lf 155653)) (node (lf 16174686383) (lf 9371864826031473524794) (lf 16174686383) (lf 16174686383)) (node (lf 23220338762) (lf 1022431477776384068) (lf 23220338762) (lf 23220338762)) (node (lf 1139548161054703804) (lf 1044956072446328892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1204243) (lf 9150395804158429397038) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 9298122896727891165262) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266394310) (lf 990906276626694156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162419)) (node (node (lf 10805797015) (lf 9372062977818008420398) (lf 10805797015) (lf 10805797015)) (node (lf 1712327) (lf 9371981942711529554020) (lf 1712327) (lf 1712327)) (node (lf 1941733) (lf 7674692292762348781588) (lf 1941733) (lf 1941733)) (lf 3359079)) (node (node (lf 3288670247) (lf 123157785346106) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 1022418280818081818) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 114359947362336) (lf 1859763) (lf 1859763)) (lf 16107044871))) (node (node (node (lf 172037) (lf 1080976068271767580) (lf 172037) (lf 172037)) (node (lf 31339638579221) (lf 8265105217603160948794) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101321423) (lf 124809469689944) (lf 15101321423) (lf 15101321423)) (node (lf 3195139) (lf 122060556337232) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 7896044228741662457902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 1026938369496236116) (lf 1564859) (lf 1564859)) (node (lf 136904835916005) (lf 990879888481452046) (lf 136904835916005) (lf 136904835916005)) (lf 3162439)) (node (node (lf 12819030159) (lf 8264979113515059462196) (lf 12819030159) (lf 12819030159)) (node (lf 13893214411) (lf 1022399588180606988) (lf 13893214411) (lf 13893214411)) (node (lf 17114734831) (lf 90170020102166) (lf 17114734831) (lf 17114734831)) (lf 3482023)) (node (node (lf 11745452195) (lf 125358150811726) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 124809335013408) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 118758262374436) (lf 16712114357) (lf 16712114357)) (lf 1117005965339246597))) (node (node (node (lf 1006739467) (lf 126450682986524) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 9298276008120105762874) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123710025113761) (lf 78074720927756) (lf 123710025113761) (lf 123710025113761)) (lf 3244303)) (node (node (lf 14362534034) (lf 9298086850338686091310) (lf 14362534034) (lf 14362534034)) (node (lf 12685090977) (lf 1117019159478976596) (lf 12685090977) (lf 12685090977)) (node (lf 811083) (lf 107761669537806) (lf 811083) (lf 811083)) (lf 3375445)) (node (node (lf 1297089471455658000) (lf 9298086853637220974644) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 121510062301325) (lf 1022431474152505358) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488242360368) (lf 990888685379911706) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3375485)) (node (node (lf 1062952877562298508) (lf 126458199326806) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 103367511405016791359471638) (lf 1022420480646676518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 999900284157624368) (lf 16577781975) (lf 16577781975)) (lf 1144031961552699397))) (node (node (node (lf 1171471) (lf 1080990361923141660) (lf 1171471) (lf 1171471)) (node (lf 34638576115739) (lf 8855446073854818779212) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 990879888347234316) (lf 57731139018789) (lf 57731139018789)) (lf 3178785)) (node (node (lf 10404224881745549475850) (lf 9371909855430677545006) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11953940565910645915652) (lf 9298194958719975735382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056363) (lf 6789122476433113088020) (lf 2056363) (lf 2056363)) (lf 3440987)) (node (node (lf 10773348927599102173188) (lf 8486511179185817124916) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 114912858267791) (lf 124809469132820) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 6789140497428692369440) (lf 811091) (lf 811091)) (lf 5637373957)) (node (node (lf 131403519221927) (lf 131956831289446) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287348821) (lf 1022425979412856888) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 103366441533496) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 11677319196)))) (node (node (node (node (lf 548875) (lf 16912449564) (lf 548875) (lf 548875)) (node (lf 3557187619) (lf 8412643141396086767674) (lf 3557187619) (lf 3557187619)) (node (lf 190221015138330) (lf 124809335324742) (lf 190221015138330) (lf 190221015138330)) (node (lf 2089087) (lf 108864402407486) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (node (lf 1548475) (lf 9298167932724164952142) (lf 1548475) (lf 1548475)) (node (lf 62129454243941) (lf 122060555780108) (lf 62129454243941) (lf 62129454243941)) (lf 3277113)) (node (node (lf 10805764239) (lf 12080283700) (lf 10805764239) (lf 10805764239)) (node (lf 1777861) (lf 9372063007504822370404) (lf 1777861) (lf 1777861)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 3825541157) (lf 136351925076026) (lf 3825541157) (lf 3825541157)) (node (lf 12396716465226540220432) (lf 1022435873004388378) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8389599349) (lf 14765260832) (lf 8389599349) (lf 8389599349)) (lf 17046683653))) (node (node (node (lf 188423) (lf 113255335444508) (lf 188423) (lf 188423)) (node (lf 33538661720085) (lf 9298122885732774887482) (lf 33538661720085) (lf 33538661720085)) (node (lf 17114587351) (lf 127558584336488) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 14765719640) (lf 3383707) (lf 3383707))) (node (node (lf 83418980732527781374738436) (lf 9371783754641110941742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2089151) (lf 1135024762163740756) (lf 2089151) (lf 2089151)) (node (lf 136905372803301) (lf 990883187016384526) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 855771900466610318) (lf 9297996781644673400884) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 990895282181341206) (lf 16040911055) (lf 16040911055)) (lf 3473779)) (node (node (lf 11879669901) (lf 138552290541646) (lf 11879669901) (lf 11879669901)) (node (lf 14430134419) (lf 1022418281489170468) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 999895885439959078) (lf 2023543) (lf 2023543)) (lf 117653516222471))) (node (node (node (lf 9597722763) (lf 139646433132572) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 7896134317226884448332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1013431976714764496) (lf 6936642381429482881036) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195157)) (node (node (lf 5972893719) (lf 1026916379263664174) (lf 5972893719) (lf 5972893719)) (node (lf 104466222612656) (lf 1135039055815114836) (lf 104466222612656) (lf 104466222612656)) (node (lf 1958125) (lf 14765113358) (lf 1958125) (lf 1958125)) (lf 3539285)) (node (node (lf 1335331) (lf 1026919677798547508) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132676) (lf 16845488142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587504) (lf 101165404979226) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3473789)) (node (node (lf 26941189349391) (lf 139652339056726) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110881943) (lf 1022435873809694758) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 990896383437815856) (lf 66527500640313) (lf 66527500640313)) (lf 1117018059967332357))) (node (node (node (lf 13892968591) (lf 1135039055815114780) (lf 13892968591) (lf 13892968591)) (node (lf 11584834534455804051482) (lf 9372081008709192351820) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 128108474179749) (lf 990883186882166796) (lf 128108474179749) (lf 128108474179749)) (lf 3178789)) (node (node (lf 18143888236565) (lf 9371954891426951331886) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 9372026971011221946454) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 87970862596116) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 1022405086409916438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 990883188224344096) (lf 2023669) (lf 2023669)) (lf 927840484519739397)) (node (node (lf 8781442908838841073806) (lf 136355548954736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287332377) (lf 15235219512) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072827) (lf 14765457464) (lf 2072827) (lf 2072827)) (lf 1135002771930857500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963872580610506780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289668610479358230546) (lf 9371873833230728282170) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16913268957) (lf 1022435876628267088) (lf 16913268957) (lf 16913268957)) (node (lf 210015244632126) (lf 14765506622) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10403094675) (lf 125356003328046) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 9371981930616901648462) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243881) (lf 999880490666328078) (lf 62129454243881) (lf 62129454243881)) (lf 3440955)) (node (node (lf 14966595727) (lf 131953475846196) (lf 14966595727) (lf 14966595727)) (node (lf 1908953) (lf 9298276032309361573990) (lf 1908953) (lf 1908953)) (node (lf 7584210991) (lf 122060555845652) (lf 7584210991) (lf 7584210991)) (lf 3457387)) (node (node (lf 7046897705) (lf 117661435084876) (lf 7046897705) (lf 7046897705)) (node (lf 132505178595533) (lf 1022407286104293408) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566565) (lf 999895885305741348) (lf 8389566565) (lf 8389566565)) (lf 102260219002885))) (node (node (node (lf 139271) (lf 1035941170838618140) (lf 139271) (lf 139271)) (node (lf 101716973740181) (lf 9298167921729048674362) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287299617) (lf 127558584352872) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 15571058792) (lf 3260681) (lf 3260681))) (node (node (lf 12080816274) (lf 8265060175009817395246) (lf 12080816274) (lf 12080816274)) (node (lf 17114325167) (lf 1117015860944044116) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664621465828) (lf 999895883829346318) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359055)) (node (node (lf 999903581619536014) (lf 8855355988668131672116) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12248998395249496195084) (lf 1022435872064864268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040714415) (lf 118757322850326) (lf 16040714415) (lf 16040714415)) (lf 3375481)) (node (node (lf 15906349233) (lf 15301640276) (lf 15906349233) (lf 15906349233)) (node (lf 12544308436063486623764) (lf 1022435873675477028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 990896382766727206) (lf 8523800679) (lf 8523800679)) (lf 131948912214021))) (node (node (node (lf 10403045515) (lf 1080987063388209180) (lf 10403045515) (lf 10403045515)) (node (lf 1405154423310975000) (lf 1035940071327039564) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1013431976446263456) (lf 990874390789013516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162391)) (node (node (lf 3825475609) (lf 1135002771931168814) (lf 3825475609) (lf 3825475609)) (node (lf 103366442483872) (lf 1144052852273938516) (lf 103366442483872) (lf 103366442483872)) (node (lf 1941675) (lf 6789077440436839301140) (lf 1941675) (lf 1941675)) (lf 3473751)) (node (node (lf 11476967587) (lf 1144013269855010868) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898083468) (lf 1022407285298987028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 104463939911706) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3383707)) (node (node (lf 25841409253391) (lf 136354475212896) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804653068439) (lf 15235072038) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496542763149099064) (lf 114361021104176) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 1135039055815114757))) (node (node (node (lf 3288473615) (lf 98967723868206) (lf 3288473615) (lf 3288473615)) (node (lf 105015911276699) (lf 1117005965339295822) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 96766418878476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211559)) (node (node (lf 33537051025429) (lf 9371972905825460846638) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504384708614) (lf 8855473106447699329120) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693645) (lf 90169885884436) (lf 7315693645) (lf 7315693645)) (lf 3473761)) (node (node (lf 10847144904496058220550) (lf 9372026952319524274228) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125265038) (lf 1022425977131155478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007219) (lf 6936804522011184791584) (lf 2007219) (lf 2007219)) (lf 1144013269854748679)) (node (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495457816) (lf 1022435875286089788) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 208915598835820) (lf 104466221613116) (lf 208915598835820) (lf 208915598835820)) (lf 1080962874132037660)))) (node (node (node (node (lf 1335443) (lf 1116994970222805020) (lf 1335443) (lf 1335443)) (node (lf 12550824099) (lf 1080966172667183162) (lf 12550824099) (lf 12550824099)) (node (lf 123710025162959) (lf 1044959922079203408) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443547838) (lf 14765555780) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013723795) (lf 139649654702126) (lf 12013723795) (lf 12013723795)) (node (lf 16980091061) (lf 9298276019115222040654) (lf 16980091061) (lf 16980091061)) (node (lf 13282196222757368004648) (lf 990876589946519566) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3350935)) (node (node (lf 14966546583) (lf 7527109350565335220276) (lf 14966546583) (lf 14966546583)) (node (lf 630859) (lf 9372081028500401651824) (lf 630859) (lf 630859)) (node (lf 8523735119) (lf 84672461881366) (lf 8523735119) (lf 8523735119)) (lf 3375473)) (node (node (lf 1433771) (lf 139651667968076) (lf 1433771) (lf 1433771)) (node (lf 16174948557) (lf 1022420480244023328) (lf 16174948557) (lf 16174948557)) (node (lf 7852564533) (lf 103365099356196) (lf 7852564533) (lf 7852564533)) (lf 1117004865827602437))) (node (node (node (lf 204817) (lf 1144027563506122780) (lf 204817) (lf 204817)) (node (lf 134702859493557) (lf 9298185936127558189114) (lf 134702859493557) (lf 134702859493557)) (node (lf 123710025212121) (lf 5903597691702104670220) (lf 123710025212121) (lf 123710025212121)) (lf 3244301)) (node (node (lf 1252013892092182534) (lf 8265069182209072152622) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308721) (lf 1080989262411497556) (lf 12819308721) (lf 12819308721)) (node (lf 892971) (lf 999902480899211278) (lf 892971) (lf 892971)) (lf 3490127)) (node (node (lf 53328528777233) (lf 7896134304032744914996) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082829) (lf 1022398488803180558) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 6936696432321592819738) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)) (node (node (lf 846773498378748044) (lf 16912449620) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 48934106587207) (lf 15235055652) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 122060555993126) (lf 16712130791) (lf 16712130791)) (lf 1117010363385823237))) (node (node (node (lf 81000833945388945089052676) (lf 1080989262411497500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622837) (lf 1144026463994544204) (lf 16711622837) (lf 16711622837)) (node (lf 1876195) (lf 990876589812301836) (lf 1876195) (lf 1876195)) (lf 3293463)) (node (node (lf 32437539397651) (lf 8486466139891008454702) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042021443) (lf 9371954913417183887446) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958059) (lf 6936669407425293664276) (lf 1958059) (lf 1958059)) (lf 3227993)) (node (node (lf 1351717) (lf 8855401024664405458996) (lf 1351717) (lf 1351717)) (node (lf 12322920481182758551566) (lf 1022425976996937748) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 118757591285786) (lf 958515) (lf 958515)) (lf 3506559)) (node (node (lf 97318524510375) (lf 131956697071716) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 14899609648) (lf 136905641107641) (lf 136905641107641)) (lf 1135043453861691397))) (node (node (node (lf 5435957261) (lf 7896017207143898185774) (lf 5435957261) (lf 5435957261)) (node (lf 9224218816401005428890) (lf 8412679181188222074958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 103363488743436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359023)) (node (node (lf 33537319477261) (lf 9371981913024715604014) (lf 33537319477261) (lf 33537319477261)) (node (lf 127007486173379) (lf 9298276029010826690656) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177933) (lf 96766955749396) (lf 16175177933) (lf 16175177933)) (lf 3391845)) (node (node (lf 15436406946) (lf 112162668904506) (lf 15436406946) (lf 15436406946)) (node (lf 62127843434573) (lf 124809469149206) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 103364830920736) (lf 2023603) (lf 2023603)) (lf 14362001415)) (node (node (lf 11216124826914795094032) (lf 8265060181606887161914) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 16845865020) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436585663037500) (lf 114361826410556) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 13825064988))))) (node (node (node (node (node (lf 90119) (lf 15435874332) (lf 90119) (lf 90119)) (node (lf 1974449) (lf 927843783457488954) (lf 1974449) (lf 1974449)) (node (lf 23220338714) (lf 15235317828) (lf 23220338714) (lf 23220338714)) (node (lf 1139548161054572732) (lf 14765490236) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1543675923) (lf 9297969756748374245422) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860061) (lf 9371909873022863589454) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076843046387410583718) (lf 114358605185036) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565)) (node (node (lf 10805797007) (lf 9372080992216517935150) (lf 10805797007) (lf 10805797007)) (node (lf 1777863) (lf 9298240002412830916708) (lf 1777863) (lf 1777863)) (node (lf 16980484301) (lf 990895282047123476) (lf 16980484301) (lf 16980484301)) (lf 3408231)) (node (node (lf 3825541159) (lf 125356808634426) (lf 3825541159) (lf 3825541159)) (node (lf 53331750395921) (lf 1022420479841370138) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 990910676015448096) (lf 1728691) (lf 1728691)) (lf 16643981319))) (node (node (node (lf 303109) (lf 1117004865827602460) (lf 303109) (lf 303109)) (node (lf 33538930286629) (lf 8412679170193105797178) (lf 33538930286629) (lf 33538930286629)) (node (lf 17114603743) (lf 1044959922616074328) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 14765654096) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 8855274920576303972398) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 1035945568885194836) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803303) (lf 87970459942926) (lf 136905372803303) (lf 136905372803303)) (lf 3211591)) (node (node (lf 14966513807) (lf 8412553066105004310580) (lf 14966513807) (lf 14966513807)) (node (lf 13758980291) (lf 1022401787203895308) (lf 13758980291) (lf 13758980291)) (node (lf 16175194319) (lf 91269531746326) (lf 16175194319) (lf 16175194319)) (lf 3359091)) (node (node (lf 12550791339) (lf 126457662455886) (lf 12550791339) (lf 12550791339)) (node (lf 696403) (lf 1044959918857977888) (lf 696403) (lf 696403)) (node (lf 16980549861) (lf 14765293604) (lf 16980549861) (lf 16980549861)) (lf 1117005965339246599))) (node (node (node (lf 1812045835) (lf 131948912214044) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759972) (lf 9372062984415078187066) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890961617) (lf 5682263784414951669772) (lf 123709890961617) (lf 123709890961617)) (lf 3260687)) (node (node (lf 1677910037) (lf 9371873826633658515502) (lf 1677910037) (lf 1677910037)) (node (lf 12685025441) (lf 1135033558256894036) (lf 12685025441) (lf 12685025441)) (node (lf 811051) (lf 108861181181966) (lf 811051) (lf 811051)) (lf 3391829)) (node (node (lf 1297089471455625232) (lf 9371873829932193398836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 130306155323533) (lf 1022435872199081998) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 999895884634652698) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3391869)) (node (node (lf 1062952877964951692) (lf 131955757547606) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12618104419007622332438) (lf 1022424878693253158) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 101166881374256) (lf 2039929) (lf 2039929)) (lf 1144031961552699399))) (node (node (node (lf 9961448974183116652550) (lf 1117019159478976540) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638576050203) (lf 9371981929517390020684) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076773038304280644) (lf 999887087601975308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211553)) (node (node (lf 12550627475) (lf 8412724199592309817390) (lf 12550627475) (lf 12550627475)) (node (lf 13758931139) (lf 9371981935014948159574) (lf 13758931139) (lf 13758931139)) (node (lf 1663147) (lf 6936696429023057936404) (lf 1663147) (lf 1663147)) (lf 3473755)) (node (node (lf 12148056227) (lf 9298167918430513791028) (lf 12148056227) (lf 12148056227)) (node (lf 131406606508239) (lf 1044959918052671508) (lf 131406606508239) (lf 131406606508239)) (node (lf 811059) (lf 6936714450018637217824) (lf 811059) (lf 811059)) (lf 136347495137287)) (node (node (lf 105015240155279) (lf 136354877866086) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426882133) (lf 1022431476971077688) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 104465953177656) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 95663149137948)))) (node (node (node (node (lf 286739) (lf 17046683676) (lf 286739) (lf 286739)) (node (lf 3557187603) (lf 8855364999165921312826) (lf 3557187603) (lf 3557187603)) (node (lf 139103322218701) (lf 124809469542470) (lf 139103322218701) (lf 139103322218701)) (node (lf 210015244697710) (lf 990906279982137406) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3422740499) (lf 11677630510) (lf 3422740499) (lf 3422740499)) (node (lf 16980091067) (lf 9150611994532729618510) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755045) (lf 14765096972) (lf 66527500755045) (lf 66527500755045)) (lf 3309881)) (node (node (lf 12819112087) (lf 117659824472116) (lf 12819112087) (lf 12819112087)) (node (lf 1908933) (lf 9372081021903331885156) (lf 1908933) (lf 1908933)) (node (lf 7584211047) (lf 990906277163565076) (lf 7584211047) (lf 7584211047)) (lf 3342697)) (node (node (lf 7046766629) (lf 138550948364346) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078755344) (lf 124809469181978) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121131109) (lf 14899478560) (lf 8121131109) (lf 8121131109)) (lf 17046683655))) (node (node (node (lf 319495) (lf 963883575726948380) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337364) (lf 9371909862027747311674) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17114587343) (lf 1802339) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 14899937368) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840614172431630340) (lf 7600977388355065577518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819325103) (lf 1144031961552699476) (lf 12819325103) (lf 12819325103)) (node (lf 16175145189) (lf 999890386271125518) (lf 16175145189) (lf 16175145189)) (lf 3375437)) (node (node (lf 999887088542466190) (lf 9371783757939645825076) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1679437) (lf 1022418279878557708) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 103364159832086) (lf 16040911023) (lf 16040911023)) (lf 3506547)) (node (node (lf 11476967565) (lf 139651802185806) (lf 11476967565) (lf 11476967565)) (node (lf 48933972369477) (lf 1022420480512458788) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 96768163708966) (lf 8523817079) (lf 8523817079)) (lf 123151745449991))) (node (node (node (lf 10403029131) (lf 1008923970718318620) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424645268) (lf 9150512914241415659596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8302034753247350751392) (lf 990873291277369356) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277077)) (node (node (lf 2214797333) (lf 1035923578652622894) (lf 2214797333) (lf 2214797333)) (node (lf 104466222612640) (lf 1144046255204073556) (lf 104466222612640) (lf 104466222612640)) (node (lf 1941731) (lf 14899331086) (lf 1941731) (lf 1941731)) (lf 3359063)) (node (node (lf 2617548835) (lf 1080962874132299828) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 1022399588717477908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8892402629997261095088) (lf 990895282449776666) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3506557)) (node (node (lf 34637904994343) (lf 125359358771296) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976631447) (lf 124809335062566) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466164312) (lf 104465416306736) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1135033558256893959))) (node (node (node (lf 113261375774858) (lf 1135043453861691420) (lf 113261375774858) (lf 113261375774858)) (node (lf 11584834534455803985946) (lf 963883575726997582) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9003074085041039229124) (lf 91268860657676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 18143888236557) (lf 8855464071760653877294) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687948871) (lf 9298276023513268551766) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 7231862348601457147924) (lf 8389533805) (lf 8389533805)) (lf 3375457)) (node (node (lf 56628003282983) (lf 9298194940028278063156) (lf 56628003282983) (lf 56628003282983)) (node (lf 8191291231262545068174) (lf 1022407285433204758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056437) (lf 8560036935707285307424) (lf 2056437) (lf 2056437)) (lf 927840484519739399)) (node (node (lf 8781505959783715651726) (lf 138554572243056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426865689) (lf 1022425979681292348) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089211) (lf 14899675192) (lf 2089211) (lf 2089211)) (lf 12080021532)))) (node (node (node (node (lf 1204363) (lf 1008908577555300380) (lf 1204363) (lf 1204363)) (node (lf 12550840499) (lf 963872580610719802) (lf 12550840499) (lf 12550840499)) (node (lf 138553499295948) (lf 120960238510160) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884563640382) (lf 14899724350) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 131953073193006) (lf 12013707411) (lf 12013707411)) (node (lf 1548469) (lf 9150666037728258162766) (lf 1548469) (lf 1548469)) (node (lf 66528037642341) (lf 81373390077966) (lf 66528037642341) (lf 66528037642341)) (lf 3473723)) (node (node (lf 14966841505) (lf 136351522422836) (lf 14966841505) (lf 14966841505)) (node (lf 1044953874766020804) (lf 9372063008604333998182) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 8523735143) (lf 14765162516) (lf 8523735143) (lf 8523735143)) (lf 3506539)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 1022408385615937568) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 96768029491236) (lf 8389566549) (lf 8389566549)) (lf 1080966172666970117))) (node (node (node (lf 204807) (lf 1080977167783411740) (lf 204807) (lf 204807)) (node (lf 99517816152213) (lf 9371954898024021098554) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556769360) (lf 1859806) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293449) (lf 15571075176) (lf 3293449) (lf 3293449))) (node (node (lf 12080816274) (lf 9371864819434403758126) (lf 12080816274) (lf 12080816274)) (node (lf 12819341497) (lf 1135030259721961556) (lf 12819341497) (lf 12819341497)) (node (lf 909421) (lf 96766553096206) (lf 909421) (lf 909421)) (lf 3408207)) (node (node (lf 999903581216882830) (lf 9150503893848021368884) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12249124497688531386380) (lf 124809469067276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9372026984762097385646) (lf 122060555862038) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408249)) (node (node (lf 15906250893) (lf 15435874388) (lf 15906250893) (lf 15906250893)) (node (lf 12544308434414017740820) (lf 124809335046180) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 104464745218086) (lf 8523800663) (lf 8523800663)) (lf 136347495596037))) (node (node (node (lf 7453250302387237781643) (lf 1135030259721961500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405189058262892568) (lf 1080976068271833164) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1013430876934635680) (lf 82472767504396) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211543)) (node (node (lf 5972959257) (lf 1144009971320127534) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 8486511197877514797142) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 990874391325884436) (lf 1958115) (lf 1958115)) (lf 3490135)) (node (node (lf 12013838499) (lf 8265105214304626065460) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 1022408384810631188) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 108861986488346) (lf 974965) (lf 974965)) (lf 3408255)) (node (node (lf 34637770743823) (lf 138553498501216) (lf 34637770743823) (lf 34637770743823)) (node (lf 9076798002144061571270) (lf 1022431476434206768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 118759067680816) (lf 136905775456441) (lf 136905775456441)) (lf 1135039055815114759))) (node (node (node (lf 5435957263) (lf 6862999539014284247086) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150620029098) (lf 1135020364117213262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 990893082486964236) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 33537051025421) (lf 8855473078959908634670) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430036163) (lf 9298194964217533874272) (lf 14430036163) (lf 14430036163)) (node (lf 8389501005) (lf 990883187419037716) (lf 8389501005) (lf 8389501005)) (lf 3490145)) (node (node (lf 127005338427555) (lf 9298276004821570879540) (lf 127005338427555) (lf 127005338427555)) (node (lf 8781650092016033906830) (lf 1022431474689376278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 8560118000500578123808) (lf 2056439) (lf 2056439)) (lf 12482723845)) (node (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900407449987498008) (lf 124809469460540) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1711436585663037500) (lf 107764756545596) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 1116991671687872540)))) (node (node (node (node (lf 1597603) (lf 1144016568389681180) (lf 1597603) (lf 1597603)) (node (lf 12550824083) (lf 1116994970223018042) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862871) (lf 15235416144) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555359906676926) (lf 118760544075846) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161207443) (lf 7527109347266800336942) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 9372062995410194464846) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044840) (lf 999883789201260558) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3547567)) (node (node (lf 12819062927) (lf 7600896326860307644468) (lf 12819062927) (lf 12819062927)) (node (lf 647243) (lf 9372081032898448162936) (lf 647243) (lf 647243)) (node (lf 8523735087) (lf 6789122477532624715798) (lf 8523735087) (lf 8523735087)) (lf 3408241)) (node (node (lf 1400995) (lf 13825114190) (lf 1400995) (lf 1400995)) (node (lf 132506252353741) (lf 1022425977802244128) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852433461) (lf 990899681167441956) (lf 7852433461) (lf 7852433461)) (lf 1135019264605519879))) (node (node (node (lf 335889) (lf 117653516222492) (lf 335889) (lf 335889)) (node (lf 101716973625493) (lf 9371972912422530613306) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025212113) (lf 6493893502061884063756) (lf 123710025212113) (lf 123710025212113)) (lf 3326221)) (node (node (lf 10256777027746147745798) (lf 8486430111093989425198) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308705) (lf 1117018059967332436) (lf 12819308705) (lf 12819308705)) (node (lf 909411) (lf 103363622961166) (lf 909411) (lf 909411)) (lf 3244369)) (node (node (lf 1297054836503805968) (lf 8265069185507607035956) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 121509793849485) (lf 1022405085873045518) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992464) (lf 990879889286758426) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553)) (node (node (lf 1062952877965000868) (lf 17046683732) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 48934106488855) (lf 16845668388) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 14765309990) (lf 16712130775) (lf 16712130775)) (lf 1117010363385823239))) (node (node (node (lf 9887797112474236461060) (lf 1117018059967332380) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16644513972) (lf 8855401037858544992332) (lf 16644513972) (lf 16644513972)) (node (lf 1892579) (lf 84671790792716) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 1946378259) (lf 8855401021365870575662) (lf 1946378259) (lf 1946378259)) (node (lf 55531042086981) (lf 9150611998930776129622) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859787) (lf 990876590349172756) (lf 1859787) (lf 1859787)) (lf 3277145)) (node (node (lf 10773132748219717271556) (lf 9150548929844295155764) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12322920480632667160590) (lf 1022431474555158548) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 122060555894810) (lf 974947) (lf 974947)) (lf 3539327)) (node (node (lf 97318524510351) (lf 136354743648356) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061472918) (lf 15235153968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 127555160834096) (lf 136904835801273) (lf 136904835801273)) (lf 1135043453861691399))) (node (node (node (lf 3288604689) (lf 8412526041208705155118) (lf 3288604689) (lf 3288604689)) (node (lf 9224227823600260169882) (lf 8486466157483194499150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 990896381021896716) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178801)) (node (node (lf 33537050976269) (lf 9298239972726016966702) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 9372063005305799114848) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974509) (lf 7674674278363839266836) (lf 1974509) (lf 1974509)) (lf 3424613)) (node (node (lf 15436464295) (lf 113262180548666) (lf 15436464295) (lf 15436464295)) (node (lf 62128917192783) (lf 1044959918186889238) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 990896382364074016) (lf 2056419) (lf 2056419)) (lf 15301640197)) (node (node (lf 1369155862660448272) (lf 8855355991966666555450) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16711885015) (lf 1022431477373730878) (lf 16711885015) (lf 16711885015)) (node (lf 1711436585663037500) (lf 990910677894496316) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 688156))))) (node (node (node (node (node (lf 155659) (lf 16107044892) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 7896134307331279798330) (lf 1466419) (lf 1466419)) (node (lf 23220273178) (lf 1022431477910601798) (lf 23220273178) (lf 23220273178)) (node (lf 1139548160517701820) (lf 14899707964) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1812111379) (lf 9371756733043346669614) (lf 1812111379) (lf 1812111379)) (node (lf 68723570810909) (lf 8855446074954330406990) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 990910674673270796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577)) (node (node (lf 12819112091) (lf 102266661453876) (lf 12819112091) (lf 12819112091)) (node (lf 1908935) (lf 9372026978707803340900) (lf 1908935) (lf 1908935)) (node (lf 2072813) (lf 103364025614356) (lf 2072813) (lf 2072813)) (lf 3424615)) (node (node (lf 7046766631) (lf 126456320278586) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192721) (lf 1022425977399590938) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 118757993938976) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16912449541))) (node (node (node (lf 565253) (lf 1135019264605519900) (lf 565253) (lf 565253)) (node (lf 33538930286613) (lf 8855401027962940342330) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202699579599) (lf 15235481688) (lf 140202699579599) (lf 140202699579599)) (node (lf 3416479) (lf 14899871824) (lf 3416479) (lf 3416479))) (node (node (lf 46732801187861) (lf 9150422825756193669166) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 1080981565829988436) (lf 1564847) (lf 1564847)) (node (lf 16175145191) (lf 999889286759481358) (lf 16175145191) (lf 16175145191)) (lf 3260743)) (node (node (lf 14966841495) (lf 8855274923874838855732) (lf 14966841495) (lf 14966841495)) (node (lf 13758980235) (lf 1022405085738827788) (lf 13758980235) (lf 13758980235)) (node (lf 16175194287) (lf 96767089967126) (lf 16175194287) (lf 16175194287)) (lf 3391859)) (node (node (lf 12550758563) (lf 131955220676686) (lf 12550758563) (lf 12550758563)) (node (lf 712787) (lf 15235022880) (lf 712787) (lf 712787)) (node (lf 16980549813) (lf 14899511332) (lf 16980549813) (lf 16980549813)) (lf 1135020364117164039))) (node (node (node (lf 1812062219) (lf 136347495596060) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759956) (lf 9372080998813587701818) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890961569) (lf 5903624713299868942348) (lf 123709890961569) (lf 123709890961569)) (lf 3326223)) (node (node (lf 2214797335) (lf 963865983540953134) (lf 2214797335) (lf 2214797335)) (node (lf 12416589985) (lf 1144040757645852756) (lf 12416589985) (lf 12416589985)) (node (lf 614443) (lf 118756785979406) (lf 614443) (lf 614443)) (lf 3424597)) (node (node (lf 10625756950164750401552) (lf 963869282075836468) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121509793800333) (lf 124809334865934) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 96767358402586) (lf 132507191877809) (lf 132507191877809)) (lf 3416479)) (node (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 1022425978204897318) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 999902483180912688) (lf 66528440295513) (lf 66528440295513)) (lf 1135030259721961477))) (node (node (node (lf 9961593089371192508422) (lf 1135033558256893980) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 32439015923739) (lf 9298239989218691383372) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076773038304280612) (lf 87970325725196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321)) (node (node (lf 12550627467) (lf 8486511175887282241582) (lf 12550627467) (lf 12550627467)) (node (lf 15369609413) (lf 9150666042126304673878) (lf 15369609413) (lf 15369609413)) (node (lf 9224444023323630321834) (lf 990879888884105236) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139)) (node (node (lf 15369412773) (lf 9371954894725486215220) (lf 15369412773) (lf 15369412773)) (node (lf 122609573945487) (lf 15234924564) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 90170691190816) (lf 679987) (lf 679987)) (lf 139646432673797)) (node (node (lf 7010555477762724118670) (lf 138553901154406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 990906279579484216) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1008901980485435420)))) (node (node (node (node (lf 548883) (lf 927843783054671900) (lf 548883) (lf 548883)) (node (lf 3959840803) (lf 9150512904345811009594) (lf 3959840803) (lf 3959840803)) (node (lf 138553499295948) (lf 1044959921408114758) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884563640382) (lf 114361960628286) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422773267) (lf 117659421818926) (lf 3422773267) (lf 3422773267)) (node (lf 12685107381) (lf 8855473096552094679118) (lf 12685107381) (lf 12685107381)) (node (lf 57731273498665) (lf 14899314700) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 14966595735) (lf 123157382692916) (lf 14966595735) (lf 14966595735)) (node (lf 1777873) (lf 9298240003512342544486) (lf 1777873) (lf 1777873)) (node (lf 8523751535) (lf 114359142055956) (lf 8523751535) (lf 8523751535)) (lf 3359083)) (node (node (lf 3825606697) (lf 139650460008506) (lf 3825606697) (lf 3825606697)) (node (lf 14027448525) (lf 1044959918455324698) (lf 14027448525) (lf 14027448525)) (node (lf 8121131093) (lf 127554087092256) (lf 8121131093) (lf 8121131093)) (lf 927843783054671877))) (node (node (node (lf 581639) (lf 1008919572671741980) (lf 581639) (lf 581639)) (node (lf 93091568025196665124454420) (lf 8412724206189379584058) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1144037465621446862) (lf 1859804) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211529) (lf 127557845188696) (lf 3211529) (lf 3211529))) (node (node (lf 12080816274) (lf 918829987132964910) (lf 12080816274) (lf 12080816274)) (node (lf 140200551866543) (lf 1035951066443415636) (lf 140200551866543) (lf 140200551866543)) (node (lf 16712016101) (lf 91268994875406) (lf 16712016101) (lf 16712016101)) (lf 3457357)) (node (node (lf 999903581619568790) (lf 7600977391653600460852) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 104463671476246) (lf 17114718415) (lf 17114718415)) (lf 3539315)) (node (node (lf 11879620749) (lf 14362001492) (lf 11879620749) (lf 11879620749)) (node (lf 48933972254741) (lf 1022424878559035428) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 101166210285606) (lf 8121147495) (lf 8121147495)) (lf 125351037140997))) (node (node (node (lf 11476770955) (lf 1080981565829988380) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 963882476215369804) (lf 1515577) (lf 1515577)) (node (lf 1013431976714764448) (lf 999880490532110348) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293461)) (node (node (lf 3825410069) (lf 1080959575597416494) (lf 3825410069) (lf 3825410069)) (node (lf 104466222547104) (lf 1135043453861691476) (lf 104466222547104) (lf 104466222547104)) (node (lf 2056429) (lf 127552879132686) (lf 2056429) (lf 2056429)) (lf 3408215)) (node (node (lf 3422855203) (lf 1116991671688134708) (lf 3422855203) (lf 3422855203)) (node (lf 8707800064226900869260) (lf 1022401787740766228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 103364428267546) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539325)) (node (node (lf 26941189316623) (lf 126458870415456) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653068487) (lf 124809469280294) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164280) (lf 107763951239216) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1144040757645852677))) (node (node (node (lf 1140973581) (lf 1144050653250650140) (lf 1140973581) (lf 1140973581)) (node (lf 11584825526706189451290) (lf 1008919572671791182) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9003074085041039229092) (lf 990888684440387596) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260709)) (node (node (lf 33537319477275) (lf 9150611976940543574062) (lf 33537319477275) (lf 33537319477275)) (node (lf 12027664488512300269574) (lf 9372062999808240975958) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194637) (lf 7674584206371291693076) (lf 7584194637) (lf 7584194637)) (lf 3408225)) (node (node (lf 10846892702916925472774) (lf 9371981916323250487348) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8781587041621250719886) (lf 1022408384944848918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 990888685782564896) (lf 2007267) (lf 2007267)) (lf 98961684070405)) (node (node (lf 8781505959783715618958) (lf 139654083887216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769369) (lf 1022431477239513148) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056379) (lf 7674701321951836094524) (lf 2056379) (lf 2056379)) (lf 1008905279020367900)))) (node (node (node (node (lf 1335435) (lf 1026922976333217820) (lf 1335435) (lf 1335435)) (node (lf 12148170915) (lf 1008908577555513402) (lf 12148170915) (lf 12148170915)) (node (lf 16913244364) (lf 124809335406672) (lf 16913244364) (lf 16913244364)) (node (lf 1148555360443678942) (lf 127556100358206) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161191059) (lf 136351119769646) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 9298239990318203011150) (lf 16980091061) (lf 16980091061)) (node (lf 66527500738601) (lf 5903633721598635327502) (lf 66527500738601) (lf 66527500738601)) (lf 3506491)) (node (node (lf 10403111055) (lf 138550545711156) (lf 10403111055) (lf 10403111055)) (node (lf 1663051) (lf 9372081023002843512934) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 14899380244) (lf 7449927759) (lf 7449927759)) (lf 3539307)) (node (node (lf 3959808043) (lf 136353133035596) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353743) (lf 1022413883174158368) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566517) (lf 7674674287159932289060) (lf 8389566517) (lf 8389566517)) (lf 1135009369000722437))) (node (node (node (lf 139269) (lf 1117005965339246620) (lf 139269) (lf 139269)) (node (lf 103916265447589) (lf 8486529196882861523002) (lf 103916265447589) (lf 103916265447589)) (node (lf 193520556769312) (lf 2056414) (lf 193520556769312) (lf 193520556769312)) (lf 3326217)) (node (node (lf 1474709) (lf 927837186387722286) (lf 1474709) (lf 1474709)) (node (lf 12819341489) (lf 1144037459110920276) (lf 12819341489) (lf 12819341489)) (node (lf 893027) (lf 999900281875922958) (lf 893027) (lf 893027)) (lf 3440975)) (node (node (lf 1318945) (lf 9371864822732938641460) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 1044959917515800588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 14765178902) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 12684927117) (lf 16107044948) (lf 12684927117) (lf 12684927117)) (node (lf 12544308436063486509076) (lf 124809469263908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 108862791794726) (lf 7986798679) (lf 7986798679)) (lf 136347495596039))) (node (node (node (lf 1155085) (lf 1144037459110920220) (lf 1155085) (lf 1155085)) (node (lf 1405189058262794264) (lf 1117004865827668044) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 827491) (lf 5903651734897633214476) (lf 827491) (lf 827491)) (lf 3227927)) (node (node (lf 5973155865) (lf 8265105211006091182126) (lf 5973155865) (lf 5973155865)) (node (lf 8338874188302428700867) (lf 8855446079352376918102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056431) (lf 82473304375316) (lf 2056431) (lf 2056431)) (lf 3178841)) (node (node (lf 11476983971) (lf 8412679166894570913844) (lf 11476983971) (lf 11476983971)) (node (lf 44535523106831) (lf 1022418280415428628) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 990906277566218266) (lf 958563) (lf 958563)) (lf 3441023)) (node (node (lf 34637770711055) (lf 139653010145376) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191327264458147414166) (lf 124809335144496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 122060556075056) (lf 136905775325369) (lf 136905775325369)) (lf 1144046255204073477))) (node (node (node (lf 2214731789) (lf 7600869301964008489006) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029082) (lf 1144027563506171982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 101164465455116) (lf 57731273252903) (lf 57731273252903)) (lf 3260711)) (node (node (lf 18143888187405) (lf 9150620984139798331438) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430101703) (lf 9298240000213807661152) (lf 14430101703) (lf 14430101703)) (node (lf 16175177957) (lf 990888684977258516) (lf 16175177957) (lf 16175177957)) (lf 3514795)) (node (node (lf 11678310562) (lf 9372062981116543303732) (lf 11678310562) (lf 11678310562)) (node (lf 1712209) (lf 1022435872735952918) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 101165807632416) (lf 2023651) (lf 2023651)) (lf 12482723847)) (node (node (lf 62125695688721) (lf 7600977394952135344186) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691900407449987481624) (lf 1044959920737026108) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 208915598835772) (lf 108864268189756) (lf 208915598835772) (lf 208915598835772)) (lf 12482723868)))) (node (node (node (node (lf 106663500726410) (lf 927853678659469340) (lf 106663500726410) (lf 106663500726410)) (node (lf 1482805) (lf 1135009369000935482) (lf 1482805) (lf 1482805)) (node (lf 15101321431) (lf 124809335472216) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 14765572166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013756563) (lf 7600896323561772761134) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 9372081009808703979598) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282196226605860028456) (lf 84671925010446) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195205)) (node (node (lf 14966546575) (lf 837768492375031860) (lf 14966546575) (lf 14966546575)) (node (lf 614467) (lf 1022395190134030348) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 990879889018322966) (lf 7449731119) (lf 7449731119)) (lf 3441009)) (node (node (lf 1532075) (lf 117661569302606) (lf 1532075) (lf 1532075)) (node (lf 16175079633) (lf 1022431475360464928) (lf 16175079633) (lf 16175079633)) (node (lf 16980582645) (lf 990906278237306916) (lf 16980582645) (lf 16980582645)) (lf 113255335444485))) (node (node (node (lf 335897) (lf 123151745450012) (lf 335897) (lf 335897)) (node (lf 134702591025317) (lf 9298239979323086733370) (lf 134702591025317) (lf 134702591025317)) (node (lf 123710025212065) (lf 990869992742436876) (lf 123710025212065) (lf 123710025212065)) (lf 3162383)) (node (node (lf 1252047977019793414) (lf 8855364992568851546158) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819243169) (lf 1144039658134208596) (lf 12819243169) (lf 12819243169)) (node (lf 909387) (lf 990896381156114446) (lf 909387) (lf 909387)) (lf 3260753)) (node (node (lf 10625756950164750401552) (lf 8855364995867386429492) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121510062301381) (lf 1022413881966198798) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992432) (lf 87971265249306) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3187075)) (node (node (lf 1062946280492531852) (lf 123159664394326) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12618104419557713788998) (lf 1022413883576811558) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 14899527718) (lf 17114783975) (lf 17114783975)) (lf 1135024762163740677))) (node (node (node (lf 13758472331) (lf 1135032458745249820) (lf 13758472331) (lf 13758472331)) (node (lf 34638710399003) (lf 9150548943038434689100) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 6493974566855176880140) (lf 1859779) (lf 1859779)) (lf 3277083)) (node (node (lf 3959660571) (lf 9150548926545760272430) (lf 3959660571) (lf 3959660571)) (node (lf 11953868503918561476612) (lf 9371972927815693402198) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859755) (lf 84672327663636) (lf 1859755) (lf 1859755)) (lf 3359067)) (node (node (lf 10773348921001831055364) (lf 9298122882434240004148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 1022435872601735188) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 14765211674) (lf 974931) (lf 974931)) (lf 229381)) (node (node (lf 105015240155303) (lf 138553766936676) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798001593970114710) (lf 16845766704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933528) (lf 7674692312553558081592) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1144050653250650117))) (node (node (node (lf 5436088337) (lf 8486313017503677579310) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 8855401038958056620110) (lf 1548349) (lf 1548349)) (node (lf 128108608413863) (lf 104463000387596) (lf 128108608413863) (lf 128108608413863)) (lf 3244337)) (node (node (lf 10478020867438799962132) (lf 9372026949020989390894) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035945575865442498) (lf 9372081019704308629600) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484325) (lf 990893083023835156) (lf 16980484325) (lf 16980484325)) (lf 3457381)) (node (node (lf 126455515504802) (lf 12482936890) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750412305) (lf 15234940950) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056371) (lf 104464342564896) (lf 2056371) (lf 2056371)) (lf 15435874309)) (node (node (lf 1450159) (lf 9150503897146556252218) (lf 1450159) (lf 1450159)) (node (lf 16711950553) (lf 138003474792510) (lf 16711950553) (lf 16711950553)) (node (lf 139104664527069) (lf 999917877149237308) (lf 139104664527069) (lf 139104664527069)) (lf 14362001436))))))
set_option maxRecDepth 524288 in
private def p25947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3e3a187530d1e037c13747459e821d127d4c14905a13e9e10281c4878f15c41e385e29f4b164c27885f49f4716e47c74fa19b36341c1148de29f3f0c7471e4f9d81e22e02727c1971c9d3e6e6758c6701e234fa7ccc525072e153a7cbc4a50a42152a75dc3a7080934ee2fa87519d761d4235cc7230d71318662c8c6101e234ea62cc0eb01ee316274dce9b0d1d3df61d78f7c9f2b0a541214e8b9d1615a27c9c18117a107760ee81e504f93dee0208f7b00b93e4629283970a913e3e29186189f1b08140df4f2388563c8a36fc6df0ea61bb421a4f8b8a4e080c2a54f8788b63e1a7c4c7550d2209a2383c7070e721ada7c3c5a1095611b237fc7230dfd3e1621184529f071cc431880409ebf3d7c0204f6380823d8c0ae4f818dfa1ce43a446d78dae194e39f86529eff1c2437247278e8e1c9c2b44f719ee2195a7bec3f701561b6636c864b8e82192a7bdcf6f0c5d3de633381469d5b021405e46399d5a18e27bbc98d1edb3db44fa459b8b361ca639c87290ad11b6e39886da9eeb198c31fc73f0c7d3dce09f86db1ee31cc433346d38b6e0efc36984789edf1d0431c4f6d853e22622bac57509ae15b425885491ed70c3c2ef4f698c721d0432a4f678d860eca7b2c04102be3d8e336862e9ec30fdc319c0410c661b727afc6310e621af27aec2c10a951b9e2da83a7080a1b9c37b86970eb609b426086149eb7080429381ec9eb3032406b83c09eaf38f42ca84b90be5102e136869908153d5610e821b06490abe2f68531055d1a6634c869d0dd13d4e2f685bf0a5218627a8c4391cfb39f436f4f2b9e561862368c7390da13a5606f8e949e9f1a7434c4f4d83fe07b2384c7230e1138fe2128e3e9e970bf424147518ea21a3c3078f498ac209a27a3c6ef086d3d1674287429e870a3473bc5ef1ced3d063a386ee8d671d0c3a986b29d8f11647634f3f8b6614543064f3d85da11e2773c6f51dcd39de73b82748c0713e43014f3b863a3ce679384069e6f0c74734c3a7080518162f786050c0e15cc73446698cd23cd631980408d131cc4344468d8dd61a32799c3a707813cc627d85489e5f143c77c4f2d8c561832795c57b04e93ca6287860c9e4f03647394f258a4e153a389c71309913c8e29186169e43170430b46278c4e1d1278fc37b0a8118ae3a887550c56189c3a186e11d833b0478ec4b90bf13c6e18d8e3c9da70c6c27a8ed29e3306942734f1780d60dc277cc6f51dce1b7c306862b0aaa3be278ac7530dbd3b9e2038405097e3b9a789c6ef08713c4628d86129e1f148c30e46f58ea21d5431586270e861b8478746298c521bd2759c0411d660962787c407080a12e4786c5590be53b8e1f183c08cf717bc77143dd9d7619ea1ebc3dd0af20f5a785c52509cd0ca61958329003d3c262d985150c1d11f622c847c9e0f0c8c75245fd8b2a17f2157c2af0c313c1622e846102f11c3e315870f09913c0e2fd8f0189921d0c3a9870e9dff080c1674efd89fa06f410081789df718a43734ef98e8617ca77bc4f51deb3bc42f98ef38e8618ac36f87511cb93bc618e851b0aaa15643068eef9cf6100a776c7470dc10c9e276850f1daa1832192c327064a007a775c60d1cf739ec3704ee98aaa17ca773c55f0c193b9622f8461003d3b8e151827c9dc316d430646af8e461aba76fc40d0a0a181a76ec53f1db71d143a3871c9db338ec38d4ea58a123a9276bc5930be53b5618d8ed38eaa189c37087510c561d0c2f9855908053b46287860e82ff1d0c31587510c1905660ac817e9d9f3aec3a84ecd89b6135c14582749d971ce438347118e221322764c2991d213b1e176847c8da71c2439186d29d8b132437287230e2539b673686149d87037c7374ec1880615642fb4ebf8976131c2a081cb06b51ab620183350dbe1d4c3564ebd8dbe3aee3a987429d7305dc296817a9d6f05dc29680049d6b095c0208eb38d1618ce38c8632849b05440b44243848615cc12641df83be05da758c0cd010e02a40a08eaf8c963ab63a086649d5701dc09e4097812e02542c34ea9842a09d2753c5a3016d3a962f7819f09cd3a8e295832309cd3a860c78252815f024c0574e9f80c214240de466d8e8219b2002c15102f50006005800500020104177862d0d471cfc3514e9d8bda16e474b4e9b8c561d0c2fd4e998d1e1a5c31586290e861b9c20284070ab212e42fd4e978a620aa430c4e9584de3a4e2b384089d2317ac27f85a50c053a3e74685fb0e8618ac347872504d213142b44e8d896e12ec2b482691d171ca439c8692816b024405a4e8987460f8c1df4e878a660dd2742c7530d1d3a0e1388e819ca2183a73fce57086939f63a986ec9cf7189c3aa4e7986f20c6419a4e778ae6180a73ac379087139ce1518e718bde067c14582789cdf0a7c28e81970c2639b6728826c9cd7029c1d94e6989a609d2733c5050821399610a824a9cc70f8c21a4e6188b611b272fc6570e62190a72ec51b063a18342af84029cb7096c1234e598616177a72bce3b0dd9394e2f58e529cab167c7234e538a0e180a728c7550d231d1c3484e4f841209a2726c5eb0c05392e1bc84349c93169c723c5eb0a0e1822722c1bd05760912721c6df0dc218ac31387430eaa39062f984b50c191c463a387109c7f17b4155861c9c7b0e942014e3b8ea61d4271cc6290eb538de18c82ed06b1) (q (ReplayFast.packedGroup 6 0x702832c3a7074a2a9a831ce9904d541868308971050228fa830c287050a249a391c4cb09a61c8a82fc56b0ae6186482ec4db04e9416e75e8406a0230e8c808447382ce140c2395059854a411282bc5951f963af478d5055841209ba829c53309cd414672b8436a09f067c13a4eb583163ad2826c59507c617dc3a28436a0971b1c37e87290766088c2e8504983263d7e7af838aa07316b481c50478c4e17ca76bc4f11dad41160cf904082cb05940de5031874a40c2811c5bb2045410e17e836aa0830a2474b503f8946177a81ec5bf0a52185a81dc3a70b6a40e62c5817f9c86100c25c84bf02fe17ca81bc59d0e5140c62ca8fdd1c86100c3aa9030a06b096c2f04e418dde1bb43138e3b1c8140ce71d8403206312fc306502f8912177a816c48905d6120a811c4a3204540ae77d8404a047120c24284cb0a5a408c0bb50299d9e17d2813c0a7050e0ed42fa90258d921d32811c15108dd3cf67e583791e7a1d32804c58b0b623fcc1f28e3d05d61b8c8048482a04316341d383e520053f462068fd0a03f1ca43718402a037164c80d501d87fe12a42ef501b89e23f0280cc2330165405e14385f4a02b16547e5501385be1a6c020501187ca0efa300c4ff0b4a1802807c305060e177a806c725201717343668732a0131bf424485cca00f361c6c083bd1a4111b6257846c85cf14041738e60a00b3bec38a4fd589fe3f52801c2dd1fd13ac62cf8eb120030c4c2f14fff8c4e1cd27fec3191d7d3fee1f18f479fba3d1a7fcc5071f993fde0f681ef034605ea7faceed08053fce1d383e51c7a3fc61df86d10dc51a06340862e9fdf3f7c2034fed9b1e361c2e58d769fd718bc34081fa98b313cc62c4fe99d2a3c6a7f3c391081a11427f2c16704893f8e3aa8eed1e353f8669783bd1c213f7e75e85f49fbb3bb43138f569fb7188c3204fd9817a3f5e32986249fab16947304fd38336139a7e8c5050c010aa615485310c393f3e1d886c90e013f3614c8e4c9f9713d42f94fc98b8219fa7e3cebd0bed15e61bc85789f7f065c7df4fc58b163f0e27a8f2b1f833af42f94fbf850a17d47a2cf4504d93b5618e8ed51c793ef635c86e49f7714147264f218a5e3c827d3c3e71c593dee1f484349e7b18a421a4f2b874e3c8e18d84029e0714bc21086169dab1b9435c835a9d7f065c1428f029d63167c2f04ead863a100a74ac3b11cb31b1c3714e378b1e0fa42e641fd810207f262cc2dd08c91d4e1f385cc8e8f065c13847418b7214bc30b46b78d6e1b441df436d89b20db239fc0d31d691ce61f285cc8e6f00847bd47318a3e3afa397c45b1cb11b4e22c86d28e5b0c6c74a472b81d63ac2236c45b08d91c962db8f3c8e4717b4795472189da3b522bcc5171c6d0f1e2bc83c683bb17bc0ee471981f2316238bc02b1d591c0e2f68f228df713f47d3446588ae1192054c023015111e622c847882bf00940af4161804a05820aec02502b90b8601382e085bf009c16f42e3804e0b8a02cc02100b1016e010805a80bb008402e40bd805602f205fc02b017d02ee01580ba815b008c056406580520192033c02900cd05c6016817082e700b40b9416f805a05ba0b1c02502c502ae01180aa85e300bc17842f3805e0bca177c02f05dd11ee22c847a8d8b1d1c36246f78e8e1bea31bc7530c6d1b363a987028d7f1d4c36640138e32004a33bc7190ced19be38c866e8c8b1c6432246a78e321afa34ec7190d4d19d639886748caf1cc432b46618d3a198236ac6f70da91b2637b86c88d631bdc35847138e461c4a386c7230e411bf639c87368d0b1ce434246c78e721b1a350c7390df91a6e34d86a08e171a6c38646c18d361b02355c69b0d551bae375870a8d031bac34046798dd619e2311c7410c451a7e3a0869e84271cfc10946218e7e1882338c73f0ce115a639785688e2b1cb42b446838e5615a231bc7250ad1132638b84c88c6b1c5426442138d06084a020c637008118be31a80408c5b18bc02046258c5a0102009c6250025188e31180129f730b742798599066e015c0e1815b08d139b614f851d01be065c73646e18eaa1d1c370840888cf115c233446988ae11a27d7c45f1f5d3e8e2f68fa29f1f17b47c7437187260dc27a0c4fb1e813e1e0cd8f5a9e1f17b478746038bd6180a790c5ed1e413b7e2f58ede9d53146c7704e978bde3aa233fc5ed1d2d186e2f6861a8c3317b430c461d8bda187230bc5ed0c2d187e2f6861e84fb17bc13e42d788be0b5a243c45d090d11be22d846e88e3116c238448588ba1212241c45d090509d62f7827484ef17bc13b42798bde09e213dc5ef04f511ce22d84728c1317ac30446078bd6181a300c5eb0c0118c627b8f868c43188400941fd808218c4398867f03f93ede02080a90c9618ba02ac587014601527bec4df0352069c2c383a987520eac00f4e399af637ec2198e0080ab137c02a46bb81a2009c7be405589ba015477246158a360d6c30a8e390d753ed62b785770bbd3ece2d084ab0bbd3d2e2de852508ba12947a54e5988c2137c0b481be998333040e78db488db168472c846c9f63351c0768c728bd316f41ec85710bc5179e2f3856b0bd135f663e8d0901ee35f27d7c30506160b5a7d6c0eb01ee316a1b8c52506460dc27d5c41708a9310664e8c9301e231027a0c5250726153a1cac52509620e542a445fb8bf6) (ReplayFast.packedGroup 6 0x330c8d291b38922125442c51b18c7e01928d7d1350cc546b600a8060a357031c05e51a9805e00ac5b951a788b61174552848d15452fae61c8c270b962faa8d2c45b08ba468e431848d10b5468622e846102f5467e22d846102d1467672c83b2a01f30141d78c268dd71bac3174f6b984e30742198ba69987116c22e886990ba21a424588648d03116c22e88451086122c42041f98d0207e264fc5770ade0c447b54c958aee15bc80747b7981a308c1de8b7a8f63024c3d6c04d1dc91eae18e84068e57143c2d6860e88df16a42374031805600c464c46338c660fc2240c5031cc100c60178cc5233a12040178cc500620c1c667919f198e0c040618cc3003602640488c9f192a1ec41d787b70f56172c1f38cb90f5a09740a4821f0e5632923d8c02f198a168c18085a102d2330c65483af08c61ec28cfc02f060a3312240c481005e33148cec3d119992d2e332864b015112060168caf005e33148ce848116922d2c04d519d805a32bc061801b02f5466e04880c2a33311fc24085dea20b0e9c882487d8b2e164c43e51978436069c13a519582ee121a8c9c38306fa22b27f2c58d1fc945962dc9164a3230fa489ec5ad227a10da8c7c3a70811463600d8168a317148425285489e8f0fa47a3518989f242de14890b6a30f1ccc2e851858b6a05fe1d3817ea30740a43064e77874e45ea2a9c19f1ced15462a984cb0aa1460627d839d0a911c9622c8724a2ff15ec85d517d8b3e180a8bdc5f31d7a3ab28bcc6df1d5939f673e8f7aa2ef16c41f391758be645ce7ff85cc8ce30634338500d8a221164248900ca2e31b343a1516f8e961c3429e516d8742389a8b5c2fd0b860f527bccf831ef145a624a85cc9d47117475151678a5e45961528618a2c70a5412246f78dee119a8b0c2990a0e181a8afc5cf22bb1bf438f515b894245662908548a2af1c4c34147018dfe1b92358c6b10e01455635c8358a2a73ab48a8cefb0e9a17e28a7cebd080945363788434a297143c27783830a79452628290b4a28715ec1224e6589da17e2722d1430eb122860588e648fd3059c28181bc8fcb13b43f287e9228a17e42f9827f0b12162c2c988a1114e23bc10a819f0a0639128a3d1070ead3f9624a84649143162c2cb88828fd31f9427685f30b161fa237bc6f70e691f967f284ed013a22843f29145850a17e28a1c70d0a7d3f96276809d0bf217cc2c485930b2e232c43c821504fe096c7f2514189da17ca89fc597050617d289ece570c1944ee27685970be544e6284834aa26f11dc719446f8a0611ba7bec5ef1ef902762ca85f28137030c04e809b0b0d1aae19185332249191e355864686a705d429681e8869b0ebc04280ac86930d4c268834c867b0d2419e84e68c9f02a4129868d0c9d05c623b8170a26b194c05d5133804201ec31251318036005c074512f810e03ac055512d847a02ca32ec6ab0cb90dce1d782d505bd0db61b68372a25714a430f4f65886638b2338c02d004a05347b281710ce2189231ec2df0d3618f2894c0bb001a05ba893c4cb09b20d42892c5091fa5448e34d8650a24314ec71a4f65804a122c7b2510989da442288fc4d109ca06f21a2c5a70c110cee19d834509cd44760c580250056032479a511b877a02f288cc09f0b0d445e04280aaa22b05540b451138152001c02c5111812602c2887c04d00c119067b78640a21b3e24307510b809e0182884cedd0be5441e37e85cea20b16c41f383bea20718dc3995101811602ea6c8c1830302364287fc04700cd43f603f8075194143ee6048bcb08ee309224fc62f0dd6127a87cd0f912ee167456850f98b1e16444a950f787520f62813c597204d43d637e8756a1e705340ae50f19d9e17e2877c3e3014e43b61d183b2a1d702a4874c64b0ca9439e7338e4ca1cb147430750e3814e08b2870c37914b943261f190c91dc5437e0c68f34a1bb162c2fb50db84ee09e42bd84db0c3143661f18436a15b13cc85650d786360cda86ac0a70769434e28e88e8a1a316b43084ae7a1a22a9c1f48ae6a1a30f9c1f18ac8a19f167c2ef50cd8b6a1842865c4f50bf1432621b86bf0dd9431e2af84bf080543163ad874d0c26184425a8ee8a05f0f8481750a38b5a428a861c52b0b860bf424150c18c2213042b08270a17f0a0c72750bd9e22283285dc28b209d42e62ca85f6a16f169c7264723854a0a3482f87231c9942d62d382971c9941ee83d826ea167066c0e050b1833607b2857c3a5080942b616e84689efb08547be8e96a1570c7428f835ca1532a5c17e8b0ea14f39ec20350a58b523f92851c5f31d9e1842850c6c50ea9418e14280df20c540e61d29038a13f0fec846505d8c3618742bd905ca13b0e4419190438a56410a811c5a12045426e2618402a1331b143674ecd854a186c30e857b1d99425e2dc861aa12b012c00f509387ce1742848c51d11e91b9e06f86e6a0ef0a8483b508f854207fc167508d8b7a420a80bc597202d39160b38e4504e9422e0cf82750ae64072844c5b92105421e1f283c0a10b0f941d850838b46096c2f1508189b6410283fc5971c863b9a237c16708dd41f610a8276a0f7131c2035079835209e283bc1a5208141d614390738b2e17da838c4b70be541be2c58595159141b631b8742a0d73c5420346698cd204f2771c3a31dc541a62c58fca9cb7168c72d506789ca))) (q (q (ReplayFast.packedGroup 6 0x43ae87580baa577008c01383b4a53b116494e52b986f648b295bc7090e491ac635890d6a56b1b2438a52b381be4aa4958c69904d91ce62c78738a55f1024263826ca50b163c942508587464212956c2dd1fc94aae02680e8a553037c94747398b621ce2953c4eb092a14f2952c37b0a794a8e927928ea54310242618728a53f03c41da529d8b6e1ca2138c3a50a26065c277928f253215742b28270a5370f941d942718dc61ba43948f4f098a09c294cc31b2531421e2d8908686a30c8c1a852999d8a4a3a682cd0518f203dc6bc529781fa35e2147c19f042a0a3c13d5295874a4a4e18e84089e3f144478f5291892214fa582cb05091a2c3a6a1ccf71a8603c4637528f874a4a327dcc6ff0d5e3ee2946c31b08114a2e02780608e5b0c8c3965289899613641a552878b3213ac24a83a505ba0c6c2328701081111c60ad85a10946408c1808470a50b16c41f285d098eb33fc6a480f118e94a0e7628408a503122c58b46cd8d9a1c6a93fc491160549f61d28408a4f707048ff90b0a4f30e9439352778972102293ac42300d604c278bc5ad0b6a2aa2396c5331e2d0ab60d282ad04f9132618d84c90e263d3c372872c9ddf3b841d38eeea4e7169c7fc4609881a1822938c20524df13f42a751438ad6450a0b2c19d02c949b62d689b8a4d713c42c98466a0b70c6c82d8ed6a4d313f40cf81bca4cf12548a3872aa4cb16342c98ace9c8b143c275872b092a3912931ca1b01be2112930c5b90c31497e293819b040213f40f4824d037949760cd84fd09cd3fbe18d8feea4b7144c28e8acca497181c72384cb0ad61862749c51d032e0a7c38986950dca3a4c138515fa2be14fa2a9c5070aa540a6814860ea43f052415382ce9573125455c51f588b247d28f3c57321750d0606883408c9f033c327500d8b6e40327f9c5b11fe51ab618d86aca3bb16b490f51d7899a479a7f4c3a51fd1400e2cc90028e5f1334397485f80ea217a88dc0cb2235473e0c091dc869b032c1a64171830e05c280ec5bb2039423e145908ea36316fc92550f3830243ca7f2c4eb1fc9456e26691cea25703b48eb47258a2e1c9287ec4f722b51c5e04090fc8cfb031438b41fb80e607ec8d8867c806300a401845758b7e44aa239c5a908e5133e26785749d6f054475b52598a6601ac0f85239843248e292bc201216549567a7874f0bed12b625682e6a4a7037c20347038b821c0a928c2ab1f1d493e34c826ea49b39ec307524b885644aa924c0810c4918262828608a48f009c01780cb248647a4321865900ca001c88d44858b861212922c1770036030a921c02b01963e0a920c4fd0a9948fe26d84e506e948f61a1910ea477132c26d81bca473085c00f523782a205da91ac525064613ec273523389ea0c6c19852318b823e3a917c21704320ca2916c319066143fe76d85409cbf167c7e843c787ae16f41e383d483df43fc0458e5e83cf07bc26d81e6a4571164286870e94f310942158a78a45315cc30452278eba184a912c2150512396a911c74b0dfe11a2910c4ed227d487e2c59182a22f031488b521d9e6a1b741fa521b8c86311288cc65b017502860509118a433010c037805aa42f087c05b5215829a05ba909c33b00c147de219814490bf011c42f45db81da008403f80c723ed025e2eb85db012d1b660178f78868302ac36c83f2838b0d0403041bb8376134c0e25211817a1974179520f843e02b272fce5f0175483607b9113828e444c3324b4b969604fa240c48102d1482e1a38060a35f46bc09e4eaf81523abc09e520980f60cbc02d5207808a016a213c5c1084e47b2902c0c903261a3605d82570cb71a3432d5203895613dc2a552018132030a8ffc04b00c147f6297861ca3f7013474f51f9805e3e0a753cea7016108fe04b80b0846308fc1188586a2273dbc88951f7805619a28fac7270e0a11f28f9c0b31d4f3a9c04b5013805e0b5480951f1846205a2120c0b3046609042c3512f819a44ba027c04f00a2139a8ecc1d700c9217e1ab8066902f008c8ec47f1902e1fc4141885e86d30b5423b82f086bf0d7c1b484e6a3df0b5417782df0d3e1a928f6c52f0c3d3c862138f209f230a6c724467989ee3e42317c62f0d1a094a0b9c67902e5437e01280cb0056437a8f5c2ff003201b20b0c181029a05828f4c0271e69311602380648e331c6462280ef18953f36283856f1f99479e03091cea3cb05a40de51e380a63b928efcb8b08662e228e7c4df23bd45e61d2917897c310cc5f34baba39e2eac5f0822b16ad47860388b42a3bf467c0e14681875e1a028e4cb5101a22e8255cc49115713e4e062808501752ee68e48f931771477611590f2a3b703540668b5ea3b33cd432680aaa3af01dc8eac04500b1474e04080731685474604880b0a39f473c5ac822516a5473e11382291759473602591cb868601828e4c18d030e2ea25d7c027004a2eba7b1c14d1ec52e165c280f901de2d3a5c2cb5901d62e128e3c07700fe2cc2889c64b222547161a382e8a34f469c5544bdb81f22f6a8e1c1bd238308f48cf51bf983610cc61251bd809601b25edc0fb16412efe5df8bdb03062f425dfc191030e2efa611cc190866308a8ddcb5f08662d725a6cb5b077a2d328dcc0eb010e1aea8dbc7130d2a09ba8dacc391987116c22e8cc2957b2af42458ac2a34b02f436b83f09987) (ReplayFast.packedGroup 6 0x14c471f539f8a4649c29cec4131c554e6e2918e3ea733169c7e843458a0a0d12969ceed1cd13ffe017802b07851fa636386fd25a51bee7ff8ed6838b081414a847302ce1fa491d86fb034207149384fff891a3ffa743c06b1d0d0d1614b8344a72f13ac8aec49522d245749c953958dde10d29c9c51106fa14f29c8c2991dbd4e3e1bb8f7a89ff13fc85a4fff9ffe38da9c6c2ab23614b2627f85a507d2163c36386fd25914b7e16c84891fa91a6e2e082ab25bd194634d865101514b269648e36a207115c881916884d3065c1344f1f89de3c7a953c51106fa4a9a9c5c19d02ed4e261f38aaaa70f158c791538586fa15029c1ca5922962b2a9c0c50f0a794dfe03b8668a48349041bb8434a34b032c8d2438187020d629bec45709e64dda9bdc52124e14de610284fd1f314dde28e81970e2545ae214916aa6eb38ec78853738502353a8b4c58d22d13f3e2f58fce9fc73f8c30752f3a5e64d729b8c24d084e00129b7c31d24a54db627e936ca6c708149b1536d840a06ec88581bca6d701ac15381ff0a6642c29b4c3e7086908060cd8527040207a29abc39d26ad4d9e15381e8a6cb1244392536389f23e62946c0df25194b0e29292c2a6c313f47c5493f8a3624fa9afc4f91f154a8606f92a0a6bb146c30753538a3a4d4a9adcd0719d603bc07d8cdf221e31429acc28111094d5e27d8f24a6ab03d463353538a36230a9a6c4890aa14ca629f92490a79487e0ff921ea13b0e7c20f8e6787f2114a271c203243d106e20d909c83db138c0f6414382860a649944143a6522004733890f014e050c4eb87231306037c14093368287050c2d685c90546260a969c58f25a54ca60a182ab26513a5e37e858f08ae3a5a733c2970b4e42d47338e46a16f02941214e979d2e1ca27c7cecf1dad08b60538281045929e627e854a884f148485b414394f2050c4ea872313ae16b42c785c5074a4bb44e8850f2176081c97a41438286163c9a6890f1002029c83a87490d8e4a6c4df84270b8226847c789d109da3f029a8cf151f3d4a6e2c7929a9e9b14c47a6534f842a092c04988a0a4f33bb41d28409098649e29a6d04514f14bde975860c94f329e44c192f713ae3d4c4e785af100217244878297216a399c9254fcf8a663f3a9a5c5c125bd4bde4c192f713a2200406f90af261b3bec3ad9344a5ef171453c92ed89f242d414c820504ba0b2a918d2f726891a8e35182eea4570c6429e902d06b129e62c792ed13064ca44ea923113a213b42f987490e861bf478a8a79139e124491587391342109c4df52319e1e3d4c91889cf137e10b44d0831d26194ca64ea8143a072275a0a0c1410076050a961c3931e61411e8238734a16f13dc994509b8e921d0c3948f1521353a5e2c78495258529e61d285750a5216fc9878ead14f10a461488e9709a642da9a4c51b25ee183a9a3c49108f14d162d68f28a6873aec9a0ce7b1dc14cfe2878ee0a67b037c857533b840a3d0297ac60d0eae4bd43aa472b9ca21caa99cc45d096630e299bcd07015e353a969c3a325a54cd6104822e9e4b080c79253318b624cc2999c2090b5a443614f851d032e4432998c58f07460f9431b8f668443119c11085cea65f0ecc72c8402a65b125422b85ad0b1e1d643ab86ff0dfa4b0c394532b89f2181a994c4a10a954b1e18e92c69d17081416745c9874a029c2c7820901be0a042e48409098e130c745826ea64f01ac09953259ee202fa991c4db03814c8627b8e60a63f1d2498ec6c707654c6e2c783ed04a2174298cc51b0c194c5e27e81c088fb145423e5315853e4392989d30f0dc53d167a285f6a59b08249664715832e09ba2e4c2090b1e1b8c3748efb0d8e1a147a783b3045a09bc2e484c50e294c4614285f6a61f16c41f283a30da21bf41df902d0e7149561419254a61b0bb47f9530b841241b489f53099d7a42ba983c4eb0e254c167008e090b96378a981c4590a2e3c02980c64500c94bfe7758f1aa5fb128486152fb8422083c310866b02b94a7e16e929ea5f3345471583af1c3549ee0cd84fd040249ea97bce7b1f3d4bd63948eed2135153629283930a994bae28e92eaa5e739ec75650298a1e40a2978c133025e4bbe029806ca5db104c70952eb8a3622ea92ad2551c9d4ba62938f18a5cf38046fa83af1a0d4976293925ca5cb0c1c1eb52e38ae20f7a970cd8b1a2a03dc64652df8856186a7e0cfc11f3d102e06f840a86a313ec1c9835094f310b453c52dd87264b6e191834e945f3b5c51750eb810a031487552d9856647b621691ec98af03f462b52d785b211ca73ec37d1cfa3e7a7e9c52909053f3e2838fcd1fa51cee1f4858f255a12547e786ff0abe1cec2e64fcf8b1e0b747e792aca0070e94801529b87464a6a843c3a3210d4b5622c8517063a1c4a969c3e50e724b2696483b08b8f1b1c2ca845718b20b7439485c707614b46244854ca59f06bc121529f8e863c5494783a50e921b1c3a586af253e435a396c4230e594b362ca83a325394b2e2378a3ca45b0b7491652c989120b64730472d87221cb27fec4f50a3e3ff2963c51f0e2548ae78a84ed252a0c74132922aa58b037c94a52c38b9a0eb47f252af9d0a3c541d280df255d4b0607583b28cef13940df416f82de19dc32c52918a1a4a4295fc31b066928e6244846f14714af628684910b5e11ea280c5011cc1)) (q (ReplayFast.packedGroup 6 0x4924190808f0c4118ce28784eb092a1c3429e853f01021bfc7f2802714b21ee49e6863294e312749f482e094ab12742d682e1159642a452a8ed31dee416c308860d14e2036414e927521e942a681c849c959712742d682e10b4e15c42b58acb14ce400c81092ff07c22ba428a851b083e42a41ea53ed8b4e266499d89aaa30314848c053eb8e923b5a44fc51b0a3a227a9bec31926f94fa67c79344a76f189c76b50f58a1e14744674afb8b5a4d1487a91689373125c7af449d95f60b8424e93b713723b5c3a18f1527cb037c77349b9a7ca4fa42d189b8a7d32bec1708ed70e863c542b982a327be036485753e58b46262a9dbc5a3101115d6278809c893b2bec2d193e515a20b84278809d0aea4f942d193e914d213ec568849d0862169c3a18f1527d60b647cf8a9d07260c8c9db50ed87c643b29f5c5a327ca16245688afb0e961bfc17084f108ca12243a18f150aea4fa453492c31f3e2a729f4c5a327ca2b4482b8afa893b168c4e982950aea0524118c5710ade15b42b5820505a608c41cf849c8477052411d4f498c2618442608f48a7cf065c96353e58ea215d29eecfdf1f3d4b7618092dca7b30e9416e83b4893b13f491d854e866f0c6c1d284f305ba115c9e98f1b20061b9437186ff0d5e1c4c3638c59066e0cc428a83b5031a01ec068849c8d630b7435890aca56f122c884511f852a447a936c3e315d9410e14f88de8aeb168c4f58afb05c215d476b90430e9515d62ba85a315f60b8476b87431c7649b4794504395f60b8427885891f821c349ec92b706ee2bec2ba85a305c23b5c3a18f151c7a0c5c81885b327ae27944e3842920854f662ba85a315f6143c81885b305c213c42c48fc127ae14f424492b7138e430c4f253d78b6a40c295bc5a31351410677a89a89e9b3b147cf4b1981b20a3a57dc5a30b4e27c2564c50f0c252ae61be809d0e8a398a559cc591f0217d254ac4f122f515d617084570b46169c2b58575163a2b3c58c82ab23da451c2758a9b15f614441be831d1f3e1b9435c871306b6065403190411486065c7a689008aeb0b842d485a30b1215ac27893d7055647b48a38575159229cc5598ed722f61d2c1d3870d15524e4c9c68ab88aeb168c170856b055647b49ec84f10b120e942ba917b15292a2695b86e48aeb0e942b59147055647b417084f10b46087c2c48ed70e961d243a1874d0dfe1c343638f150c524f745448575085642bc54083e31ff6398c1d992c100fe3abe043861f819a3aba2bac2e10b46169c2c4856b0c3e15d426584d90a162a44245846527c314f416c8377276d4f7617083a509e216248bd53d98ad6451c2d3840f0ad60aac8f691470742168c2c493d91592295c539837b1c463f0c2158aa8a7b30b842d1901b1e363e7c52653d78b4627ca77fc2fb232908ee153823b1dfd451e155914685c3168c2d489dd05c216a44d947518ad64942170c2e10b5a4f72170d3e10ea20b8481e50098b1215ac804930f09721d242f942e185c2050c2128750a2d713b404e4651a1860c4c8b542e1874a0fa49eb821f0b123d1c32887490e861b1c78a83b305c203ac85746518b524f5c1f48f47074a162485c8f570dc61b1c1d980f910050b861d28f57215e3c6c2018749063e1b1c1d883b3010e033432882e0a08f4a3c75e90148ea316a44f046a38a3a065c14f82850ea24c4223ec02f005a11f20b6c5190b5e11641d284ed09224f649ed85f32212411c016816d07da1d2c3a481c90e121c3496387130d8e11e418f92bb0d464ca21dbc023004e0eda984d30901394f869f093d70b524f9481c8b02a7cb16bc81889e0a7c34f840a18e3f27ca4f842128142a7cb16a42d185230966276c4ec84911c694f8e21b843501a601fc31753e1a7c216a42b5925113b54f861f493d70b5216249ed89d8a7bf0a2413b505f854a0a2482f4fa98a62186211dc23b04063ea29eed03127ad4f6e2d784ed092245d29ecc4ed257a45c42f95313a6263e7a9ebc5a90b4e277a9eac2a3208949369268ebaa28f109430d4abd8b5a451c9a248c58a22144c4624abb95762b242468ac095732ae455e46eb8922122c584449d8dd6127273fd345070639fa9e9cf1b0e0242b29e8c205262d4f3e76990c50c223bec2af8f2289ef13dc23653cd86363bba9e5c50f1ddd4f262978e3e8e8310b43a04e6b8b3a39aa9e3ce3b0c1a12fc73453c586fa13b421a87450be54f0e1558fa2a7830aac84b53bf863a146c77753bd8b5a18328cecf9f014e0e948ce53bb8532180a9dcc59f1ff14ede209834a86db0c14187836ca76b16b497f53b392fa430c4c050478b1e13b482387389ec706047b151298cae19d489453b1808601929d7cdd519f60ebc6e753ad8c9a02b239ec3e50e6a1cf477686c50c5242bc94d80eb086d3cf61f38f3ca0a7069482953aba4d63e0476b472989f61ca29d4c31b0e254ce622d9338a5d317bc97453118b2a4c4294bc0f7252d4e9e2da935ca15b1664856447d8b6611f296ec4fb25b931662cc8c58a4cb166493245538526154a8f8c4f9216905560aa91f0a1170a2c845504b8b22412a241c489091a120c58853a5891a2c1a30ec425055618729d1c0c3002a026403681309dff0a9c77f461d8c3618742b584cb1c993f4e2df8fd2a24f0e741a49127061a4602394c39d0a9d131637186e90e523d3c262826ea743) (ReplayFast.packedGroup 6 0xb8427880110ad63b5c3a5870d01fe4b64537408f8df2127420d82e109e2023c22b85a70b1205b418b8a1714de23240cb85130716294476b831b1e010e2e1918513092a13c476b874b0dfe1c3428493e11fc90c5e2c482e1093a023c37c841b02da12542788011062e28148bb8f2114290c5e2c482e1093a023c37c841b02da125427880110ae20c5c76b874b0e921bfc384870d0dfa3f941d883ed0a7a0e0c457838b14a647bc1c943178b12169c170849d011e1be420d816d092a13c422b85710a12104c76b874b0e921bfc38686fd1fca0ec416c83ed0a7a0ddc1a5831706461c4c0cb88b687db143428988cd116e1944463416d892a13c40b683ed272505b62788457142e23240b6883e883700442b59146811f417c008c08f002226f21f6d3b70e390ec62d8875281ff144407f43938b5e099e28c8478847713f492b42318b5e1bea109c4131c6105fe2788fc0829f0eb40a184f1013a1d2c3a486ff0d8e1bf49358e370ba6056c2af824f216e0eca047c2e1072611f4278849d011e02743a586ff24d6056c2c483ad0e921bf42e9824f0d8e17342af83b3014a3e52047c0110b4e27d4047814f0c660b84278801108ae162411d93d5131e226c4d6880d02db0c7428f8ebe82bb1d2480a414f85c213c41c980110b12053c13f8ab31335053e0a48231011f00444f7847d05c21e9c170847d27d60b8423e8ed70b120b841c9847d09e21a84233849d1fca009c1d8848302fe00443a587431e2a182c74b85cf029e057424183b105c2127423e817f09e20e4c0088457043e16243c6899b011e26b420d872d13d205b444d408f8b9a0fb43868511063a4a549948713011e099c109460b8e863c542af85af13d2266c20d89ad063a102406c828f101a171e06f898e89070ec4170847d09e20e4c008849d0b1215c40a183ad013a1d2c9ed870d272627a432889ac87630ec400889ca88fb00442d389f4876300442d389f505c212741c987a70e710e4e008858905c212743058393076211f482d858905c21274008860b07260ec423e905701b20a3c51080df10950ec624b848d043e29943e887cf158e0b741d284f1202a411c3a58749253e1bfc35786c70b8e48cc86b93d90762023c03d80d11f6d0e4e170860b09e2127424684950912004422b856b0d160e4c4f18acd15f215d43a587490e861b4478a8f9f0d3e2a6424190c305d64414575439385c21274246801113d21224170860b09e200444de809d0e863c547cf839313591a2e244868b230212741708495002227ba34fc52b0a5a2a6447f929527ce03641478a408d17182c170849d091a0044563901b0d163e7c549468b85c212742468011092a4cec58846218b6240421c9c4fb07264562305c49d0022169c569860b075a050c17084951636123458b85210912188454f8f9f20063c5423e86ed09f64e3c2a44621a1864b0c578902114d5182e2d3849d05c212540088b1b091a2c5c9bd80110b4e12741708495073e2c6a23ec01113360e2e17085890ad61884278838b055646c48f68a4f1cee29221c5c62105c213c4294849d0b1240f4215842d1f82402452542df89120bac7e942db84fe09da0bfd2ad1f02405207fc4952549004616d80110f72127423e85ad05c2162476b8e430e8638ec9a2860d0a36147407f90f520ee498c77340ffa6764d5c45b4011893a11f42d682e10022146c3054011893a11f417093e908fa0b8476b849d0b5a11f43a18e3b0e9a18a43a486fd0e961bfc3dc82db065a0b8410f858901fe0ee40bf8011212503fe79f87b90ae21e744da8651135d00d609d80fe80230574008803500720fbc9f1415d892e062c935401189e2094c343868b0cda1a7c353838b24d6119416f801102b90e2e2e58435086e01fc1c547b9893a40e423e47a7a76e1cd223ec47d0df3169c4dd447d933216242d382e1093a0b6c19687b90fa610c41d285ad0b5215ac44686f90d861c6c39992bb0faa1ce42e683ed13724d14275850f0a7a14fc3ac84670312020438483890d7a3e0c23e87a70f9a106c3e049b98b4e27b23eac495160a2a5c295841b0e5a2ba447e930f0a3a1d5c77047d3874a16b40a183ad15f622343ea87d30d861bb439983b31ef610dc71b807f019a26e24ccc2db0f720cb49f6488d9e2a40ca3dcc51b093a16b47758f9e8c670e7427d856f0ada0c8c2118f99246a14941b581ab25b9168e7cf8e7b26310b6e319849d207218cc16d849d05c2169c810899885b70b6c2d181490b4e42744e4463385b6168c11d849d0b5a0b842d389bb111a1474305cf8f0c19168e17085a70ae218cc2d189bb1dae1d0c71d8f3f0f3a19444da45a38c660b6c3dc849d0b4e2ad455583e714b2168c20085ad0c1616242b5840f1c523cac18d842f0dc63bbc29286d10dfa145488285cd205a2b123dcc6330b1246144d7417f82fe2a823cec49d0b5a183428d899c8c6712742d69031093a0eb417090030c43169c4cc42db893a0b842d382db0c4218cc1d6879d2006299a3ced0a90c6726dc310c5a705b612741708589268a13ac24a8afb157a1d643aa80d70dfe189c233818b075a1c3424a8ed7270618ca1d6c3e902850b6e24e82e10b4e1624218814914aa4d14275850f092a2bec55e87590eaa035c37f870d1dda3f94233853d0a7e009c0c58a710c664cb462c82db075a053c3ce8403080a)))) (q (q (q (ReplayFast.packedGroup 6 0xc345cc85e506ae0cb45d280d70b962f1202acbed180a29c4185830906020154247830d1802343c5fc80f51671343e2bb856f15960b142f18c8597d627ac601cc39149e3072247cc0500c630bc1808055091e137418484d506de15dc642843f022a300a642cb6301e22cd2247c301061615dc2c083d5021e0f6a02acb2500de00846028309171200a403184d509ba0dbc5c38357091e15dc2c085830afa15bc02a810f1719123e5c3830917120c2c5c585770b02116c22e845f05d20c348e8832d171e0f6c5b480cb077a29ec2478a7c98031354266854894e330046028c2f087e0d1c5384c038c3210ba600cc0508b6117c8e28c2897db2fb461a409981321eb25f6c109174d2f1622d845d15222a34247c48b091e3d7a5d9c64100b129be1618a6e83f707440fd4afd8686106257dc0911dc92b1e12f87f694e33f3420a4a6582b62ea21f8c3f1075a0fd20f0c1e11e0929260c891f8891b3e2c1888f2483d312342bb856f03d229922a5cac70a95123622e89e908b627844f9848d2672292426a84cd14e22b1e188854e949307a455e820508ba27a422d89e1149227ca55ec5770ade299680085e094ab160c57d405388c2117c0298093003d2946331813c91f723ec1438281148d23ee438828310391a9e5b78b7d08ee2dca1ddc4d509be4d9a0f4c3bb187207a41dd84d509be133447d86a7040a27ba47dc45b08c2152c5d9825b23c91a9e528825b14aa118422d81690ade13340f48e4d14ca137c2c1845d158e0aec13a88fb05061a9c51e48fb97f207a61dd8c39234207a415a82c107762af447d8bd315fa300247dc45b08ba23ec47f848b11e507a626a84df05820ad40f44baf975e301a5d6cbad17392ece528845b08ba27ac9d28b10975f306c23b8bc8975b2e5423b8ba4962b2c5461c4ba989e2164c9118ed696a72ecc1d78b52962b2f4c23b8c1095f71c5c1564a6588b611745324acb847202da397cc39180a118c5dd471781ca039c77243bb9596096c8cf8bbb07761174230817b162a0ad456585dd06222bec161825b233e3254186872f016e3f342298baf08621714230845f1f560cb402f801f178a026408f8b7f0e2e2f245ea8d9117591c5e38b8bdd03122ea25e2cc27180a2e9c5e1cb6723722e425d6cc13173e301c6018b5d00fa03541d790129753309c5e98c01182230145a481cd248d2c561dd8acb161b096c585d19f158f137c26681bc87772b1c1868acb04b6467c5d7845d192a0c4457d85dd0b8a11840bd84df0b0613342b782bb058e0b0413a8e4d13de0eec5e18b0593ea2464141898e877715bc2668e4d0b06137c13a845b08ba00b44f089e913ea24644c784eb0b2608241418bad17da06041dd4afb93ae0c4457d4afd839a2f7257dcacb04b6467c2ee84df099a3dac16182c703792b2e22e845b09662b1e18884d524e12a4e54980f701da2d3a55ec4d5099a3d72559c4df099a08140de4aaba01e2d9a549cf9d16a129c626a84cd0a9529be2bb856f0bc5299e5d48463178929969408b0c94ab116c22e8a5494b308a43274a5592d2122c4b74a538a1a144454943bb97de2fcc2188b9b00fe03542fa921d0e920eec94e4a5188ba294424a848b1629294622d845d24fe2c2a527c53b17b929262469338937302648f1447b8b5e1634246900b08f526d61fd90ce933325e443880a715a523260088f7c883b107430d48af8b5a168a3eac4ed1de91f4e0a189d28fa3042471847cf880a3af485c47cd9b1638ac2198e248f8316b42c783ad111a461a3dcc3ad0ba11e9e27a858b092245bc7e5479d8b164f6a3a9ce271c420d5c666475186fa389a389c4a3130d1bee2d293ba8df332146ac80f11a1d1aae28d93bc8d4f122c4c346a1863a3bba34fc28707d91a5603084fd009d1a2e10a93de8c6b0364738441b8a3a106a319c2a30aa5182e06c93428ba70c7479b8fbd06b916a61438f2c8b4f1a542ad82688adb0e9c949449d814e4c721c5c5b707150dd61d2903686570cac03483748907037c82a447d88ae4c1a233ce9b04dd0ce62b185570aba15947474333867212e4199441b9a76106c2ad8f888837183c2aa8d3a87db13b42fa43b788ae13cc18c8634834f086c0d3827c87273c5471d8407080a12fc2af860e8717145c763422f8b3a029c11742e1854609d2118c5670abe0a7c7408746829f0eb457e83e315dd03fe09780530265023e1df8f3305e2197405d401180220aac2b59251093a023c8a3814301fe47b42d883e505c216a42d3821f0b12053c11887351dda0e2c275915d13550e2e7cf8a96846316c41f2873922d22c1454b85292625053e1d185b107ca15d43a4874d0d8e1b4437e8629076e3ffc39c9285092e4f8a07fc2e1093a023c20d838b01fe00442c4856b24a2050c118938d13c612540a7438b893a023c20d83ad028603fc00882e10b4e15ac1c989ab24a24e344f6838b272d0e4e07f8f2100210e2e2d789e681ff03fc4e2838b011e12741708589092a106c0a7c295029d0e2e2d389c8862f00b47b1416d8a463cc2047c0ff011e26da07fc7510021023e04780110ad64b6437c849d01fe0b8424a84f11dae1d2c38693930b1245dc008808f1f9229b207fc2e1093a125437c8ed70e961bfc935815b01fe106c008808f0a6216242b7856d0d5644945378511221207cc88f40ff8836294404786f9093a) (ReplayFast.packedGroup 6 0xfc0f08311035e00cc2c18053028e01b40e381dd05d20c0c0b78161177505be041800108ba2da45b68b6f16e61a9c0a682d502e2261c0b7867282c30ba4025803f15f604941b18b63009600042318ee5010607840b0822b03622fd21b1c1b11709058601d80a90c9a19bc0b08bce85d30c4461c414780a6012c7728083007e0c440d7835506ce0d8c0a3416f8002009c0a680e10c45051e2c1803f03c200cc000802709be116c22e8bcf176e2e345bd8c0d1866053416a846308ee0da435281230c4609f40708a3680a700fc0258ee5035e020c8e5805280b70b541774053807e078401d803d176a2f340a6805300da071c02ac16f0175014e1b38c28807f01f45ee4001980a0c2c602830d000200fc612818723422f2a01fc001028e00fa022cbbf035e2ee201fc001008a061c02d8c05061201548d08bc9086600fc01e91a116aa2cac5dc919f043e4832022c05b000200fc01e8053180a0c2402a91bf16ca01148cf821f046e2fdc07c82e922262cda174c001028f01140d791a1177d016e0008053238201168d08bb880033014617830900aa116c22f8001182601148e28b3322222e2c2ed91d116ed01160008b451812011402a8c05185e0c24609807f08b6117c8ed8b5f004647e433382e9068e016c5994045980a0c2402a81371ed500066028c2f0612015424d8055000230145a286d901aa116c22f8147004618b47b782e9180a30bc18480550866308c06a832d068e2cc407b80452432047c5a1414780aa00042198053180a30bc1848b450db20354127845b08be4714174882d0dd62cc4196862d1ede1c2a000cc0508b6117c2478c05185e0c2402a849b185e30140298b4500021b6402a80d5049e051c39b86eb167218b47b7870b0eca2d6c8888b868ecb0c243b2911117211d965ae8b4f06ae2cec08f8b628e6f29c46024147985e30145a286d900aa035422d845f00463e0c333805b238a2ce202dc05501ee051a000c6d900aa03541278c050612116c22f82e9068e471c375862d00823dbc3608389180e2cc4385882d171203dc02d921900022d0c1de89b916e91c2e07692068dd7008c012802116522c8236cd1a1178d18e607586d889372e8c8e3804b2415014e6028c2f08b6117c31c80530936471459b46d9810e205a24dcc05185e18e402985770ade179402a8bed0612116c22f82e906020cb41a38b2f16662cc4596802f0b9610cc03f89d3081a1b648e88b2100461d945ed849a8db32cbc0178b330aee16041ed8b23077a1eec90e463988ba118431c8193030e05ec5e0463988ba11845f4818502f62f42029c63900aa2fb402986eb00aa01dc0108c0506021b6460746eb80aa03dc0768b6522222e3a029c05500a61bac07b80ed16ae44445c146eb980a014c31c805500ee00845f683010db22f8a029c63900aa01dc01085770ade17945f68c05185e116c22f87370dd62d7c1748301065a302488891f9171618ec07680528dd7015403b8021180a172c3b280ed01f60c044e9830908b6117c174832d081a20b424d802f235247445ad449b88b611740208f610d821c2c1c683890a721bac24d8b1324ca3f02375c6eb0b2a4f72416cb5d22222e223b2c5cb0eca015239bc63900aa01dc01085770ade17945f68c0501ee0c0439b85cb0ecb1d947bc47378e6e302231cc05517da301418491bf0c7246ec4168be70e6e0c0460447378326015407b8077180a00bc22d845f05d20cb439b482d80aa301418491bf0c7246ec07b8c2300ee00842bb856f0bca2fb42c0845d08662f942e58193008a2d14603802f23f218b431d864b17c20f8c4168b43137246841ed8baf15c12f8688b811b16e92d161808c04808b015407b8c05061201dc8ef80450602301a022c0450042116c22f91f90c76123c02d463980aa01dc0108bed180a0c2422d845f05d20c04196911123be0114076805b0c7618e48fc8c090866301a31ccd0f03262f8202ec63900b9014e02d9219008a2d140298b8a96532ca48e08b2c9a1f064c0c68be523822ec2600c0d5018e2dda5e3c02f005a2f1a5f6c0d501a62f9a5e2cf0517712e8e03f91e096f3050c4a4436b89aa13748de812906d52c9e04591a4891f0cb4174405580aa2e9c2478b48952710fc61a4a4f949e30e2532c46108be012c00f85810b06042c08280a2891f044c61a44658a9246d202ac05508ca30141848301061a123c18585770ade30042ef8cc2891f306c1ab8c0e88cb01542328c0506123014186806309aa1374180836f181e135422d84cd08ba20cc247883088cb30142328309183920b622d845f05d2305c196834724322cc2232c2eb00aa018c26a84dd06ee0dbc2328c0505d60c3422e883323422eb2232c4dd05d61354031837706de01546028465185e15dc26a858106160d1c186881f1f9a20e4532843f07aa185c7da882d03d240ec41b4a6586ee20bc60083831069119602a82eb00c60ddc2324469983e0ef45bc446589ba13541b78464876b0e8c1da446588b620c47e688390b2613c422e883309be1334532827f0bea1d2c37f846508d2122c0ad8f8d106929967e6883908b620c426f84cd14ca070a247c48b0a9220d202acc0517da01542478ba314e3116c22f91c4891f2e0401480630aee135426e845b08be15bc5938021152601bc07a830b17362e84184830115962e7c1b78b9d05d2)) (q (ReplayFast.packedGroup 6 0x94011828326691ac69dc86b127221e6a358d3b91d921f2c01080250d621ed25bec56704dd2dee1d292ba96ef0814255839f0aa12dd60648b690cb63a82071c08b01c51ade2db82ed0a2e0c741d386b706b1034606580d119a92dce28e8b5e96e3225c14f898a96db3f1c2024b69819202ea3e0c4310f812d2e0128b4a829b022c0a64317804a0c5a2ccc4f3245905fe2cc817e96c7050c4d84b5f8b6a49325aec5951f811a06340800085fb10a417e4b2986f62ca25adc5ef20a505be014816e8d3f165c34f42318a3a08c25abc58f21092d562cc93d88d6313cc3584b43a7724bb2116c59d045917062c68b428303060490a441d8b821072462c50f11892d4e03793b0848b0044122424b8022092a123c011048d2d3e0158d38969b081414592689697082497d43818a220e025a4c011269d08b6104822c968f16748714b458b2e49525a1c5ad24cd228600888a0968313bc95c4b3f865e1c2a59ec2851e892cee2ce90ee966f132c268836e966b15ac2b883da9667035406985d08e033c6c3808c588af33cac7de8578966345ac767933e8493004412443f19ee60fc2338c01101690bbe0c1802b019619c47f5400b8c8a1a74033800b05dd1c1e27584ed13bd0b8e16a82e2890f08f48c6912c87bf01840da804e87530bb4882432b88f21c1c1ac42fd8a66170c17e84871d0e0cac0ba8329075203041ef470b80ee1c2a597c0230042311a596c5b107ce45a2595c5110e1a1ae41bd922a96530c64288835884af095c592c65b017d2c8e0e881cf1b652c866588cab039a32fa58fc3831e563c54376936895f707fc85881e71d6e48ea570c57f1eaa3c6256ecd0701ee31ea563c0d100fe10cc07c8b4a9573004410c824a817b032c05e4a0987060dec5044a958d2e3d3c77d874f1e3a10220a9c507037607040a9816894e316547ef927c894f13ec290839b094e15220e1c4cb09b6070a532c58b2211293e6678e1703ae3702347c68f227d28de2dc91468c3b0a6430e49b9863a3d32205c29f032e102a416c20922191ede141841a8ecb1224884441b853e106a39bc3831c49106e0cb841a8e530a7c85f46eb9e521b6676791408d53004481a46a78a1e14fa339c599066d19be07680eb18a114162828f428cd7143c2f2c4ed2305176e71d86aa8b37146c97f449b80563f62247ce4b1cae1aaa234c55f1e51117e22b859a87770e9c54a438f874e454a1b5c3a709da454a1b4c4f51fdd0d9e6b1822b1ae50d8e2768ab885d3312c67280ed19b50ab6035923f24b108fe2d784911c6d07962c5917683c3010c0378bb3276107761d693da837b039410e82ac82e73ae4858817682df01d48f44161816e004411f414d818e46ba054cf710279014e3e9883e807f16cc818403b872e49c2006c0a9007600fc006830f007500360b9816f007600342bb85830ade058418181bd183e302c2348053035e0c4412285e5185602dc0a691a680a705cc01d800d00a647fc8d083bb071e46f20dec173015200340d88bd700e62d1c0898c2882e73f3401d8afd001905c614a80b282df00ec054800d1f9a05bc2248afc82df02a400684df099a0b0c16381bd23822994029cbd700e62d1a01dc0a9001a00ec0b8805314ca05ba0b8c00105b21374266834b23fe305c03a8b4680a7014c7e6841680a700ec054800d00020b642bb84d50b02160c2b78053035e09240b8840d088e10fc2f183d90c2e07a41628bab1556251c4a7903b12a105c602980a90826051e266856f058a3932029c03b0152003453281468077160c2b78053016e458c00680a900a600ec00a8fcd099a137400082d900c20d2c2bb84d508b611742b781af0826111c21f87290bc612cc5f589eb149e306201dc5830ade00ec0598147035e0b14122405381520034029803b02df0b1c0a3d1d3167e01d45ea4053a38202a400684df002a0b0c1638e9e8077118422f9094801b2ce4006807900de2cfc0198b9702262f62006c16f167201bc019800d03c20b1c59e400d82de014c1888147060600cc01d803d000205c41638ba1172a2eb45ce82d5077a0bcc90886a9001a05ca0b8c16f00660b1c5b5416f80a60c440a38303167201bc019857708ba15bc2f291a103ba05bc5bb8b7d16e21a9c0b841dd8aee15bc2f28b9908ba2e845d28bad02e3172c4f2416fa34215dc188856f0bca0584181845d17d627944e390fb077a1edc0898b4082c315dc2c0815f86060f6a0a6c00108b62d4c1d783ad16ca2d342318adc80a7014c59c4147967201ec1878c1c815300cc5d3405380f6307201fc449185d00ce000807700e200fc01991c7163e0c440f08b3716560c0c59782d508ee014c59180a9164a022c0a382f30cba46aa0a3c303165e0ef41878b328153047c59a4053806601dc0388b1f024a2cd2019c03f00fe00cc5d181b103c22fbc5e480a900a606bc5d887b1239e2d72029c07f006600fc00081af1762014c2318c1b174606c45f784df0b062e2413d80ef028e2b1c5fe414783ca0c1c1b540a980fe00cc01f81af17622e8c0258ee5010606c401d866b0cde1934054913516e902a60548bee80a701fc01f81af00662ec45d181e11792012c772808303622fbc01d80530cd619bc326814716ea02a604c8afb170a2d7411580a8828f00ec89a4053829a00f40af403380e22d24019923d023e30a2019c04b1dca) (ReplayFast.packedGroup 6 0x487a174c0f301ea311a0e7cc6105d100260e78008801f1aec1d78007001e18425f4ce25191a0cbc70d46178c2e045430c4be7996a0d5c6e846df87ce1b7c79b433385b20cca5f2c4bd25e91ace1be8511063a0d6435991408e3f1c7c9c9442b8856425a5f1c7fb1002201c3ff880506fa1ada5f0c25b05992f762da87fe846708cc0574bdb874e3fc479b4421884247f23efc7df0d552d6e7eb80ba94ab29545ad433189de1c34357833125be14f25ecc59d21a92f5e1928ea495c3160c5704bd587060c6c2a0871d1dda4e1c3884b2781162c9c1d6869689c3135c270836e979f137426a836e979b0d5c42f864705e12f2e1a3910e97930ef40428340978f2cec8129074842f48dc10b4bc1a67e42848764bad83e60b42299c53317591a6606f826f0d323aea5dfc0eb1a2d2ee6104891888d7065c2354bb78b6616d44e14bb5886635625d9c209130524fe287893e9763322c6ae80f11a252ebe68b80eb1b192eb60358ff6975337d41848dfa97471abc77686290c792e762878b998b6a3f8a5c7d0e71c8d2e3628985110a1a22f25c5c0fd01f633a25c4cf651c4d2e1e474837b117520be1c1837910692086429882106f620ba5c1c25b228605841214b7d85ba1b9437186af0d8e435c07e8b5496f710fc7034b6d810a4812504ca0913f60df44fb4b3d8b7a4b942ef489193ae260c14f88909667037c9a14a5981be15524f2d3a71e12270a4cbc4b9080d23262de8980912f1a4477680df24a610142638b7c8fbf1d6c3148e748f970a0441647b98b3a467231ec31b09de0e0c31e84068f6b05243d9c41f089d0dd61ba86e28f5f0aac7a947a1832e0a7c136474588721d142fc479ba2aa1b923ccc0f918cd1e5610e80e504ed1e4e2c787b88f0b13242b292a28efb280c51e85931f851de627a91511e551dbe36c933e8ec7082422f44a189424c82309c3e70762124430947218a2a143c84846d783364e2a35ec07701da0532358c08714b1085e122821702ed06b60d6804f24251a5e06583f50dae02f231ec43901da4afa309c07f0ba217345999048897b12fc25e901e8c234824197863c8aab40ac146454b8aaa157c5b644a3851223221c9c28d0c22184c77d90c680ab1c0481790028013060c894864300ca001c0048054851b1d6c308875b051a184a19bc5bb094616842f0428d8a361d6c56490c5051a269c19b875b1e122b24862828d13c616d43b743378eb62b24862828d0a3a2252146c75b0c260e4c2a5828d0eb6146c30885b5066d0e4e14683928a970a343ad90d10d610a368b0828d27721a5a146c75b21a22b244f58697051a3c242a58ac28d2f1d6c86886970d631d3430886130aaa12d42f989f08d2f1d6c564874d0d2e1ac478886110c26155425a85f3066e27b2358c75b21991a5e3ad86130eb61d3425a83931dd218421c9c75b1e12279a146c431051a104a19bc9c91e9626aa146c3a50eb618442aa8613097e100c37186c7257616d4788869707260a3456490d122fa0cdc86886bc866f0cdc3b180df10111a5e3ad8ac91e12278c78886110c2616d428e877911290e4e1c9835504fe1d6c8688f090d2e3d2430885b50d621e4c3be89868d632b243c98988872709fc3ad8ac90d2e0e4c3c98f4921790e4e13f875b21a23c2434b8f491e2218442da8793130e1c84507428d8862104c1c986b1051a1e123c9c4310526104a3c2c75b21a23c244c38ac91e2218442da89890efb262c390c4a527650e4e358875b21a21c841c986c3074a43445648f110c22184c2aa85b5096a4aec9848337131a1d8e4c4917d13150cde28e84c1086217bc2098763034a0cdc3bcc9a70edf0bf44e24337a2fa13e44d489c70f0a3a8c97e8997066e27723b1c89522fa225a390c75b1e1210c439086130a1e278c8be84128e431d6c35ecf0913c91ac63ad869721821d6c309454b89f21484102854a8cf34ac494a40d781ae18ba307c0df167912b6052824f048d12ae27c854e88d73cac06f924e87ff00840128027004633c4624834719d90fde1528fa2876b0a94840916485b72cec2ce82da871313b4878933e864f165c3e542db87464ad2131c5b90bc505762ca8b7b204a450201fcc5519120ef464040398d621e1c0ae8039146e1e2a01cc77f0f26057401f877d007216cc131879905b61e8479487550c4e45ac3cf42db8b4212b2131c32716ee1e8201cc15d0f261df401c8595076a1dfc28a85b308b20e241d28b7b0d861b1c78a8e3b0c6e1d2471e90af0c1e081c25c80d904c60a742fa82db0f290e263bf85b31e521d5c363859516f500e60ae877f0f2600fc3be83ff076a16cc3d98f290eb21d543868eed0c4e1c842768431006e00e40128027095612249c083890d7a1b6c1fb8e1908d6368a255c5e704b61dbc2cb8762876b12ac33c403f8f2600fc3cd87ae807f1dfc0ae803f1d521de43ab86c7076900fe3da803f0f511ed61fd85bd213e3ecc3c08f3f0db216542cb876e82bb1dfc0ae87bb0d361ed43ef479b8b2a1e6c5bd47b58f6a16cc35890310fb5057635887db0f6a05743d183b50f374d4436143b58b2a0ed20aec7b50d621f6c0ae879b072216545bd86c70e924f5c8a087df273e27aa0aec7b50b2a0ed4363815c876b009c01183b48f271ac45c187868ec717d43b18285202e1e4c3b7828f213e036475d87a8970700940138ba88f97))) (q (q (ReplayFast.packedGroup 6 0x33d407b8d6a835334246a880f118f9069e41788228147028c0d381a904f92f961d28be49b670c4c18785509b5f28fc4b8882d11f936a67a792269b470e949974d9f9c3e44dc6de47cf874a1f3a2a6c4fb0a9936667d284f127ce1d2a6cbcef11de617da6c8ce3b1cb935e625d90169aeb28fc14f88fc9adb065c2644c7798ee34025a9cd6d1b19190690c864116a535ce276841a9adf01c40a64bbf977e3e6a6b6cd1701ee323a685c4ed1dba3992672c4ed1e5d330627690ff1cc932be66081cd03a232ba63fcd0b18fe03c46a94bbf977e3582179c2d505e531de07b8c768cfb339467d400b8cfa002c32c4d69818e04f26b2d3b90825358e04591aa8e33039438c4bb99772263a04ac095203135762769392936b16f44da408f8ace023a6acc5bb21150bbe01282ee9aaf1634881432b8a2e0caa0eec58f03b91e9e28687a69a7b06dc5b64d3b8bf2165498f4d1d822638c2687c08b240934362b592e296e3345c5b88dec993710a47184b6396c6274a23fc47f02f92dd633e86530cc629425b8c2291b4d2db668a8deb1bb234dc6af8da5010e08a45ba4b379c4e44846ed48139a72345c6668ddb1b7e031440948159a72345c6f68b6d1c691fbe5b889f28d4f3b4476c86a68fcf215427687e686970c8c59b834a8fcf215c3f38855102a1edc3f74c918f2a1a2c0594c3f992230fc0788c9a82af005c0ab8e9e9a0b362c64680ed1abd340e8d680b08127013404980e899b7096c169461794660a044b2440f80ea020465a42a98c2e103c1548401055610840a493a325e12b7656e8d7a99af0aac8fe466f9f3619bc66d8cde8a87315407b8cd680f301e42a14cfd863629c2628c0fb01f23142678c445074133be6af8d1501e2323230bd3c1081f103c888861690ff0484167440f90fe1094187840e988701c403b8c42997f32fc1664ce581ee31ca38cc0e70436007a207c617024216e430c840f27723392207c617221e10b467793b9081e362c6468e250e323452677c1090c2d30ce7a98c328c2f109430b4ced9f3e0e9474a4617861e185a674c0eb01f2353a30bc4010b72185c9dc82ab0c3233961858ce4941328246ee4ce7882622ca672c413251101e603e807899c703c40798c7a99c314240e04cdb81ee317265fc1b105a1311e06380d31a5128266d684771ba11b5e36b9237037d204e03980088e8301cc65f4617884a0c3c2008a090c2e0f843a084111caa336c1558821059a3d4c86d8d571bf2383412d825f1962311c408880f06c6204a66dc4111412185c63191ff00c2005415580c30255282630b844108024ee418787410556103c86d8e131c0a357c712825f141133667028d5f01ea3232669cd8b18bf38140778d5e964700540ff806c8c2f185c43fc4250801185e30b85b910fe10ec5658eb1083121fe30b85b90bda21fa459ce251bb214ec719487f985e058230bc617084a1d04208853707422f8c4108e248c2f0b1421293b9081e0c4c2dc86170a52045408985370e820e8433f83e105861784008817d16462c840db88b310fe367c62f8d0c990733646b842e985d2362a5f1cd151b1603ac6af4b238a6e0e841628be3190622cc590cb231642334c6e54cd999f603ac6a34c839a1a320c0788d56997f03240044c798a1a14444194c6398c632fc63c80ed1a9932fe0778cbe98df31bc6b74c6198c23242637cc6f01ee33da5f7d1970f2a2fba0d4c1a9003d334e0eb8da899a3162c73b4c398b06160461c4c57a472091a626c91b0706248a38cc0f710410ba67d68cdd01da31320e7c719039e0ba462b8cd8999f0a04143898c997f03ec62d4c639af2318c07a8d3c98a7314c07b8cd480bb01747554cb18fde2154141881496472c8c5904bcf860a2f3a655c19301a63aca5f1c53717c53286155812e992f44e403044d189a2419a644c4cb264521a6644886919cd322668280fb01f23132434d29718c5151629b8868819f151406748218a6e2084417837d103d21a68d9886898c303dc61f4c59a40204ca581c45708b22c0a37bc4eb0b1a1bdc8b44a538a1e294a43fc87f10ee1adc43d467793aa0df44d541e189a219da0e5c1cb03c10d9e1b38ce119c608946724c0d98b2303468182291b31317e1148de698b33034113822519dd312e276916f189118e606686389893165c1f64c47930e28ac35b8a10981b365c67e822b1bbd120624091151819033e0678cd10192338a61ec42d237930ee02380669873028c7724c338a623fda2a2c0cd0a8930ae063932502793036230858697fb00ac606436786ce089c1148d6487b72ff41ed4c0d8052325a605d22f1f5d01ee03d807f18cd033e06780cd018a34725c3cc0d18152cfe6a38c73167e373a2a1c543194201bc62f454581a6031c669454380ee01c461e44b58a8a12d42a148b38a6e464c5c388b2985300540614a51819a04f203cc07300f230ea31fc1f50cd1019e033863f14a1308e0178f34983f022c5ba4c198a06305e2d08e60982719f487491168c8f133426e834e80b70d5c42f864700b508d600882350b0d303e6d781831b8930360c381931ad1302e6b681851ae930260a881de980f04f47ba806485c7448c1714c0583263e0a5fec11b07a92fd64908961053e21ea32dc0c51f26196c1294befa0f2007a3e0c3a50f811c660e780fb0e312fb685393bc8d770a8c8cb46118532) (ReplayFast.packedGroup 6 0x18aa4b3c597261525962ca83a320da4c42475c9bf121e273c96689b091d3379c8c148538b2e243a40ac7431cc917962878de70bc91f9e19c8ffc8f3345cc86e47178e2e27521a4c34915b62bfc86e83a7229d1c5e81d89be809f013c20044d981fa1e62027c04f05561362027d3b9107e013c4eb40699df61d347d2404f80d2013c217839589fa0e522d9cb8517350ca66838d7b01d6353a072c5b50b662b52027c32901ca013c9dc841305461a2c270c0b717c50ca69dc8069085e0394194434b88262f8a194c413009e0f849b58cd304fe0a54270834b0c2e1c5c194860d0b6a288a38bc7550c4e1d5c3638e6515b22ad44b283a31cd51a261d180a71a7519f67d88d708bfb15ec04d434b8a1e434a194c0df0695039640080690242013c21780e50a4a1a22072c06901b2039457c8ab7215e3bec3a685fd146a0ca4276867c8bfb0b24194d3b915fd0b2614284ed0bf903969dc82c900d21c5c07285ef1aca10bc888812101b2013c0cf828b232e21a4194910f1d4a1424751850b13aa1bd471442c99aca01a421791110242013c06c93b926d60d2c13f861710d2096c164434b89c2372c1a542c984fe185c96782c88d1308145798a788cfb405c68f89668baf03646e5434b8a1e0d2a164c27f0c2e096c164434b95b213b477c426b8bae0b42034d3c100d109665d78d608367439472887a081ff19f46b8406b9c7a3812034c069040a36cc034c06905460a9c14e93b9009e01ac15d82b7036603fc41f826b016208642098245035e318a07fc61701fd06ce15b82bb053a4ee42e280d9023a046440081b32222090c0d782591716319407c8c4e84b3087c12c41b38c2e06ca135d2cf039d09666bd8de3197a311c03881450cce1a2412c8185031636c491b8d9a80d7013c03585dd05a601a415182a7053a09fc9dc829501ff13843f389d509da03fc2fc83490e8638ec6f38ed081ff13b407f85f90ab615843a18e3b1da223ac7df8a34836727444ea81b309da156c2b09029177106ce4ea89d109da03fe2fc87431d0a09ac4c1406b861e214a034c31311d208141878b2311d2013c9dc80ff04b6298c160806b00d206cc174c795232e42ec194834b003d06ce4488a8681ff03fc739804f01fe0b3490085c50512205207fcb2311d2013c07f812f0262466c03582e9059903fe59188e9009e4ee490080ff02664c9c4489111061606cc5438e5718ae16146054a878c2e37c20d9c1b1052a06cc3f392db150d0ba69dc81b1052a0ba43f34b2391d2013c59b812f02622c8c06142e988260ba259bc8e9009e48040ff92f0902b02bc40a48e9809e23a4579c5dd05a123a618788e8950f47fc20c8d7c94c7316409848e98aa2214e59b89d0809f100402782c71b66214a26cc4d9212d214e02782c7277217741878852809f013c15f84011b660c3c9dc831310a7339c4e844e583a2075c6d540f19a8a31c40788cf889c32be44298ad7146223a41b7c5b51cd9091e00882470af617821a5c5851f5d013e200804f2772084a051c2050595013e187840114c610b402781090226043c1a5827904ee324426d84e50af61614051830706dd0d2e18984e127720c2c20983050695138616581ff277217145e78415060a138454386171706224440081af18fa03d46a84a879c0635346f08d0f1a55298e02782cb07c210bc1548f53040a2a1a32dce091a0e378c6968fa10326196a027c30f009d13661f082a9085a4f0c7a98a868693037c51a40a38bc215cc7d780a2809f013c0dccd650801013e027830b06920b141898db311662fa453141719a6e37ac6ec8c1f1abd013e5798113085e3ac4185804f09b2325c00a8170809f2f3c7598061037230c40274eb386460c141b74eb182120b140878d3c95e710b415482c507c23d4c6d98a8795ae2a1c5798eaf8b6e3aae1768bda9d3729b41f48a8083df01bc0f74e97830a063c6d64e95988601bc6524a79840a29e2323c00105b2191a747ce8f07d249b2747d389159d3a1e53983e714d93a0650e83e71429253e4a783e907c625724a7c94707ce253a5dacbb51a7d2e265c48d8c884f011c0fd423b837608ec1268151084e05e22eac5d90baa161a42bc95107c6257a426c19f27a120fe42a8857109a4f5c41f4e7ba7722d8a730c9d5050a260a658c207048d185e658861719620a1414389229ae70a146b94d3381aa34ca72ec2850835395e72d8b628fcf1f9c4294e55850635ca725c3e907ce20f2723c071044e3aba410c07f0299002e1de800a80bb01dc02e4747853e1d1a0d3c821034d390e7028d8b01f6323271ecd8b01f2345271ac2811421333e47d892d050a25e240ccccf120d1fce83087f310d60a0c40c4e29976e1832033c07100cd388671083e907c6237a710c8d107ce231a4a5c5950b26165c4a54cdb834a0a847ad42d7840a336a0f5c30906060b5a0bac17503d5387e2c590a28b9f16342e747eb8fd64d644544e1b854e497a70cd1d7009a456a6fcc3a7074a2a826f3c5b5137d372e2879342891f0fa4247414f829e2ab41f383e315a136266e58d889bbf067400f4dcb9c4610cc7144c3b80e230ea6b5cef123091b86370935c9a3f0a3c09090449a1310bc71647b789ea1eda67ac4fd1e1519ee26f85830e2e19ea651d0510d55314e6298d1e98d7358464780f11a2d31866308ca2905f0cec2a7427d98d6)) (q (ReplayFast.packedGroup 6 0x5242298377138e43743a5870d0a7a12444e1403981ca050c01c8a3713124e84212903d171a0aac81e898712fa0bb427684590702162c9b2917122810e0645388e90ba6075470a435d8b42177a01cc0e5028628dc01c4199850a127c2b64039884a052471f850b0a5214c401c89eb13c6269c18e82ed1fe626da01cc285055213b422983770072162c2fa874b0e861c3478a853d09223cdc4d2403989da0a1401c81990e860b242fa855714e6019447b819711d1066678a8f371351050e0cc88150332050c1ae8a8315c628ac79f87551dda4dba1aec7630333050c28a838b162e2a7c3f08a471636019617685170b6e11641d3831d0ada1b9437186b90e121b441ae835907021c941df83c50a72124c92193e725aa190c0cc8064871714540a1892315322904142838b130627aa24fcefb0e9a43721c5ca41050a2a6458882ed0a2e16dc3eb87d90b8a0e9c18e8f370ba62f6c37286e31df61ae438486d10e9a0d64392838b078a3e9403a81870196127a491c923142613b45ae8a2092470a14276838f1359145628a8923152e146c51f93410ad9248e0a1851514a6248c3508a109247294c2da860d0eaa3bb42b689aa8a2b050c49189870a2a3b843aa8eed1e6e265a491c143142e269c28d89d7054e3cdc372870913c60e2c176816b03fe248c2e949d7850a16d44eb4a1794a62cca0a1c143142e20565168af1050a2bac40a8a85063a037c8354a1793921d8e3b18a2714fe243e1428d968ec713b43b18ef5140d1d8e14283379b2e267a0a1c0e5028627d40a187631426290450b84ed066e3344522433784b60cdc4878e76942f24b414384ed071e284a3b1c1430ec51f964bb8c4913d5050e0a182a7053a1f924d0c0ef1b191f963f2898d135626849d347e58b6a1f944c4897d0aa63b423f2c2850b6a1f944ebce6d11291f9614284ed1da2106c3aa86270fc927563a18f150e920e9c95049bf874e037c38b8f3688bf25d43e589008287050c4fa89bf1319088637e859109d61254110845e937f26ac75489a18eaa2596776856c8287050c4b24997a7ae28124b2c965131e25943b149838b163f1c79b496592ca4efc4be45538aa61d524b2c965207627aa4b2c50f16651d8e142876313dd252e22b8d9880d326b44f080691e6d050e1d3814292930a1448f490f8b2a164c50c48d7850e0a1448e4143828627b44d589f507db0c742888eee828705241f681428ec713b4732838f0e8626b471d933e87db0fb4231c29517c10fb6231876307da27bc4c489b71226276c2da820908ae25923b1c2851031118e2d0901c87db1444276894b07da1d243a186851c763aa44de8bb9123227848138b47045e118c1278bad2211050e4d6897d134e26742da828505921d240a1890908e3004480e41438d0a26741048763045e11c44d140e59002012607280490e46050a429c6cd2521050e072804902861f4e1558b42828703940a1842d885a335a0a1c0490fa6012442993b913a6050c50b48538092214c9dc89d302862ac40a180df074e2abc4d0831d08123dfc9b248538f5e039241fc20909891f1e38285539dda3cda024c04901ca0ed62918349840a29e4188926e83a70aac787404f81be265c233404996c6274407283490b72459c41f804f15b21f1c55a83a715162bd42888f9f063a16dc17686e50dc62f6c2e986b90e121b441ac838107161c941e28539030e490c96a86430092074c032404f869203941da883f09da03942dc91670562013c2a9848923ce177a41fc0e50a5245922a9c9bf0aa61b9477d87090e9a405c48745539e6e26821a4c34916c5119e2fa87431e2a037c2038405098e159c2334349869203940279088869327544c186170aa60d244e981431292037c41f434981ca185c74e85530e863c54429834901be37e493b483f8e863a1478a8bb320f50d261a480df0bf6119c46b84c7231d17ee0cb85fa81cb039441f89cfa772014a41fc0e5107d26c61538afa83670a7c0d949638af6178a4aac4c50811039607289d6838313f40cf8e73040a0a2c88781c091d30c747628f3686d3165c1b44155854641145a68205051642ec165857b02aa3ecc12e45d78a3a4f322a9c8530bed039607282a30aa603942eb82a30bde067c27e90bb1ce60814145858301b2379c0e0910f246a255497b88e90eaa2b647768ee692ab149c57048e9a5d64d0a3e9c7d31541175e73d80e527aa175c56b8ad912aa143c42984ed050e23a22ebc5d715ee4f5c558460b8c1639ca2ebc0e50bae39ca3e9d3b90fa524f62778b2a921f258c392893c81cb39ec072432b85da0caa475c3a70d33131475d44c181be1a6426093428e2f08242c884c48adb037c2b645e5874e4a32072c0e5146a288c51993d7142d03964ea80e513ad13de0b5838a81cb13dc072804f0bca096c25885e68bcb1c5c4e944f789ee23ac3a49311136113de6f380e516c616ec4df89b1121e4c441d187490ec613dc4e643498412243a072c5e515fe28d414280e50692274a395c29f0e561e822f2c9d101ca274c2f28a330db3162c36c93448bcb275407289d30b160a142f2492380c6079a072c9d71306248c07289cf15ee278c14285151e59273e49189d501ca273a491c04f156e28c45118a33267e1d54313869f12462a1c5174ab793a227546f389cf8a1e273c3064a87802216ec81f49cf850a) (ReplayFast.packedGroup 6 0x180450c42218a1e3b843ac86ff0eae0e9c1108f91123d138e2878ee10eaa3bb43ab86fd0da21b1c1d38a05141e163c1f292850c421ce475d8b5725ea3d6416a849101ba023a164c3c50a1e0b2450a92ff13f10b269e5831d063627da02ace5f00aa284c5018a2d14420dec7cf86e50d5e1ae45a0859916520b641648a3c80ab015427142c985da1c4c7ea40558a1e397c2cf831d1dde28544fc8f9f25fe1b942d582c900aa2892271c50f1cbe281c9e689f6834700e4072861d0072068c07244d9a3e227ba264d1f1229213fc4f583e5132a400c4ed44c5892a1bda1dfd331016e2d821dbc95315a229dc1c0c28108f1068e30881a2868b29b449d838115010b261bd833084e316b44e341a383460b2413888ff11c623549dc91f11206129c443427184e24ee41a28f9f076e21cc8f88894876f0e9406f821f050208242ce84c50b5a0efa1a2d3b9118222fc2d685c923e221da138c8cf277247c443c828104e10b260d182c927220d140cb84d90a3e4b1477d84c904fe0a04748899b076e2c1c8f8896889934b1477d80df13364a8c1db85650412132427490b512e61bec4b444d9868a2a1454c84f9277242d454e8945094f16c42e4434594ee2ab41d380df0ada3bec2538a5b081a397c7e883451dbe2b442c4895304fe16c441f44a794ee147c0cb83b71d922afa164d39105910e062d685c88593068c28e829f27720e0413f82811d22138c16484a709b216b49a444d9a77227ac8f88b9912b9129e9dc851d053e065c25385ad1fc5129e3d287a30ce62a32164c29f1e2e0b2406f823125e50e0625385ad09b213dc28e829f032e14545cc83808a2b4acc52544d98592037c14f87a11e9e1d749ae42c9853e0b2453644a7a7720a7c0cb84a709b213de06f829f032e19e226ccf171cd9129e53992b31499068e9c881a2877f237c44185b5041223aa138c8b711a23c5c46389bf10f1068e9dc81a304e2238c45a890311aa16c42c783e50b9240847f4888725ae23ca138c8c5094a09c418d92a90dca3bec357875b077e0dec2cc9345066223ba1dfd33f117109c645b88c706323bba0d1c8c5032e09c40d1899b09de0a0413f8e91077e4aa45be927312d10efe53b8aad077e2afa0d1c197133613bc2538a770632037c0d14271918a136427184ef04fe0a7c0cb8e9109ee037c1388557253113de14f80df06363a4c5b984571545138e14f80df16e6264a26cc4d9007713bc06f831b00763a4a26cc4d901be1cac14f819716e619e454044d994ae037c395449f893e2afa253c0df0f09129659988b0893f115c26444798b6226fa0d1c4c90077155c0e240398076263401c80e52792068a1e1cd7b18f603b46a741a380724dac1e14175834605d2238d35b09b22b72231cc8d1c0a03f468a43c380760f0a205c0df15e229ac4bc85b1074e179447d87168813037c14f851d0b5a1f2c5af895e878727244fa889905e30a7c164c0df16e500ee0728039279200ea107c58b0b9900ee01c820f0a4a00ec072420f881227bc20480e50072263c4e5936b050a0524276842306aa226c3c5878d137a065c2ca83a305921d243a186c70da23c5474280df251e29c4957826f13360c8418f829d0ac2083c1088bb90722188c22986a50caa0f841d98f9307860bc43ce846313e5102601c8409131227149b589d68813039401c840913020524287842308160e22204c50f1666102220dd3cd13fd102e4d09342881313b4142841b26d6223a1e2c5ad0b6a28a21c5c5950b1628720b5c5af02d50ab60cb8519071505ae2868491257a11e40b582eb055909b614287e512ee07c63a1820901be3a1438a41bf8b1616c410489d520e901a635187cb1299019614283a701be2a54136403981ca00e49cd803901ca01a4032419585da11641d38ead0ba623a43728063032a1c2427b81f080d3138c1019357054e0a5429384fd0336080485891ff26e206fa032c06500d226321dfc45711d101a603289f501ca037c1df806915062384576831d053e08c42d686e0877f037c0348a8311c20c7414f8231081610241408efb12be1d6c23889e480d316d44d5856d1df61d6c98a889880cb039401c806500d2263c1df8a290b5a40c450a43bf913e40ec3508a0e8333075c8554069850a0efc06f806911c62a14577831d0b16252c56f81c51ffa066453041c58ac615742b2895483330e7487e8ae50b5e07144b085c9155901a606f8285135a3a6403481990789124e4b78205269a1c921e2c9030e2a0714104897680d30a1403443bf850a365c1df8a811172162c0cb829f0c1d0efe14285b5207639b4460406581ca00e403283bf145a284c79b8efb0e9a05241e2827f050e0b5c49643c59f4a2ddc51e43bf80ca260403285b5029225f41d38f3725e63bec3a6829d077e09fc5f08818877f3e945bb898486df14842528a7880cb01944e5828516ee01a2032c36f111e01942538bb7077d0dbe14285b506de0efc2b68efb0e9a3e945bb8892877f0a14736436f850a0dbc445438b89ea13221c0c5b51cda22b219cc2dd076e1b245ab41438d563b3c86e4065850a0a7c4cf899309ea0c64032833926ee169a032c2850fcd00e60728143007226344f68425146e40f44e489ab00ca279c9b289650e0901963ed8065162500e607281430072260451b89c5084a4e8481e8b8d084a40f427682a9050a))))) (q (q (q (ReplayFast.packedGroup 6 0xefc199895b15d2237414390750a3a18ac3a18f2d07263a142a5829d0c6a0ab2199d36b27720e241ca833312bd0e569dc838926d615849dc8389050e13b42cb846713010e2628485ef033e39cc75180d9176e13dc4e4406980ca0b9c1df936b277201a49b585090bde067c7398ea301b212ba034c06907121fac143828510e90e262da83891b5e221446980a70b3a2f021c4c38911022f1c46740698b6a147430687570eaa1d6c36386910c4e18a41ca806920c215b44a8892b10ae10dc07780f90e8e156c876456da2d62522034c5b50a3a18343ad86290eae1b1c1ca806912a224ac42b83a31cde443421b855b258101a62da851d0c1a1d54313838900d242e450d43958b6a147430687550c4e1d5c36387cb167641d450f42e7872a0b9a2b2d3cd16662802260c2090981138e6ed8dbf1bda33343a08d3885cf4ee417342fb8eb21d545d1875a85cf01941df82fb05ce15949b584e28acb1fcc5748a5d144e256c06f836889c7138c4af893117ea4f3a271c4e30ac3238451582811d85138e89d874b0e861d343578f150c524f9431e89f885cf0bec1df806526d6138c3f985610a2a0b9c06f89268ac335d43738a3e8a2b165c8c244e3a67e1d54776862709c61dbc1c4913b0ab20a14791891a89c74cfc3aa8eed0a1e2ccc7958a0085f70194271936b054639cc85d80d904360bec5db89c909ee140e83f895a89ef1bd479444e380ca4dac1518e732176036410d82fb095f1c849a14333924235cc43d42e788620b9c8308285267e1dbc48d8c4d0eb21d6c2c986af0e1a18a4492914b0872140c24480fb0666305a173c5b50712249c0d98880855b23743948a268393168425782e680cb4ee427183bf26d6333c28a852509fa4cec10292031f2e2c0c0328a2d15e2238c53082ad15c901960f484cf0d2a13f41029203199e1b5c4fa8431082a13dc6ec8dbd03920734032877c8a2b138c667936b0a2a14e65168af112c2238c575819709da0824347451589c6145228ccccf1156241444388ff1cca037c1d3854b0412165c84d4515999e27d44f78e650e86171c78a8eba89ef24143bc88b489d33a6477d826f0e9a35e2271d3b9033e17bc0f483bf09c609fc24f84e9099339cc06c8ebb1df61d3437186c7099113a6292923509fa4a2c42644e385160efc26cc43108263812264c4c912f2254c8b5897289930a1c250cb3b15a50bee2bd852b232a0bec38c449f95e20a1c4b043e584e218321dfc22105d318cc01c42c98a1e2372110c20b0072039421181490592088422942c9854639cc14580e705d108861c882208203111408042718b6a09c2119c58b0b2e2572105c0e50072082c2128ecc841700e41f2803927aa0efc01c80e5093e0b245788a9f063a07a4119820b1639127e1df803901ca127c164867b15d22a0c18e8e7304660364576930d080d0b260a482a30591127e1df803926a6182a0f0d1ff049a0782238c58b22810f960728149211d0efe01c93d5007203941df814905460b241f2896115d60a1c2cb84ed0bea1d0c78a8f3b150908ce151828b0466356435d87950a6a2f5a1f2c9ad1e6e3bec48c874d202e13b44f743bf807203940a482a3077e267c164814905460a2c73990bb059a0364103824f0f561b8c77d86850e9a24341439017168e13b455343bfa77e0a8c0a482c90b6a0e9c73980d9080a3bec3ad8f29134d08ce1518149051639cc85d82cd01ce08cc030841710d10b261458e8a85370a2c73980af00d50886151828b1ce6413c16680e70466018423841958a2e0652105c9790b22266456983e51b45068e4bb8597163900e602a842d01ca00e402a81a31302108c0a493b926d63fe47f385a526c6082c4bd897f20422612105ca45143a27fc4f587ef1739068e02a842d00aa00e40d180e483a71f2c46341a3a6f24ee40e981a313d6082c57584d90b6217244b9420ba77227ac2d685c9138a4ee426489128347108c0a48fe703464ee406f8ff9053249cc2d2820b0502029c99b420b926e25dc94389688347108c0a48fe727723fe414c92730b4a143c06f8b330346353c140895d12ae4a1c49841d383a62b3406f936b119e43d41058aa683a7074c21181491fce4dac7fc927311aa16944a98a5b032e496c14084ef093d074e28781d284170a7c5af41d3884605247f380df053249cc59981a326e6251a0d1c0af221e11c2080d2e1015e341202ac0e503460154212810103a62622080c425207a261c51b810112fa26042db82ed17b60f944c54101942a281450e87c726c901560d1803901ca01540808a13148228b451083a31f3e1b8c36386d10416291494d8b570c42029c16c82ed125a261c00893990942280c8108a3c8417397c8be8a03041628f431882d917b249cc496420b85ba2f6414d892c8203068c01c93b90442040450388af145104060728039034601549dc8221277e28343c8878f141e163c1f282c9081a4e6476f891d04fe449c05380571b464a6c1df8321063e1b0c365820b041a188c35f86610caa421c08080c701750b2627c83a513ee40847918a0b0dc616943f44221942a4efc5024055834600e407280550442284c5228a2d14420e8c75686e30d8e1bf45ab82d907ca16c439c916909123f5451e422181ca00e40d180550442281c50a923114510886164840d078a143c77087551dda138c7cf8a1d0442) (q (ReplayFast.packedGroup 6 0x80492e920303c106fe22c85b705b5054e01d8153035a272401d8153035a0a1c19b41ada77e082c218842f0a2a10c40d68a74836708146d9815483470e8420a8e2282a700ec06e8af1150a0c7483a87431e2a3ce206ec1530076082c0d18b17153e16dc17680dd15a506b620980a7016e344a0d1d0750e863c5479b89ac82a700ec10580eb15e2127c542815306de2baa0a9d0750e863c543a5870d0b2e1f0c3e285c50a2213b41be8c4b278a15043a28191027604e479a86dd1f3e0fca075c03b01d62a7c1058f370dc61b1c25040eb807641d43a18f151e6e082c83a87490d8e2cec53b40dd967642647444069850201a2047c3a7213500ee216803a80d30e9c10480df0d3101962d6888d1ecd00ee01d84fd0a4a01942f58fcd040a4eec14c84ab0b4a4cec9b681ad02a50196047803b0a4a01941df820526d601a42a6848901ba068c0e281b30b5a03ac3e580df20fe23820d9ca2915da237c104829f20c5068e2da81a3036640ec49582f11109068e2da81bf0b220ec439a87331dda4f1a06ec67b1e0d01a69b582050a4a0efc03480dd038a068c2d680eb05021f2c06f88e106d222c2075c8a3145614742d440dd89fa16d407581b301ba40ec2048884836724a406f81b281d716d40df859101d615941d3851d097a082445441bf8b6a145415640699ce60a2c70c8068834728a45768a5f0f6e237a06ec5b5125621d42c5851d0c1a0f9c3ab875b0dfa18a406e40eb8b220f9c2da90751c821d2421a86fd06ee4b441d8408f80760efc218808f040a3d042089160811f07a401d8065077e08149b58069199e023c2a6848901d62bc44b08a2d11c607c483a40eb999e03ac4bc897721ba16c41f3858b22e503ae66780eb0412068c2d883e70b22173444b873483472c740d183a701be17dc2a5909a81d7291452385b107ce16443cc408f83d201a4667936b011e2bc44b08a61145a238c11984f5041217ea047c1e900d2333c9b582050726023c3bc8936811f0efc1c9852520ea165c3a4874d0dfa18a404783e701bb0ec42449240811f29a42058a4480d3149478381c0807701a401d832300ca0efc0df8fcf011e03740e280eb0a3a0b220e2c92110f62fd406f82310aa903ae075855f078a16b48218a5881d718343ab87550d8e3bb40758591038a074c50a41c587d20e9485792c1232103ae51487cb11bd03767e685eb0a12067c7838e731d46142c06c8e290eaa3bb485789ae811f0c8c7e78355038a023c06e84af124d03762da83a7111a12943618b3b1435023e287933f0eae1d6c3638629011e253c6e58b33086e117c48f80eb2535023e99f87570dfa1b4428785b5072a0f9c2c883b10ba2124412883a71b963bbc97a80dd063e023a0e2cfcd0bd614240cf8f071ce63a8c28580d91c521d547768eba837f01a401d832d00ca0efc1aa81bf26d6071417d826d12ba257c2d682330dd509b617385910b5a1bac51587cb11c107162da81c513d61fcc81d8dae838b143c99f87551dda0714136903b166624aa136c5b512524f9415641c5a67e1d6c31487550c4e1d5c37e86d10a1e16d434f82ad074e372c5998eef07ce4da42c892f51ffe0f0406e8797063e10dc2e880c90c26023a0dfc0690076142419180650bde067c52a8ea3037e39cc1c4827101b2140c57441bf8e42182a034c03b064601941df843106aa01a40df8fcf038a2bbc4b08a2d11c6164406f828104121c540a78aad0d260e9424e41c58532071456689eb12e6129c52041c5874e43e40e2892d12ee254c2d8933d0e7a1b8c59692c912d107161d38431029e10040e2828104122fc410685b10ad20b6c7a788d501be1c52106cad1267a396459d41c58862053c5228a210b62029c59d873d1b461b0c98d823f09860c7c35f82db041a023a0dfc06900ca0efc667936b0a7214640e28b1b13d625cc0df8a40838b333c0e2892d12f225dc2c584ed08cd07166678431038a09b41f3829388024e72136c26d1639071652283e7038901a631983bf051601a426c41c5948e28842768688807701941df81c505264dac20d803b05f727ac4ad85ad080900ee235803b12ba24c417d93448077143c140803b0b5a1f2c45882fb277900ee52f803b11bd11ae1e289f905f63ca220dc41b08d61294257c2f11101129614084c088d727f42eb88a4883710c4287933f0eb618a420d845f26d22ccc626445f966624a220dc50f0b6a106c1f38e7f12f61f2c252441b9666106a149c43108be141c14982a3082248a485d445f886210541458e73221e02bc2314405944e1f2c46e43958b6a27ac99f87570d8e2cec50e87cb11a10b9e4f58a2915da395446f41b3925225d4441828503650ab622f8a42838b01941df82ad05ce4dac1ca8aef12c22bac5308a2d11c61644140820901be0c6c27781970a2607148db4395872a25dc4b98b1f126d0e561ca828108d629a41d380df0b621c5c202446b872a0a0414c843108160f9c20084111bf9102e104828108d6240a1caca4114062c7c52242e7855a01941df8431199e4dac20a8c2d07260b9c5758a61145a238c27685131ad90b9e1c982e70a310e4e523840b16390b9e17389771f8a24da173d0750e860b9c0df826c85cf3c547958a02855b18cc1df8431082a0a2c70280698992127a032c2e726760b9c032806905590cce6e18d93045233e2156d36b2772) (ReplayFast.packedGroup 6 0x49ea02ac67713d9013e1be84390dde1bb47768d9080773b2c25c871e806b013c02a8035009e1f4c218803500d2013c9dc840100ca00ec0aa8a288077013c9dc806900ca2bbc02793b900d22574104828100762a0428d813b11be00d402784f90919019602793b9086200ec034803508020554218842f00ca2a141a28a0680cb10c42008e2d07d2053c740831d0a36037c5f64035806a037202ac03b0c66015201ac04f277201a401d806512ba2a043de87bb15521ee40538f9f07d61b8c37486850cc2068c3918a290502082406f822d045e00d475a41a380d2013c9dc803b15022aa457782710b45019602793b900d200ec03287230f5e06f40d181be837b24ec5368a0714fa16bc2e441a39cfa251c50a8aa50502082406f936f09221b943748f4f04de1c340d14065809e4ee4034803b00ca06f40dfc95b15ce1ee45534065927629b474d8a850b22029c1d28064837b00ec218842f037e013c9dc84010a221d4405b8e311c5a0d0c0a781bd18d506fe027843100d200ec20881bf05560a6492541bf837e10c4217843122d906fe0df8a4b070629fa0dfc37d21c101a602781bf00d24ee448a4069837e037403483e70b6207843d78bdb05da24420f0c0dd009e4ee4218840107ce00ec68441bf809e037403481bf055607945a187af0e464ee44f5851106fa0784140831d1e6e225c37186b50d8e0d6459d81f185da2b0a0f2c04f037e1ebc15580dd00d22d0c1f3872303ca1ee41c08a1a83cb16441f3900d0702261a0dfc04f277201a406e803b037e07944f583ed0c6608340f841e5886210bc9dc84010b62080431981f1041207941db42018aa61aaa0dfc04f0c66013c9dc80dd00d210c401d842f08023e9c0f08281041a16d43e581be83cb0f8c61082da83c3078450e41bfa77210c420082991bfe3a4470d8e2082a714a42df893c80d3013c0a987af0e464ee406e803b121206fc2d8859100d225f20dfca73141e2a4410481be82a700ec06e8431085e013c9dc8401028638b207bcd111b0a03dc643414387c63a1a06ec2e9009f00ec10580dd009e050c49d895f0556054c4ac81e512ba08cc0f4895b24a215ec10090dd050a42ec49042018e863c543d5936f01b239cc49041e98922450476d8d5c83cb4f0c4ad84ed16ba251a0a9c2ab0a5216fc93092510466256c359914105d61d2c7e9870d02a5050e02780dd0076082c0a1894303ca25b42db82ed10ae2f6a0f2c2ab0a5216fc930925112ea25c40e0c37d0dbd050e02780dd0076082c0a18f370dca3bec386874d038224541f38431052507069e189130b720aa46ae9141091216242ef41438076013c48440eb8762079439a84b925a5013e02780eb139104e61ba8f9e81d700ec027899f20ea1d0c78a87ab26de03647398980809f037401d804f01d6082c0a181391e6e1b8c36881c10b7e49440f48a3f20c211e44f541e99e6e3c5437686e91e9e1b9438686b9063a14441be936906b2290c17582811fa6120c24481a389764e4a09cc1430556082c74e93c3063a3cdc37286e30dd21ae43638f4f167604e451f906111fa065c2414139a4c2142c09c41438416050c79b86e30d8e1b4437e8b3b034607064f883a913cd068e2df9251034627ac2c8910505be0ec20d1c37d0dbe2b3a0a1c2ab04160fdc930850b063a3cdc37286e30d721b1c59d89ed02733d4c1be835905da2b12075c04f034641d2027c03b135600ec143859720ea1d0c78a80eb009e25f2075d0750e863c547938eba81bb00ec06e80eb1276257c4b08139121e248209cc0dd01d604e40d9895a8273037401d80eb127625843ea895e81d70374075803b12864efc4bc40eb81ba00ec4848d6b0076082c06e80eb12121dcc3b8814312ee16c42c583e70382333c86e87490e9a1bf431483b10ba210d421b819306fe04e431741c192ee162c2d882a3034617cc85d84b7040e0e9c8028f3683471d0c78a8f368287082c484814312e613ec0d1892d12a64c443a686290e961c244a98e6306ee462c24941a3828606cc4b9414386c6254a075c03b041603740d181e904023aa43ac87550eb61abc313862901d624d42c581430ede0a1449981c11235080649b89770b163cf20f4c9450ed61db449789410b6a41a42c583e70e92390421a84370dfa0e1409c83b10ba207160c9862e834724246b581a281d713d407541a3926e13d4484831903d2068c26781b3038a081427e8ccf125a221c7cb85f9032e4c0c4b741a3926e24241058379086210bc0d140eb9cf2432c07d8e7481bb03ac06e89c8837b03640d6c31d17d9037601d80dd01d606b40de90750e8638ec100899e837b41d43a18f15145a4dbc54241ada0ea1d0c71d89cb035a06f4100c51b07c906f679f82a3150229f433d85ad268a183453f851d09f622e497481a5037a080c1a98324835b272c1438d9704160704525843114fe0e8420a873681d700ec0d680ea81bb080406e89c882770a7c6d4826881bb080406e803b20ea1d0c71d899f0a3604ec1b78e2882a712246ae413b8076082c06e8153040226044cf85c5138a41d43a48685064e146c3a5870d050e13b41be8d5d0e8a330409d8191135e1dec39f822c840303740a9803b0a2a4efc2528a1081bb054c01d8ccf01ba2bc45168a850412037c274936e83e328840f0c3e30f71074e16c8c18838b081415385271f0e))) (q (q (ReplayFast.packedGroup 6 0x30bc6658d8b1a6e0b041fe81b70baa01c40b98dd91c5636947198b2105de36f20a7c035083e006c0a782c3016e06a40abc25d0035053e00d814f277209720a7c035083e02dc1a5410182024d5469f410181de03ec62e406980d204040d88de2820331dc6bb40699aee03e46804051a47a033a027c3c7060e179a00dc051006a01a400d8149009e053c05782990201053e05b866f17c610340d8935b0652051e67480f31a7d013e00d814900d2014401a804f015e04040d892e107f205242298399082d04060a4806b019e48f473340cf81fa2b72027c01b029201a416d8034803701a40288035019e0afc162801b009e18142088fbb0ae609f40818276809f01a4109401b819e01a401a804f0206006c13e8ff88037033c05b8051058a006c2098462803700d400d83fd00a2013c00d83e1035e07fc0678105020602dc162813700d200d434d831306da08c200dc05103fe033c0278103058a0afc034801b006a1a6c2f483d7039e2d8c183830302ae053c3a89060809f01a405b8c6b006a1a6c0678051058a02dc16f93b900d22e3c13e810b026e006c0d7916102020db45b8804e820301a401a8051019e0b1405b82df171e15c42b583d50d36051c2f5801b0bfe029c0ff822c819f01a405b8259019e046408040cf80d202dc0678b5281fb314463380fd19d5073e17b83d6819f00d40288069016e033c12c83b9197e06c488782a3023a06bc035834307fe073c18992ab2262020c0ef81e11a422e1c65282331b05078668b80f91c0d073e2f482c8837f03dc7fc821282bf310c74a8c66820332fc5a9406982020a6408080350852107c028801b0d36073c1668109021e2e3c2b585710ae609dc034830f02bd01a69dc8b63059a02dc0a381370bd6458428381ff009e06fc0348c7f0df20a043f781e5113e46444bf41bf96c6029c0d7850b1f42303414081e503c244f40df41cf82024ee401a8429083e014400d869b057e048405b81cf065206bc1058ce905cf03bc66f4101806a107c0288101058a042405b82df88260512118c2310cb5040601a841f00a2104c6c58101059a0b7c0578cbf25c10b7e0d88d0482030adc0908c5e80a304040288299059501460808051029200d408682b9022a2e3c13ec0f7060a3432100c1b718d506a66b281448203014408081558292084a0a2cd151abe03cc702410180a20454165810f021202dc0a484131a7a33ba07fc1551ba50146169829905a200d41dc81a9086209f408c811d015e033c173807900a205143318653017e150a028c035077206a421882d104fa046408e8051015e0b9c08083d701fe01e40678b2f17fa361c6bb8307031e08046c7410185be0b9c08081a885cf09f40d482df0732443a16fc1a9006a014473342db816e0b6a13ec1a900a200d413e80b505b719bc5f18e67055b0d0c20b427d806a06a41fc803500a206a415683d6840702dc33741a98426014616880b7024200d420f834a8037006c0d48051020609f2028c2050352080c01a805105a1080e1028db3040508ee6578dcd1b5a075c65a420385be06a400d803507ae02bc10181490476443c20c82db058a118a16dc03505be0f5c136c3070606154211dc20505be006c01a81a907ae080c08284fb029208ec66d841304da0e6c16d426d84da37a211dc1a905be006c01a83d7015e080c08284fb091a08ec409420385a2080c17b92f085bf06a400d810904fb081416841a9840a0a9c00d82a3035208ee89881768353006c08e81190242138a00dc2050035055e6f993050fdd006e01a827d00a2006a0aacdd1196a373c02d8d4680a33fe414c82cb022a04346d980f6803709f400d811305be38c200dc157059609fc01a869b00a2006c0d48f87047606dc0bb801700c23d040aa41a982ae014400d82df0a6e06a200dc4fd091a006a0d4c1a918e908ee13e815700a23e1c00d810f05960b7c69e401b8166006c0bb405182ae0b7c01a823b08520dc409a80b519de01848858051186230bc67a423b82ae0b7c173823b026a02d45d842e7806a055c165869b047604d405a827f036e055211dc27d05be043c149415784fa0ae40ab823b05be09f408681110525055e153827d0572043408882df02ae0a4a0aacb7102aa246216fc27d0292104a16dc54f0a4205f213ec0b704fa0962164cb8916c50ab6181845284fb09f427042939a6e36f46f58dd90e82332a13ec2d3053200d420f841284e3009c0128d9c814f029c945426d9992375c69a87411b7507ee68980fd191506a60d48d43187e063c21381fb0086316a134c183084d095e2e5920484a316bc4f4423380ea126a118c617199e053c21b8ca30dda1fbc9ba415782ee48dc0ab4029805207447f5422f8192095a0a7c8d71c6a053a116c2f705f214d207bc56b0ae20f62068cde119fe03cc6a4400981ee03446298c61001209f2106c719217503a62c283ab01d1082e1b3804e826704cc09880c1255508062e5921c83cb27bc1be89ac83c306fc1d68a1b06fa28120aac9171b2e2422027c15503c207941be84390dde3bb47cf804f12a507964b989eb129a24fc8c841e182aa25144a08939127e0eb489e41bf93d60df450741bd82a2055a06ecfcd01b9068e2198b2682ab2de44e940e9809a09d4074414f91ae250a06ec19f0a0e322426884e6814f06ac19e40699a9e338c68340658a4e) (ReplayFast.packedGroup 6 0xd6417583d723a22d4a000c001030d029e00080a685e300048f9409b8002026a11ac00104690bbe000882e85d300045eb42e780022e0a16fc00107bd0586000816085bb000434a42db800248d2164c00106bd028600080a08483000412040978002025a15ac0011d4d09de000833a846f0004273413b8002161a07dc1f906ee105c19f8391073a03ec116843100120884008909f046e16b409d9031136d04ee276813b1dea1d2c38693810912125428089a284cf13b49c040fb83f2105c21e80fb073a0e4421880090442427c4f7813b0e863c5413340fb868636345a98c8f01da03ec6b08e07051202ba11bc2b513d507e60fc827708a60b244388423083e08da164c2770592114c20f880d17ba40c216cd17b0ff50b26229884b0846107c41593bf107905b6244816c856b13b482042af8a1e342a133d3d504ce3e7c4d6426789da099c51082ad850a119a13bc23308a5099e2c5859515a104ce2f9813320dd096627684f5104509462d68808846f21449df8838846710c420f822084632a2479b401fa32e007a116d3d50011082e2d7849110a6099a0bac5af02e907e6212845283630abc3f141758a1a4d1a09dce65027645020abc19103f104ee142838a826745042ca858b108d03de2b989628133147409d400f87fa003a02fc5ad04a101362968174808b13bc5ea404181aa0fc2019c071180d003e07b8b3c801b062c3584001985e3f342098001087a30d2000c2e91f9a2a4c0d8800108a60b9c01980010f62003c26a84cd001a15248da8ba717f203bc5c8400d8066000402080b7043e116c23081af04b2003426f800f08ba12cc77e82b48083137c26691c30089000601980410b0602641168001035e092c026800f09aa1334232404d88b6003c22e813309650006007800109aa116c266845d0a9e12cc6618c03184a2d941d78844808300cc02087ad010610c402681af00be135426685490b0606bc125800d0592003c0ff8f05178a055c11982db05bd017e2c1824b001a0b2400784df08b6117423084b300be3bf45d582b4809b003c00082d909aa116c266845d0a9e12cc601804d233e087c1058aab001e116c22e8aba8417003c22e845b09aa13342a784b317ee30945d28c1b158e2d92026c04d04610106019822d1872160c02081af0496017c2c1824b04ed017e007825c8083017c0204033806606c632384168083003c26a845b099a11742a784b305b900ce0208032808b003c26a845b099a11742a784b31909010600784d508b6133422e81b10a9e12cc60189eb15962faa019c41703620cb41648431001e000416c84d508b6133422e854f0966300c4f58beb046e46840228033005a1f245338bd08067003c22e845b09aa13342a784b3180600cc000802700821b041c68c1c801f327c105800f055909de5d587ec801f003c16385dd09aa13342a4827700020b6422d8c0310b6096c8cf872e841715bc2bb85e3001e0b1c58685770ade0bbc10585e085df0c4c537800e84170b0c007cabd041630bc17a82f10b060bdc12581af099a003c00082d909ba0bbc187834e85df0bc42b784cd1c9a0bbc20c42f7801e177426682f105ea467c2b78e4d04ee000416c858308b60aec85d8bf90e5e1fc217ac2f105a6096c1788b0a85bb300c000845b108a216c16e882285e30bc42bb856f0bc20c4c00742f188ba003c18285dd046e09dc00082d908b6468458a872f10b10bbe00782e9887630d211bc00105b215dc2c0857d08b615bc11b8480801f30bc9dc800f082500ce0198b9f01022e5a007cc9f0ade15dc00785e285cf107c8cd400f8416003a15acbbb062e2f4a007c431056a003a16fcbf317ee1a045ac42b585be026415a42df8b8a10c45d380011786309a16dc001004e18b47bc866d16a22e548e78b9284b3300412c42c9a3b64722007c2770b8a00046138c1d16ce003c59c42b5992a09dc2e2800105b2309c5558c1116ce2f245bf42ad8aee15bc14dc3130bc109de00482770aee15bc81a4277862609da02dc3bd00b509de2bb9083001109665d080cb16d508ce016802b16dd08c626f8e9e845b16cc5c28b8101e62d42106c431083e00e2105c25b016d07a60f481470012004430184128407051c66941e9828e334c102814710fd079610f817083c30d34891837283bf13d470f41cf9c1e10cc70841bf8b1607a20d4c0c901a634820c3c0110bf905561e9919a829f2c947504147852a00220a1c1431d3504ce8cf8ab282333a5c6074117854a45fa080cbb51ab503a6194814705ce33aa073c3430741027e08083c28037104430340098012006c0ab93b902a9007e5f780e7003d00d60818e70803700d40ab83fd0012006c04f80af16a5027e101801b801200d400d8453089e0c440ab89b50559006e00480350036027c08b81be813f02dc04f93b90695027e00d91ff016e027c1a18be2813f0024164401b806a055c2de801b1ce6067c151828b01d2083417a83da8037055c01a80090036053c04f804d026616f408c913121ed027e04f8130829f35940ab409f856a334a03cc187184500260ab814f023e046c0908109003602bc01a841f2772027c209886905820ff403c8c6f00120a2c8988172813f055c9dc8035029e042420f809f08260a6a04fc15700364ee401a814f023e046c0908109015e107c89892ab013e0eac209806b1862)) (q (ReplayFast.packedGroup 6 0x37540318d27002635c41af80951a8e2cfc0d183bd06023742061c0671baa004c6b880f51ba610cc06140f581ea019c6ea80631a4e0ef41818dd081870d7c06180f5809a32d48ff80671baa004c6b880631a4e0d7c04a8d4703460d0a04ac04d06e9012e0268cb5012a012c33280671baa004c6b880631a4e031c6ec91cb1ba601fc8fb40958cca004c6b8804d196a31cc03b809506da19f204ac0131ae2018c07a4067809a32d40098ddb02520d7c5ef806702c20f24135840080cf013465a80131bb6047c64180131ae2013465a830f1ba6376c08f8d4700fe018c0a68d2680c701341b98cb4809b01346a380131ae2444467d809500e2018c1dc8ddb02362dd4693406380c637641af81b880c7018c1dc804d1a8e376c08d8d27002635c404a80711855018e0268d47002635c46ec80ff1ba648f463980431baa035404a8067009a351c6ed81211b9a0254031835f06aa10bc61987e31ea6075c0be8dac81ff004c6b88dd5012a01c41af84330082030e1dc80e4812b004c6b8804d1a8e444467d80f9012901360098d71009a03bc04ac1471b91013600980951a4e35c40638071027a02546938013009a35c204ac0ff01860364031801317be04c4095813b02aa024404a413b80260b42061c0d9002635c40388cfb1906030c325866514a1030e67d80131ae2033406c8c83187633ec0098d71225e018c0618be71ba60c3c18493ae81870c0418293ae809b198c329804c812b025406183cd0ce204ea07fc1271bb503d66b48d26809b031c880401386ce349c6ed8109022604546a38cb51b9a022c0268dad03ce075c00986430cae19d45b48f930302371467d8d95047a038e00487e280270d9c6938ddb022604246a381151b9a004c0268dad01c6375465a81d7188a103c1878dd281c732d40eb80cb077a44046e886590c8a311420783031ba5013600983b906ce349c6ed81091a8e022c08a8113196a00ac07180ff003a052c02681510a66365417f80251ba20ef407a8dd481ff038c6ed8113022a3ae485840f5808e0c3c1858dd31b9e217c16a8fda81c7038c6ea8ddb022632d40848d4702fa11d4182830f061637446e98dcf05aa2f32071cddb0212351c0898cb5008e0d9c693808b022a373407f86590cbe2da46e2938b246e05dc00b82c31b923a7c07a80e281ff004c1b38d27077a37441838ddd1bb6044c1818dd3081e05ea009cddb0212351c0898cb5008e0d9c693808b022a373407f8dd5017a196432280131ba6103c42f91d9188a37446d681c708fe376c0848d4706ce349c04580ff1baa02f432c8645022632d40098dd3081e04546e6804723b236b462281c71bba05ee86f92371b29004e1b38d271bb604246a3808b01fe375405e86590d3a044c65a804700560c4418483031b9e374401382d505e6004c23a8a09029605ea07fcddb0212044c187830b060a03fa07ac0f518e50d0e6ec83431ba50de6939841286eb0db465a4373824a376a1b7cd4706db047c6ed4369802205a42d0825c86cf043c6ed42918326308a110c03904420a44004435f9bb20d7c6ea843b1bb50d7e1af8dd907c20172050c0a125550d7e6ed843f1bb10d4e042911d04524eb2146c0df14b20a342af85671df6494c26384bf1d050d3e78d86e30d8e4f4c1158b5481c7097c071434d83a200ca1a5c0a519610d162f185e70b121d9219fc3fb05510cee2ca833a867b017422740a7836a029a19dc31d1b450ce61549088866f1a6c07241998b6e0662195c21f001109a602e844c84ab051c03240538f5e014c402419985da11641d3831d0e4e47d48ab86b503323a32029d3b910121f4c40382690fa64ee4286849105323fe4748856b096619fc3f181970d360aa412a80531dbe3c0c40187fd0ff61ffc19c87f884d31c8c3fb42559c9638ba106cefb0c521b5475d8437086a208479941e986fa45e20efc4ed1ced028e064911904a901960f4811509fa00240848113040a05941da8065040a14dc0b98d4f1be632f46e482691b61019600481e9022a019405191f1050a3db4084820d082a037c6a840a3801207a408a806509fa08140b291f102260834051889902ee105459040a3801207a408a80650146042483e820d066e0cac4e9889113f6077c51a4337801207a408a80a302260424106842923e21054102806520fa0cdc59088a7114640ec455433789fa05940b9432b801213f4102816503d247c408a80650146042483e8113026e083420a832b02e62c82195c88b114e22743ef88aa814700240f4811504b6028a0f4c1e9041b0024106918904650ca6288870e834306846ef43278b1645d218bc43b00b90bee40682f78fee0a7c3f14275831a366a02ec05d0d3610949d0842d0556298c977806d1852328202ec05d081a0bdc13a880d27721ff417d82510ff2166c3fd42fb872e3e1213ac2f700ba0bec13a840d100e1ff43fc850f04a24bfa17dc80d05ef017417ad273001109d69dc805c83f349cc494405180a203a202ec1f900ba4e8421e82ab0d36108413a806d18524bc213ac43d14c5061e2db832a81f70aec160827480bb03ec0fc843d082e0cb41a18d8d1c5a323c06a805c81f707e421e837701f6105c1c88343086208844fa89ab063a146c0c38bbf23a20f5c096812f05d6018c14e83590c2a1ad42af8ff4830f27d44d5851b063a03643d586e50d72) (ReplayFast.packedGroup 6 0x122014c0271c0200946968067077a37dc70383b90082005468380c5004601242218dfb057a0c1c6f982c71c12004c29d81910051019e0138e01004a34b400a8d07010a46940138e01004a34b400a8d07010a381434b806707590106702804116f62002020c027012100de0138e01004a34b41de8df7002a0c049734027804a34b400a8d07018a00dc21880411af6021c013803700820054035806781da381a013c027027d0106020803680b7008c40b8f35001219349074037861e009469680151a0e0c141898df71c0a3e4c7048dfb004a34b400a8d07018a008c32c86530cc6381c02d8c23052206446f18dc9058e35ec01b8a5080b701fc03a81ef1af500de0d180110011009e33186531f25005615a80251a5a022c02d8dfb002a0c3c02d8dfb004a34b4700911b05e5005600a80671c01005600a823d004a34b4045805b1bf6011c013803700de01cc63d8dc902c2016c6fd83111c1219540128d2d00f236c4179847702a501e602d8dfb004a34b40158bfb060637dc16a81530c4611d40a5817903c6076c13b82de804f011c0128d2d0196196432286550116016c6fd802b188a071c1888e0906120c0c6fa8df7004e0b540a980790c4611d46d8814b02f105861848df481770c1c704405b80b6019e0b080151c0a111c0dc405b9c020094696802b00b6032c0338c7b2266194c11a91011a9d019e02d8e051c02009469680cb046a353c04580671bea06b465e816f0cb202ea0d6c015015f044c703405b9c0a380411a8d4f002a009469681ad18f6019c6fa80af1c120c1c6fb805b047b381c0f7c113197906b60d6832f1bea02dc10c830d047a09d470441ad802a00946968e01019608d46a7808b1c0e04540898df3197a09046f182571c1207bc18381ac84830054163801303a206243208d9b047a002211ac0150212381a0b0ce07002a090411a8df7079e2fec0b04235804a08d41758b3504c90ad68888d4e848310fc70240af832206346e481af1b350056703801501da381200ad1111a9e02bc1208e011af600946968e05100238e400a8c7b056a0ef4179c3031bed0ad66b186551ede1c2c07fc32d082102be70380ff015e0ad418b8e4904650ad607f80af0022099670281a3a1ce104a07fc2411a9e027c702805d01fe005657e9273002903fe6bd8e0500ba00946968e011bf638e407f81a28483381c6bd80251a5a00ac5fd80b701620584702821f07920c4c21d830b080238246fa85c5012e021c0138cab1bc508d67038bfb07920582043c07704ca31ea012c0251c0d01062238e04804b043c6bd82b5004a0104700811b024e353c6f9812501aa32f40238033038e075c9228db08083049408d8d4f1af60ad465e83051bee021c68380cd0081021e012919a808330ec1ab830f1bf500960128d07079638041e88df7005e35ec06a83b906320ad408d841f1a9e01040438e3906120c446fa92e71c12012c31c849706810246702805d1001009604883cd07a62fec6bd8319004a0904179402597f600946cd823501690c66038812519790bce6f183cb1c020f446fb802f1af603541dc82b5083e010471c83110cd2064c70442b5a3a2046c074426b811600ac03f8b5a84cb01fc0388e051bf6473465e42199bc6064c1868e08839708641224153a23619741de82f281ff0ee402440e187c2420a02bc69b04d5011602b80e11096011443885950ff613bc7e040e18ff60dbc0708f9f0dca0c6428886b906b61c341d285a30aba072a070c0450ff63bdc42440a982920cf202bc045065a105c1b7832d0a6e0dec02b8045015221b42dc88490bda0dbc19f8e25056a0c2497c40a9a0ae0dd402b8a37108d015e1b787fb008a015c82b880a80af21242c587a71f96210c0a9874a808b014c14c93b90ff60dbc022886f0632144428380a90662015c23e885c808b0dbc1968537008a45841b980ed1c4d011614c85f10ff60c64288836f065a14dc1d0836d06fe0cc437286f30eb21aac3b387690c6620747568407086a10e42b180e107de01140cb826104ca1f8c1538dee808b0c6428884ef008a1c4401980fe86ff17c41b687fb06fe2104247886086ff1cec953884b0bb61c6a1bdc3a11c4903fe35a80fe86eb0cb429b83a106de389202bc3190a221ae438680570e621f8a1b9c3a119e20d9a1b7c37b0ff50db64e7885486cb029c1b280e684d70aa4212814904d6113a00fc795003d0d9e224805c86530c74194435f801220321a3ca43103607e6004821f03f10d0e20f833c866b203c7cf8810808b144c1c18045086a10e40fb81f507de19a202bc70d0d5e13bc19a854100ae07cc85941cb89de1ab478f81cb27510b8e1be8f5126dd09ae0a4869b0552017211bd059001103ae2c580ea8343369491b8dbc82570c8c751812b1dfe06820e7c37d0e8906b61ab8df680a30144035419d8882111c7184199818e34ca0c0cd251b6e0ef46dc417b8a3606b20bac511270905562df930e827712440ba86cd096904c62378984825714240ce823681ff144418c837b06b503d60cb819881db10fc18b40c38d8e43b2054c6e50eb211a4201409580121fd2033c3471a05018e0e78d7e809b13d467e404b85c602aa00ad1cb002a02ca009c04d196a0dbc0258dd3002635c40618c7300ee019c6ea80631a4e031c04580ed06063744054911a8097030c0258f6f00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x43c09f87e30012004414780011ca6029c01140018206042c086801502a2079c0878079027e1f8c004828f00020b0c14b8027269622643f78013023233346b084270db2226a000c10b021a00540a881e700f2043c005813f0fc60024000919b04960b0c124400b8216043400a815103ce01e4081810f233604fc3f18009051e22240b0800b01e235140db825f1b8d002e3f1919b04022224005825f1ac1002e039800a82c33274620825f036e32ea0a8c151052a043c0a882c301ba02d40b0800516e1058600a810b021a043c03c8151058602d40b081698a5a42c20b0c0dd001248dc3f1816103a20cca0b0ccb7192608a4653415b89ae07b20a8c151002a05dc0a9d237037a06ea0a8c10b021a2bea03cc10d00f105160a289df100605444c28285028e008a0a8c14b0366276a0a5c151139a052c4f0842d05561a6c4d18f5313820df44ec86b707c626ca0a8c14b00ae27820a5c14b02a627340b087431006054484f89dd028a11c44ef415382c21d0c40181510a1e054c9dc863313ba26149de80df051a0a7c3ac817b053a224c38489a30852056a0b0c80302a23c5471d8ac9053a4d144ee93b90b7a277c25193e51309056e17e816b13b105464e0815113ba002499f87552772189c0a9c9df0e0e45149ea898482a3270428786d913be18cc599898482970024401414585ea200a09fc4e5195a0734659413b8b5a390421b84390db20fbc0fe413188de0c34239412b83ce08ec3f140f78322060c6e040ed874a223439986c30b1e0eb43e08e3717ca0ecc0c982090422193a06ec0090fd903660c7822e80b7016c0cf80dd01b203b48fd910f0546465c82281c902d103b613c827b057a03da06ec0dd01b3036415e904504b903760cf82e101ba016c7398215043608740cf8273221e04148fd82e915f63adc0048b210fc503769dc84470825016e0cf8ce100b6105c71840d98546010206bc545234627aa065c24d02a20da400291992045031614c8022817b017422a40bb8e9a16c41f3820c815f052402e40a987f602a2055c28b00810246152917f0361021e413804510d502062dc835c80eb096c10284b11b66179a017c15b26d900b6017802d1b6d01be00a826c80cf0ac4040405b8bde037202ac0ed082500062bf8000809f11141b3404185960054166403587fa013a00ac2bf006a3d4c162801502920b1c0f9842d2696020407280410012004403a820524e6016c03389ed00aa279c4e489ab05da04ea033c285130e25f40df898880830afc01a934b0ffe3d4c1638041100a10b43fd82ed002201d44048053101607cc0ff82050fc6201c276820a808300d402982bf058a02040568014806b02ac004809124e602ac004821f006a0b1400a8149058e0afc73081ff040a085c03382850082263a033c7890f0e27b47bb8de51a5e36d406481850c5e0e1c7078311061e021c033805a8083005400881f3050a22244c4851d0082016c0378245214a056c4c293ab0b2612243b788c90bc101063bb877514ca01042448130815700d4162801502920b1c15f8801101a1d843af80ab101602bc3fb80ad050607fc10282f7042e201c6f28d2f1b6a03240c2862f070e383c188830f010e019c40440af90160afc1028e71100e036467240ab8c66203405581ff05ed02ae9dc8809058a3a4440181f31c8a0814403403583fe02ac0878035057e203417b8e14815b1fdc3f68283101500d615f803481570524004801102060b148e881a30289029e44482851131024615f9044810f0c4418785e68103417408490da80f3043c70a40758b720a6c131406f81ee15cc2bd829a80cf379470885cb1c2d016e4f882851315012e02287f8809314240954041892a143c27885ad1dae4eac53283270e961d240c4870d0dfa099c2e78081044a035a01bc1471a3a334a014c0c704d5009e1fe908c804b0b248de4023801600540438d7a802b002c5fd80af197a01d403780731bf631ec6e48e0708863814053854706c9002e0118de30052009c700804907c6002c7038e39006e32f40128d2d002a341c04282c70026042408a80bd1a9e37cc32c804703a24c02011c015004e012497380291c020f8c0128d2d1a0e021406280230056093c10c80410c4901260128d2d002a341c04280c50092009c70080251a5a012c1de8df7002a341c06280230056193479a805b1bc6064c05d405b804a34b401580151a0e008c06280271c02002c3268f3500960ef46fb80291c720b1c00981910175012e0138e01004a34b400a8d07010a012c02086488097009469680151a0e0314042804981560cac05640418ca602f2005c2f3001600a421880271c02009469680151a0e0214062802b1c0e010402d83091bea0124025832d06560782025c065074101260138e01004a34b41de80151a0e021406283410096125c1888e0880830ddc0138e01002a341c1d78ba8801700dc65e80271c02009469680151a0e0d54020800b1bed01061b08e06806f381c0148027008237dc01b80271c02009469683bd0226009c00a8d07004a34b40288c1306124b9a020c029004e0c0c01bc1131c7100a600a80411c0e00a4089811f01d100a600a8d07004a34b40628067006e32f402083b9004e381c03c80291bc60d4c6cd8e01077a37dc011802b009203b423181af0026063c7b08307260901e600a806b062e) (ReplayFast.packedGroup 6 0x200403a819b07ce0e9c35b85790da60ddc0b6816a80bf13b402f407582f64f0c3fb81d10fc60bec03a8b450fd907462589360839f16ec25485e083430fe41a14193855603520c6c58b09da45043a18f15066a1fec0adcf15063a3ab4203856304c20ca20a9d29b095a4a120a0c21f0159015e004805702a2051c9ea815b1111015e0a08237085a015c1a38189055603544e98153026e0b8a0a9c1f300120a5415582ce80af050400481f3052a0aac1678141046e015c4e98009052a10b409b815302b70a14011415389da283c1be84390de61bbc386862727263b5c51c414180124f544f9815309da39744c5411b89da073a07aceed0c4e3b0206ac41d084a186c08b8f0f00ae10c401c880681830a0c2cb820901e902e61678105047502ce15290ba808f0ff402340978292035406080b3080217b404b40b3817200540608401016617bc61b802f0226056c17d8bfe8167035406080978082096c04b80b281ab0304161800f005e0c3c0898109002a0c4c0098ccb1c2638cc6af8deb1166064c21340c1822a003a05cc01502920024000802f01720af41538111018102e605c80410292002412d840081830a4c91b80b9039602c205cc149005e1f4405c8001001200540f240b984720022019c0b90065011e01980050f9a02e418885bd0bbe0c0c59a40339a6e03040d085bd0f6a420c00280091c56362c06a81410f9a38c408d8127085204946af8e130062332c023834d0066004c0e381d7062208146de8e33074248dc05983ff031905060028d8b1c5603540d085bd0b8a0ee40a086670db60fd20d0cd37034200143d98b628343000471587cd1c62362c08d8127024a03546af8e130062332c02382031b160c447198033038e075c6de8309246e09c40c6c071006619a40e381d7031a06820a0d0830012050209dc13b0b260eea0e4c3e303d1003e0078212815b003c0564087801e021a0dec00f046506ee00788988373003c74741b7801e3dda02ac00f00a906d60078b048367003c3ed41b1801e1f720d6c00f139106ae00788f8834f003c47041a5801e1efa0d1c00f1421067e0078a828337003c4364191801e2c220c4c00f1535060e0078a2a82f7003c4054173801e21220b8c00f10cd05be007883882d7003c4134169801e21aa0b0c00f10e1055e00789aa82ab003c5894153801e27c20a8c00f1201053e00788c2828b003c523413f801e27b209dc00f11f904660078b0e821b003c48b410b801e23c2081c00f147503fe0078ace81e7003c4dd40f1801e1052076ccd501e63462073d1410e961c3435c84ed06fa45ec3988563258d011640f8045106903662d7879280370df41ad83590036486a065c5b1038241947568eab108a1b8c431852902a9031606a8156814f21140228990812b17dc2fc85590ab612ec54a826e80f3122424a846f0289017e278885a80a70c74176879b231d013e02780e6804b06d40d58024809310c4017c413001f49cc004800e803705d45249392801f003c93987ec801f18cc00d87e300f2003c2d6804904fe20b4017404980a63b7c3fb800f00f216b440080ed0ff9006e00d87f90092069415085048093003c3fe8079009220042d680ed0fed014e00d87f88093006c8b0840d0ff100be31987f68037014c00d804909f201e47fc85a5001e16b431987f700be4cac0278f250fc64c543ac87550dfe3bb4017937d1f3e210202fc079001e3fe431987f7009200443f685a50b5a09fc41687e326be12243fe87011005014e02493790037012427c832d0532006a017c32d106220ac01790ac80933fe42d2804910b613cc22b884500f200443f68589001e16b431987f706360e9414c850704121a0c7dc937703361f8a024c079001e1ff428793b4801f0bd4406861d001e03fc8b0400f8092003c0a284ff06bd003e00780490c66263a007c00f009349cc0048052801f003c8f8835e801f266c4f789bd2772203406f835f00220a5c3048b6309d6115c03c85eb074a39f41d689ad06463f3c44d8513032e4a0c190831f012a272c00786510b8614ac1d58048801f1e341d284eb092a163400789e900be093c23d8d57098a457c0c18b4a812b1cf45964079812a45240048078812b4ee404a80a70c66206a053c633012a4ee40fc40959d9203149dc80cb014e025442340cb90ba02561408094814f4ee40538095a4e60252053d3b905020d3c4124079a7722022013c1a71001003e1d2858f00be037c4f4823f0e6a1b1493c834b0765002e2d58f28800b00140058041054e009c10b8001000a002c0208111002a0a4c0008005001601040a48115001e104a013c001000a002c0208115001e0a8c01180090159003e13e8e528017002c0028015057a003c12e8023208a49cc57d80270476029c095402782a605ca007c1491a3a002c1bc825c801700040058113001d002e000800b022a003a005c5bd000a008c0a480150082096c00480dd07fa04ac0658d6518623694178822b1a2900160058113021205240a382b90586000414c8079002a04ac002802680f3005415c800b022605240a3829902d2005400987e30826384c0e88cca804f00542098b6d242e05c2005c299002a0b0c00081470292200415c934b00260ee409b8b4f1a7237b406c818f001620343af880b0b2204ea005c0c9029d0006085810d002a05440f380790206)) (q (ReplayFast.packedGroup 6 0x7fc031804f056e008c155829d002a07cc0da8025024602d400680691a8232a47238cf2804b0adc01182ab036a08140ff8063009e0a7400a81f300f201a45de8d231a82019c03586bd00fe31a40128da080d30894489810d120e242c439850f032e01a203ccd6700e3089406e406b9a4605346a0400d99d634fc0068d6680d3062c06982530d0e19b40b190f30aea0f740ec40679ace348c6548d6f1a81018e00482b7002a018c04f81af056e0aec122857f040a00ee15582e70075018e15b82bb002a444406781af04860022027c2b700460aec00a8d77009e01a407791111a95013e15d804f024237b2027c2bb00c6013c69440638576352c15180151aee031c0318129197201c409e86630ca603846b14063857637b2027c1271bd900ee01d804f02f6005402a802f0076013c0bd80150092018c55c92ab01d1018e00a843102f6474488880b103960aec097822080ab01ac721809319a5013e0278023050a2034403825109da07fc3f193150eaa189c099404f80760e2c0f9804f13de2914276914103fe1d2c444870d0a2614fc029c489092a4b2a027c03b13120e2c0f9850f221201e44c54049819e444404f403b91422d240e582bb0d15002e06a8fa30856002c01d82a9012e00fc12d804880773e8c215800b007616e484180498012213a01dc5b9210610ac7d490971ea600ec0be8009009e044c095403b81aa16e47d48f5303e6420c005842b0c3214bc28584cb08da0394024803b033e29f453d8593256d01260d388db10fa4adc46c403b921a06b4016c59701cd002e00e803b05da00b42dc8fa91ea605f404886190a5e0354841890900a6008c00580490475014e30c852f02ae0a1c3fd4049a12e16e430c852f0226007401d82ed005a10ac84189090092013e0b582ce8093055c06a811f0016008c86d828312f900ee01685b91f523d4c0be8049003a028c04890970076013c7058db703ae331408f8c3d022604946aa8c811b021af4698404f8b723ea47a9817d00920074048842b0c3214bc8f58301060e3064527848b134500ee01d8489091602040a54049805a00740518091085616e430c852f1f523e8c7a9817d00920f8c7088db903ae269c66382ed23d63872024cfa3136d00b606a842b012e00fc2dc8fa90bba007406a8f5302fa0c140f4401d803a0c4c016403f8082002c168402d885600742dc86190a5e3d4c7d182a9151e04641f086a912d6165c560817f19da074c580401d803a024421585b91f52425c7a985ed005a00fc009817d0476044c16885d90092026c0e680ca8093176404d817d030100fe0518311002a0122016c0810bce16e42ef801d1ea61dfc0518091085618647d490971f4605f4016804f002608ec07b8c3d0b72177c00885e70012019c0929007007e06649bf404f802215cc26d8f5301aa005400580fb130e013c3e68053016e0142027c0d50016008c2b984db01f60054297804f0386121c07e8052809f013c031831504be2f2c080401d8146024421585b90c3214bc7d490971ea60c0c8f582ff003a05e411d801500aa1f32051c0d5066d024621585b90c3214bc7d48f5301aa028c154809111ce22ec11884890916020447240918856028c15485b91f523d4c04880c900761224245808102160d8c46540c983560d8c466403b86fa061c01d8724812316e47d48091111210ac05186190a5e3d4c45e80c9067221da065cfe11c1503262db814f041248842cb808e812306340048090814716e430c852f1f523e8c7a988f5117e04ec4768eaf046216848174085800a0502041c0c90106028c346821f044e063c05b8cf68107020c045808501623372005c20503c2002c0b4828b13d616b40a381ff052a032c3f14169801e002c0a3827f100205ac287842902d213b48ee8ef5106d05a60cd816f1cfa05ca005c1e102d2143c16081f304fe079c276800b001203742cb91830b56078c5ee400b89da07cc13f85f9055e1d0c2448e3b00161aa20f3c29503cd07a60178d9e83cf00240bd416983c20a2c403816904fe02544c44169828e05a20f0c1e1052a0d7a0f2c4ed052a00240b041e387fa0d120f0c69b02d70a2c0a381408157001404b405b8546005402d81091ce1025e04b8141054605ac0554097833a1004004809703c205ac00482950081076e3a981da83c305ac15c8313048d05ae0a4830f000a05ac20041db8476222a0b5c1db057a00540e882c31b6605041858795232e007c00c81e101e201845f4816a83c30c94017913882d7208c4c9816b10522cc44c841db8802019e0e882c300ce05020e8c25b0011063612d8289008104be20f812e82e33bb43138f0d1d59025606f93e51d7a0252024c0490f9905b61df81418ffe03860708053101903860bd93d70ff9032e3fb87ed028220b2060c55720e1014e3fb816d085a0ed402985b90cfe1f8c15592611ea6142c065883510c6030475780e10fd9032e1dc83390fda0824141859724420dac41985b7011d014e15583b5085a0ee406a880100a627ac41a83e70195014e0b680d510023d4c21687f709da31e40b8883710ca0df422c8053071e0984474417182da13b406a88011ea610b42c585b107ce06342fa87490dfa1734248883306c6210a0b6c42d02de0aac06a88011ea605c40b6816906fa1adc1f1817282db10b40b782ab1ea605c4176851701aa) (ReplayFast.packedGroup 6 0x1fc154804b003601fc5b1803b035a07040ab401b807601fc15480030036012c5b18143004e267c0ae84710e9a18a43a18f150e921b4407585b11d763b8c7fd8499005210d2013c4710e9a18a43a18f150e921b443cf8a6d01d616c41d38ebb0782126421a8029086d006e01d858b09da01fc18e8511010a071c9d08b6303be01cc1be80811cfa05c43d48471004e45ec1f786b50e3a1d0c03e85671e2a3a140ad801b20f502161548003010a2d8c025c04b01a902162c581df01ce39f4463404b8862109401c804b067901fe01d938d1f92064c5b1807f010a162c73e81bf01ce2332042c99d03ba269203fcb6301e639f40ab403b8d3600ea039c4ed02e20df49ca403b8f5e10b403984ed0006271c0b6803b063a14445ae817106fa1ad40f883588077271c1d384ed1522283c22c85b712ce29cc2768595013a3fec03f82ad0076023a039c00300e64e340428039033502162168189271a271c0e480fe80e7064c4e981550a1a10b40c4808509d606440448fc9011603fc0a8837d063a06c40d98f9f22f20fac3728f150d721c34376835b096a10e403980570c7d022e001848908de00b2044c37d02aa271c0dc86b6810b10b40c4815500060d1c04281510a620acc7e48195138d02160aa850d08b2065c4dc80fe80f316b44c7404b854a021200cd3d500120062012c6d9106d0066001803f0546009400c403f852a0a2c016403380e201e403480bc805b002406e81410fee022413f869b006610a420f8801007e00b4025817b0b2e13b4335855f05b1012e13f87670ed205840f2883b0b2e03d4288837d02364f1438e853d0a8201f4062402d841202640b0802d107500fe0a0869b04fe0232019c0090282021401f83fd003e012c18183d7005e00ca025c801005e362201fc0090282022404280dd04fe1a6c046808b0fc64dac153804b007e0fe41cc8268807f097401f408d81161f8c9b580750ff602343a18e3b101a1aac404408da0e605ea045c7f7038e0bec7278f4f0e9e022c03a87f710124ccc406408b989205ea044c023001202b2043c17d09c50206276817502e21c7203fc59522d64094876400b84aa002a03ac075001501ee1a4800a80f30e7c005406580ca002a03bc2d7001501c6102800a80df01bc005406da62e002a035d3d1001501a66d9800a803b00740054067a73e002a031c2dd0015017e1a8800a80b70b6c00540598e06002a027c371001501367a0800a808b3e1c00540438a46002a01ec4fb001500d61cd800a8057153c0054003822e19fc001905901c5009e0b88f128007071c82c82a501660a2c7a98e7102b2002405c828b00050096145805a803f107c054401d89f60bba00cc019059d002e4db801d138a007c01282ab001627ac09f8f4708620eb47ee86ef086a01fc39a842d271a009c10f89a70f061e044f1833b0b5e036406681c5041d009e012938d003e0aac00589eb027e3f7439a8431075a10b44d389e312260cec22c85af01b2088c09c401d803a009c015821f00120094155800b13d602ec00f402b803a007c1f183a3004a0aac00589eb027e165406085f3209612e43718e68803b009415585b10b6e00744f54027803e0f8c1d1813f0b2a00ac01a90ed007a1b3c37783c1086e009c875403d8c4e030439340358d861b1c31b8749018100ae00f83e3074604fc2ca8207005600d401d90ed0d861b1c35f86f10782398c063808d00fe46ba01dc3e321d60224771861f0da201fc8a6403587c610dc86486f121d6030a015c13f003e1654004802b21da009c05290d9209a1bc413f86fd02a6396c4f5402b827e1b0c3638f150e923d5a013c01f07c60e8c09f859521da4b0407c87ce804b009409f802727aa26241428806804f00244034025900e27bc004813f21721d0c78a8095215e2c644c4400d801a0b4a00fc01f100d00860a481a10281007e4e88009077e4f54004909f13d6064c09f89ef115e269c4c482850d46037c44a804d0e5a2652001c00300320354017800300421e5400f9197004a0c9401381eb0b0a413a013c0030042465c3ca8025064a007c1729138804b006421681ff040a011400180d50742009c60a8e0d010e09643f1851f014e26e40ea8ed480430064001934b028100660ff80150042068401787e30042000c70982fb0006384c8cb801f02ee00646de81d71996326c03640218ffa1ffc0bd93d7101900360018040800f00440e74003801a000c604806305560aec14e81f30546049c1028141006a001c0b3880702f6017c40682510d4e122406b82f90909001e15b8063054602b40114003807600340d781ff002a013c0d48063004a057c0018c67194a008402180590c76195c05f80071b1e0c4c1839006800f00ac6024003805606bc6b486630ca6001c5b4800300d206143344025801a06bc033803d00ee009201ec00d035e0054033807b007a047401d804f03520aec69f8d8301161a3418783111fd9019e08e803b001a06bc031804f002a019c6338d3f011647547b48b6880cf019c0a68c5c80d348dc63640679ad2001e3328f6f0cc6194c02c800716d100ee00681af002a013c0d480631a42315403b813d0cca3dbc02c912b0086346c08e8c98801b0a8c00640258252323a006c00d040a04846d3803b00490036102800d00770adc15d82450afe00ea012c04f056e01c4011400d840a))) (q (q (ReplayFast.packedGroup 4 0x2c001c003037a000c0a48003045a10c401c800707f20172003c007000611440ce844a800f000c0de8007061e0cf2004c0370259001e0a48003828e0024003803b0046002421680070012000c5b1801300220df400681370d360b8c00740118012000c003801080270a1400980070012000c5b184710e9a18a4006813700522812009c00716c611c43a68629001a04dc1be8438801f1b7c0c14009801a001c004800f028e042408a810f0226008c83e8b63004e004c00280ab0082093c00c80470082093c018907d15f604c40db81bb1aa638440128d2f03ea07dc06d83ef07ce06947ec40198032011e57d8056804f00540064025820617040a2401988e2162c36c82850e92014c03c91068023009c0d1400d805e00640a38054800f00fc00381d10019001e0e88011004a474400a8009022204541538007010d00960e880408023002412d800d001200440118025021200bc9128e5b0afe15ec05081fa804b00bc01180090b8a096c00a800101a2020c076402180a200bc3e6401f806a002a00dc17b003e006c00c807504a240c43fe401f8036203400f80590281007e001880c8037012c00d801f100200bc023401b8032006c0108429001d006e00d880d02f613b477a802480371fdc0bd8f210035012e00c814080530eb421b40278006) (ReplayFast.packedGroup 3 0x1600180710002443c01f800700d90006001800100660524000c0050006001c038803f00d6002c03280f10001002e0018005006a019c003800b00b600bc0098e308017135c001807a800b001401f80e8800f000c26d807a800b001400380af000e00142238009800600ca003c02f000b001c004800d002a0014718800b085e005400185ed0086003c03184d30039002e001804d0015000600091ff00c204d401f89b1002e0af40bb8292801b0524004c00d037a474400440079a0a05240038e310006017c0088013800a10ba008c003007a003e0018043002a007c01540079a0a00140038037233604d415c8cd8800f)) (q (ReplayFast.packedGroup 1 0x6002800101260122001c003000a00b403b8b6300e201a40104005800204140018109000a013c01e802d020e01c4022803f02ca05dc01a806f03b5) (ReplayFast.packedGroup 0 0xd822d007e001400080090005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25947 : (runProg 6 (evenMask 217) (s25947,get4 s25947 0) p25947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h64 h78 h79 h86 h91 h96 h100 h106 h109 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s25947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1212 86),Z5530,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6598 u64 64) u128 128),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3205 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z5204,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1506,Z5722,Z1506,Z1506⟩,⟨Z2659,(R (R Z6868 u64 64) u128 128),Z2659,Z2659⟩,Z3550⟩,⟨⟨(R Z678 u46 46),Z5310,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z5853,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u117 Z2785 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3782⟩,⟨⟨(R u4 Z973 4),(R (R Z5422 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2040,Z6234,Z2040,Z2040⟩,⟨(R u121 Z2942 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4353 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4842 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1290,(R Z5550 u106 106),Z1290,Z1290⟩,⟨Z2435,(R Z6677 u47 47),Z2435,Z2435⟩,⟨Z3317,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z5225 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1581 96),(R Z5754 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2693,Z6934,Z2693,Z2693⟩,Z3641⟩,⟨⟨(R u79 Z747 79),Z5331,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5958,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2833 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3829⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5457 u27 27) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2080 u72 72),Z6330,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u121 Z2974 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4537⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R (R Z4862 u78 78) u106 106),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1330,Z5583,Z1330,Z1330⟩,⟨Z2487,(R Z6728 u47 47),Z2487,Z2487⟩,Z3384⟩,⟨⟨(R u79 Z532 79),Z5265,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1643 96),(R Z5779 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2729 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5370,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨(R Z2883 u64 64),(R (R Z7319 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3868⟩,⟨⟨(R u86 Z1126 86),(R (R Z5475 u27 27) u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2212 u47 47),Z6406,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7632 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4615⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u72 72) u78 78),(R Z4893 u78 78),(R (R (R Z276 u66 66) u72 72) u78 78),(R (R (R Z276 u66 66) u72 72) u78 78)⟩,⟨Z1455,Z5679,Z1455,Z1455⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6783,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3458⟩,⟨⟨(R u45 Z619 45),Z5283,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R Z1735 u36 36),Z5808,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u117 Z2749 117),Z7068,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3735⟩,⟨⟨Z888,Z5389,Z888,Z888⟩,⟨Z2008,(R Z6153 u46 46),Z2008,Z2008⟩,⟨(R u57 Z2922 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩,⟨⟨Z1161,(R (R Z5498 u27 27) u91 91),Z1161,Z1161⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨(R Z3100 u128 128),(R Z7693 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1242 57),Z5535,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6634,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3209,(R (R Z7768 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5208 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1527 96),Z5735,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2666,(R (R Z6877 u64 64) u128 128),Z2666,Z2666⟩,Z3583⟩,⟨⟨(R u79 Z735 79),(R (R Z5316 u27 27) u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z5860,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7141 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3789⟩,⟨⟨(R u4 Z982 4),(R (R Z5427 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u36 36),Z6270,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2946,(R (R Z7483 u46 46) u47 47),Z2946,Z2946⟩,(R (R Z4363 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4848 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1302,Z5556,Z1302,Z1302⟩,⟨(R u79 Z2445 79),(R (R Z6690 u46 46) u47 47),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3337,(R (R Z7843 u46 46) u47 47),Z3337,Z3337⟩⟩,⟨⟨Z461,Z5233,Z461,Z461⟩,⟨(R u96 Z1588 96),(R Z5758 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u100 Z2700 100),(R (R Z6958 u64 64) u128 128),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),Z5337,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u117 Z1909 117),Z5974,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3837⟩,⟨⟨(R u117 Z1069 117),(R (R Z5461 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z7574 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z4866 u78 78) u106 106),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1338,(R Z5653 u106 106),Z1338,Z1338⟩,⟨Z2495,Z6734,Z2495,Z2495⟩,Z3412⟩,⟨⟨(R u4 Z554 4),(R Z5270 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1653 96),(R Z5783 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7031 u46 46) u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3713⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5375 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1970,(R (R Z6098 u64 64) u128 128),Z1970,Z1970⟩,⟨(R Z2906 u128 128),(R Z7349 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3876⟩,⟨⟨Z1130,(R (R Z5479 u27 27) u91 91),Z1130,Z1130⟩,⟨Z2221,Z6426,Z2221,Z2221⟩,⟨Z3062,(R (R Z7651 u64 64) u128 128),Z3062,Z3062⟩,Z4679⟩⟩,⟨⟨⟨(R u79 Z322 79),(R Z4898 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1469 u61 61),Z5706,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2585,(R (R Z6805 u64 64) u128 128),Z2585,Z2585⟩,Z3472⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5294,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5812,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2753,(R Z7079 u47 47),Z2753,Z2753⟩,Z3741⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z5407,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z2013,Z6170,Z2013,Z2013⟩,⟨(R (R u57 Z2929 57) u61 61),Z7412,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4047 u78 78)⟩,⟨⟨Z1177,(R (R Z5502 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2254,Z6526,Z2254,Z2254⟩,⟨(R Z3104 u128 128),(R (R Z7727 u46 46) u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R Z4781 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4816 u78 78) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1254 57),Z5540,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6650 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7790 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5215 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1533,Z5744,Z1533,Z1533⟩,⟨Z2671,(R Z6897 u46 46),Z2671,Z2671⟩,Z3591⟩,⟨⟨(R u79 Z739 79),(R (R Z5322 u27 27) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z5865,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2809 53),(R Z7163 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3803⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2058,(R (R Z6290 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u57 Z2950 57),Z7506,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4379⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4853 u78 78),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1316,Z5568,Z1316,Z1316⟩,⟨Z2454,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2454,Z2454⟩,⟨Z3353,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106),Z5249,(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106)⟩,⟨(R u79 Z1595 79),(R Z5770 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u100 Z2709 100),(R Z6978 u46 46),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3677⟩,⟨⟨(R u79 Z755 79),Z5354,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1945 u46 46),Z6006,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2847 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3854⟩,⟨⟨(R u86 Z1116 86),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2157 u46 46),Z6378,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3002 57),(R (R Z7596 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4874 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1410,(R Z5665 u106 106),Z1410,Z1410⟩,⟨(R Z2504 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3420⟩,⟨⟨(R u4 Z561 4),(R Z5274 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5787 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u117 Z2740 117),Z7038,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩,⟨⟨(R u65 Z840 65),(R Z5380 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R Z2910 u128 128),(R Z7366 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3880⟩,⟨⟨Z1137,(R (R Z5490 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2233,Z6442,Z2233,Z2233⟩,⟨(R Z3075 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩,Z4707⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z4903 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1473 u61 61),(R Z5713 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2610,(R Z6826 u47 47),Z2610,Z2610⟩,Z3498⟩,⟨⟨Z657,Z5301,Z657,Z657⟩,⟨(R Z1788 u36 36),Z5816,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u53 Z2758 53),(R Z7091 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3760⟩,⟨⟨Z940,Z5413,Z940,Z940⟩,⟨Z2027,Z6190,Z2027,Z2027⟩,⟨(R u121 Z2933 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4309⟩,⟨⟨Z1181,(R (R Z5506 u27 27) u91 91),Z1181,Z1181⟩,⟨(R Z2264 u36 36),Z6549,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3158,(R Z7738 u47 47),Z3158,Z3158⟩,(R Z4793 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4822 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1271 121),(R Z5545 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6662 u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3259 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5220 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5749,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2684,(R (R Z6916 u64 64) u128 128),Z2684,Z2684⟩,Z3596⟩,⟨⟨(R u79 Z743 79),(R (R Z5326 u27 27) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u53 Z1874 53),Z5869,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R Z7184 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3823⟩,⟨⟨(R u53 Z1043 53),(R (R Z5452 u27 27) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u100 Z2067 100),Z6306,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2954 57),Z7525,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4469⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4857 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1326,Z5574,Z1326,Z1326⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6710 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3373⟩,⟨⟨Z493,Z5259,Z493,Z493⟩,⟨(R u96 Z1635 96),(R Z5774 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u53 Z2724 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3684⟩,⟨⟨Z771,(R Z5363 u106 106),Z771,Z771⟩,⟨(R Z1950 u46 46),(R (R Z6026 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2871,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2871,Z2871⟩,Z3861⟩,⟨⟨(R u86 Z1122 86),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R Z249 u22 22),(R Z4889 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1420 u32 32),(R Z5670 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6769,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3427⟩,⟨⟨Z599,Z5279,Z599,Z599⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨(R u117 Z2744 117),Z7053,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3726⟩,⟨⟨(R u65 Z851 65),Z5385,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1998 u47 47),Z6130,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3884⟩,⟨⟨Z1151,(R (R Z5494 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2238,(R Z6482 u47 47),Z2238,Z2238⟩,⟨Z3093,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3093,Z3093⟩,Z4719⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z5198 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1497,Z5718,Z1497,Z1497⟩,⟨Z2634,(R Z6844 u46 46),Z2634,Z2634⟩,Z3505⟩,⟨⟨Z664,Z5305,Z664,Z664⟩,⟨(R u100 Z1799 100),Z5849,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2781 117),(R Z7115 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3775⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5417,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2032,(R Z6218 u46 46),Z2032,Z2032⟩,⟨(R u121 Z2937 121),(R Z7449 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R (R Z4329 u27 27) u91 91) u106 106)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),Z5523,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u100 Z2273 100),(R (R Z6566 u64 64) u128 128),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7755 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,(R (R (R Z4801 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1217 96),Z5531,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6606,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3206 u128 128),(R Z7764 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z387,Z5205,Z387,Z387⟩,⟨Z1507,Z5723,Z1507,Z1507⟩,⟨Z2660,(R Z6870 u46 46),Z2660,Z2660⟩,Z3553⟩,⟨⟨(R u79 Z732 79),Z5311,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z5856,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7131,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3784⟩,⟨⟨(R u4 Z976 4),(R (R Z5424 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2044,Z6250,Z2044,Z2044⟩,⟨(R u121 Z2943 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4355 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4845 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1291,Z5552,Z1291,Z1291⟩,⟨(R u79 Z2436 79),(R Z6678 u47 47),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3319,(R (R Z7837 u46 46) u47 47),Z3319,Z3319⟩⟩,⟨⟨Z436,Z5226,Z436,Z436⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5755 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2694,(R Z6942 u46 46),Z2694,Z2694⟩,Z3642⟩,⟨⟨(R u79 Z748 79),Z5333,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u117 Z1900 117),Z5962,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2834 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3830⟩,⟨⟨(R u117 Z1062 117),(R (R Z5458 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2086 57),(R Z6334 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2976 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4541⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4863 u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1335,Z5584,Z1335,Z1335⟩,⟨Z2489,(R (R Z6730 u64 64) u128 128),Z2489,Z2489⟩,Z3385⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z5266,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨(R u96 Z1644 96),(R Z5780 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2731 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3707⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5371,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1965,Z6078,Z1965,Z1965⟩,⟨(R Z2884 u64 64),(R Z7339 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3873⟩,⟨⟨(R u86 Z1127 86),(R (R Z5476 u27 27) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2213,Z6410,Z2213,Z2213⟩,⟨(R u121 Z3039 121),(R Z7640 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4617⟩⟩,⟨⟨⟨Z281,(R Z4894 u78 78),Z281,Z281⟩,⟨Z1459,Z5689,Z1459,Z1459⟩,⟨Z2576,(R Z6789 u46 46),Z2576,Z2576⟩,Z3469⟩,⟨⟨(R Z620 u15 15),Z5284,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1736 u36 36),Z5809,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u117 Z2750 117),Z7071,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3737⟩,⟨⟨(R Z890 u22 22),Z5398,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z2010,(R Z6158 u47 47),Z2010,Z2010⟩,⟨(R u57 Z2926 57),Z7400,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨Z1162,(R (R Z5499 u27 27) u91 91),Z1162,Z1162⟩,⟨Z2243,Z6506,Z2243,Z2243⟩,⟨(R Z3101 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R (R (R Z4769 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1244 57),Z5536,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6638 u46 46),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3211,(R (R Z7781 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5211 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5736,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2667,(R (R Z6878 u46 46) u47 47),Z2667,Z2667⟩,Z3585⟩,⟨⟨(R u79 Z736 79),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5861,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2806,(R (R Z7144 u64 64) u128 128),Z2806,Z2806⟩,Z3799⟩,⟨⟨(R u4 Z984 4),(R (R Z5428 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2053 u36 36),Z6274,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2947 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4365 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4849 u78 78) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1305,Z5557,Z1305,Z1305⟩,⟨(R u79 Z2446 79),(R Z6694 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3341,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z462,Z5234,Z462,Z462⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5759 u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2703,(R Z6967 u46 46),Z2703,Z2703⟩,Z3651⟩,⟨⟨(R u79 Z752 79),Z5338,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),(R Z7253 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3839⟩,⟨⟨(R u86 Z1105 86),(R (R Z5462 u27 27) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z7575 u47 47),Z2999,Z2999⟩,(R Z4555 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4867 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1339,Z5654,Z1339,Z1339⟩,⟨(R Z2501 u128 128),Z6738,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3413⟩,⟨⟨(R u4 Z555 4),(R Z5271 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5784 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u117 Z2737 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3715⟩,⟨⟨Z811,(R Z5376 u106 106),Z811,Z811⟩,⟨Z1971,(R (R Z6100 u64 64) u128 128),Z1971,Z1971⟩,⟨(R Z2907 u128 128),(R (R Z7352 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3877⟩,⟨⟨Z1132,(R (R Z5480 u27 27) u91 91),Z1132,Z1132⟩,⟨Z2222,Z6430,Z2222,Z2222⟩,⟨Z3072,(R Z7656 u46 46),Z3072,Z3072⟩,Z4681⟩⟩,⟨⟨⟨(R u79 Z327 79),(R Z4899 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1470 u61 61),Z5707,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2602,(R Z6814 u46 46),Z2602,Z2602⟩,Z3488⟩,⟨⟨Z653,Z5297,Z653,Z653⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩,⟨⟨Z917,Z5408,Z917,Z917⟩,⟨Z2024,Z6174,Z2024,Z2024⟩,⟨(R u121 Z2930 121),(R Z7419 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4269⟩,⟨⟨Z1178,(R (R Z5503 u27 27) u91 91),Z1178,Z1178⟩,⟨Z2255,(R (R Z6530 u64 64) u128 128),Z2255,Z2255⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4782 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4817 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1256 u27 27),Z5541,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6654,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5216 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 Z1535 86),Z5746,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2673,(R Z6898 u47 47),Z2673,Z2673⟩,Z3593⟩,⟨⟨(R u79 Z740 79),(R (R Z5323 u27 27) u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5866,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2810 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3806⟩,⟨⟨(R u4 Z990 4),(R (R Z5445 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2059,Z6294,Z2059,Z2059⟩,⟨(R u57 Z2951 57),(R Z7509 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4381 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4854 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1317,Z5570,Z1317,Z1317⟩,⟨Z2472,(R Z6702 u47 47),Z2472,Z2472⟩,⟨Z3355,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z490 u66 66) u76 76) u106 106),Z5251,(R (R (R Z490 u66 66) u76 76) u106 106),(R (R (R Z490 u66 66) u76 76) u106 106)⟩,⟨(R u79 Z1599 79),(R Z5771 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2714 u84 84),(R Z6979 u47 47),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3680⟩,⟨⟨(R u79 Z756 79),Z5359,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1946 u46 46),Z6010,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2848 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3858⟩,⟨⟨(R u86 Z1117 86),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2159 u46 46),Z6382,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7601 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4573 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4885 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5667 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2505 u128 128),(R Z6760 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3422⟩,⟨⟨(R u4 Z563 4),(R Z5275 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5788 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u117 Z2741 117),Z7042,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3721⟩,⟨⟨(R u65 Z843 65),(R Z5381 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R Z2911 u128 128),(R (R Z7369 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3881⟩,⟨⟨Z1141,(R (R Z5491 u27 27) u91 91),Z1141,Z1141⟩,⟨Z2234,(R (R Z6446 u64 64) u128 128),Z2234,Z2234⟩,⟨(R Z3078 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩,Z4713⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5193 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1485,(R Z5714 u106 106),Z1485,Z1485⟩,⟨Z2611,(R (R Z6828 u64 64) u128 128),Z2611,Z2611⟩,Z3500⟩,⟨⟨Z658,Z5302,Z658,Z658⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u53 Z2759 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3761⟩,⟨⟨(R Z941 u27 27),Z5414,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2028,Z6206,Z2028,Z2028⟩,⟨(R u121 Z2934 121),Z7434,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4311⟩,⟨⟨Z1182,(R (R Z5507 u27 27) u91 91),Z1182,Z1182⟩,⟨(R Z2266 u36 36),Z6550,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7740 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,(R Z4795 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4823 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1279 121),(R Z5547 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2432,Z6666,Z2432,Z2432⟩,⟨(R Z3260 u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5221 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u86 Z1544 86),Z5750,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2690 u36 36),(R Z6928 u46 46),(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3613⟩,⟨⟨(R u79 Z744 79),Z5328,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5871,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2820 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3826⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5453 u27 27) u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u100 Z2068 100),Z6310,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2955 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4501⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4858 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1327,Z5575,Z1327,Z1327⟩,⟨Z2481,Z6716,Z2481,Z2481⟩,Z3375⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5261,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 Z1637 96),(R Z5775 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2725 53),(R Z6998 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3686⟩,⟨⟨Z773,Z5364,Z773,Z773⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨Z2878,Z7297,Z2878,Z2878⟩,Z3862⟩,⟨⟨(R u86 Z1123 86),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2191,(R (R Z6398 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z3027 121),(R (R Z7627 u46 46) u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩,Z4609⟩⟩,⟨⟨⟨Z250,(R Z4890 u78 78),Z250,Z250⟩,⟨(R u96 Z1433 96),(R Z5671 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6775 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3428⟩,⟨⟨Z605,Z5280,Z605,Z605⟩,⟨Z1720,Z5801,Z1720,Z1720⟩,⟨(R u117 Z2745 117),Z7058,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3727⟩,⟨⟨Z864,Z5386,Z864,Z864⟩,⟨(R Z2001 u47 47),Z6142,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3885⟩,⟨⟨Z1156,(R (R Z5495 u27 27) u91 91),Z1156,Z1156⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,⟨Z3094,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3094,Z3094⟩,Z4721⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5199,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1498,Z5719,Z1498,Z1498⟩,⟨Z2635,(R (R Z6847 u64 64) u128 128),Z2635,Z2635⟩,Z3536⟩,⟨⟨Z666,Z5306,Z666,Z666⟩,⟨Z1803,Z5850,Z1803,Z1803⟩,⟨(R u117 Z2782 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3776⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5419 u27 27) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2033,(R Z6222 u47 47),Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4335 u27 27) u91 91)⟩,⟨⟨(R Z1207 u32 32),Z5525,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2274,(R (R Z6568 u64 64) u128 128),Z2274,Z2274⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7758 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩,(R (R (R Z4802 u27 27) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5532 u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6626 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3207 u128 128),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z5206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1510,Z5724,Z1510,Z1510⟩,⟨Z2663,(R (R Z6873 u64 64) u128 128),Z2663,Z2663⟩,Z3566⟩,⟨⟨(R u79 Z733 79),Z5312,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z5858,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u117 Z2787 117),(R Z7133 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3786⟩,⟨⟨(R u4 Z978 4),(R (R Z5425 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2045,Z6254,Z2045,Z2045⟩,⟨(R u121 Z2944 121),(R Z7479 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4359 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4846 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1299,Z5553,Z1299,Z1299⟩,⟨(R u79 Z2437 79),Z6682,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3323,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z440,Z5231,Z440,Z440⟩,⟨(R u96 Z1583 96),(R Z5756 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2697,(R (R Z6945 u64 64) u128 128),Z2697,Z2697⟩,Z3644⟩,⟨⟨(R u79 Z749 79),Z5334,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 Z1903 117),Z5966,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2835 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3833⟩,⟨⟨(R u117 Z1064 117),(R (R Z5459 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6342,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2977 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4864 u78 78) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1336,Z5585,Z1336,Z1336⟩,⟨Z2491,Z6732,Z2491,Z2491⟩,Z3386⟩,⟨⟨(R u4 Z548 4),Z5267,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1646 96),(R Z5781 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2732 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3708⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5372,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨(R Z2885 u64 64),(R Z7340 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3874⟩,⟨⟨(R u86 Z1128 86),(R (R Z5477 u27 27) u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2215 u47 47),Z6418,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3052,(R (R Z7642 u64 64) u128 128),Z3052,Z3052⟩,Z4619⟩⟩,⟨⟨⟨(R Z302 u15 15),(R Z4895 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1461,Z5701,Z1461,Z1461⟩,⟨Z2581,(R Z6790 u47 47),Z2581,Z2581⟩,Z3470⟩,⟨⟨(R u79 Z637 79),Z5292,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u100 Z1739 100),Z5810,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u117 Z2751 117),Z7072,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩,⟨⟨(R u86 Z895 86),Z5401,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2011,Z6162,Z2011,Z2011⟩,⟨(R u57 Z2927 57),Z7401,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4039 u78 78)⟩,⟨⟨Z1163,(R (R Z5500 u27 27) u91 91),Z1163,Z1163⟩,⟨Z2245,Z6510,Z2245,Z2245⟩,⟨Z3102,(R (R Z7704 u64 64) u128 128),Z3102,Z3102⟩,(R (R Z4774 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1245 57),Z5538,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2388,(R Z6642 u47 47),Z2388,Z2388⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7783 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1530 96),Z5740,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2668,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2668,Z2668⟩,Z3586⟩,⟨⟨(R u79 Z737 79),(R (R Z5318 u27 27) u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z5862,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u53 Z2807 53),(R Z7159 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3800⟩,⟨⟨(R u4 Z986 4),(R (R Z5429 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2056 u36 36),(R Z6282 u47 47),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2948 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4367 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4850 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1311,Z5558,Z1311,Z1311⟩,⟨(R u79 Z2447 79),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3351,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z464,Z5247,Z464,Z464⟩,⟨(R u79 Z1593 79),(R Z5760 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u100 Z2704 100),(R Z6968 u47 47),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3671⟩,⟨⟨(R u79 Z753 79),Z5339,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3840⟩,⟨⟨(R u86 Z1108 86),(R (R Z5463 u27 27) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2138,Z6362,Z2138,Z2138⟩,⟨(R u57 Z3000 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4869 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1340,Z5660,Z1340,Z1340⟩,⟨Z2502,(R Z6744 u46 46),Z2502,Z2502⟩,Z3417⟩,⟨⟨(R u4 Z557 4),(R Z5272 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5785 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u117 Z2738 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3716⟩,⟨⟨(R u1 Z814 1),(R Z5378 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨Z2908,(R Z7358 u46 46),Z2908,Z2908⟩,Z3878⟩,⟨⟨Z1134,(R (R Z5488 u27 27) u91 91),Z1134,Z1134⟩,⟨Z2228,(R Z6434 u46 46),Z2228,Z2228⟩,⟨(R Z3073 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4703⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u72 72),(R Z4901 u78 78),(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨(R Z1471 u61 61),(R Z5708 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2607,(R (R Z6817 u64 64) u128 128),Z2607,Z2607⟩,Z3489⟩,⟨⟨Z654,Z5299,Z654,Z654⟩,⟨Z1782,Z5814,Z1782,Z1782⟩,⟨(R u53 Z2755 53),Z7087,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩,⟨⟨Z924,Z5410,Z924,Z924⟩,⟨Z2025,Z6178,Z2025,Z2025⟩,⟨(R u121 Z2931 121),Z7421,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4271⟩,⟨⟨Z1179,(R (R Z5504 u27 27) u91 91),Z1179,Z1179⟩,⟨Z2258,Z6542,Z2258,Z2258⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R (R Z4784 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4819 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1268 121),(R Z5542 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6657 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5218 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5747,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2677,(R (R Z6900 u64 64) u128 128),Z2677,Z2677⟩,Z3594⟩,⟨⟨(R u79 Z741 79),(R (R Z5324 u27 27) u91 91),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u100 Z1865 100),Z5867,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u53 Z2817 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3808⟩,⟨⟨Z1023,(R (R Z5450 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u100 Z2062 100),Z6298,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2952 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4405⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4855 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1322,Z5571,Z1322,Z1322⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z5257,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1633 96),(R Z5772 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u53 Z2721 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3682⟩,⟨⟨(R u79 Z757 79),Z5360,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1948 u46 46),(R Z6018 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2857,(R (R Z7287 u46 46) u47 47),Z2857,Z2857⟩,Z3859⟩,⟨⟨(R u86 Z1118 86),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2161 u46 46),(R Z6386 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7604 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4577 u106 106)⟩⟩,⟨⟨⟨Z225,(R Z4887 u78 78),Z225,Z225⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5668 u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2506 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3424⟩,⟨⟨(R u4 Z564 4),(R Z5276 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),Z5797,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),(R Z7049 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3722⟩,⟨⟨(R u65 Z845 65),Z5383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩,⟨⟨Z1143,(R (R Z5492 u27 27) u91 91),Z1143,Z1143⟩,⟨Z2236,Z6470,Z2236,Z2236⟩,⟨Z3087,(R (R Z7681 u64 64) u128 128),Z3087,Z3087⟩,Z4715⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5194,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1495,(R Z5715 u106 106),Z1495,Z1495⟩,⟨Z2613,(R Z6835 u46 46),Z2613,Z2613⟩,Z3501⟩,⟨⟨Z660,Z5303,Z660,Z660⟩,⟨(R u100 Z1793 100),Z5845,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u53 Z2761 53),(R Z7103 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩,⟨⟨Z956,Z5415,Z956,Z956⟩,⟨Z2029,Z6210,Z2029,Z2029⟩,⟨(R u121 Z2935 121),Z7442,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4313 u27 27) u91 91)⟩,⟨⟨Z1189,(R (R Z5508 u27 27) u91 91),Z1189,Z1189⟩,⟨(R Z2267 u36 36),(R Z6558 u47 47),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩,(R Z4796 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4825 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1280 121),(R Z5548 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2433,(R (R Z6670 u64 64) u128 128),Z2433,Z2433⟩,⟨(R Z3261 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z5223,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5751,Z1553,Z1553⟩,⟨(R Z2691 u36 36),(R Z6929 u47 47),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3620⟩,⟨⟨(R u79 Z745 79),Z5329,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5872,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2821 53),Z7191,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3827⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2070,Z6322,Z2070,Z2070⟩,⟨(R u57 Z2956 57),(R Z7542 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4507⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4859 u78 78) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1328,Z5576,Z1328,Z1328⟩,⟨Z2482,Z6719,Z2482,Z2482⟩,Z3380⟩,⟨⟨(R Z515 u15 15),Z5263,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1638 96),(R Z5776 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2726 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3691⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5366,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R Z2880 u64 64),(R Z7303 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3863⟩,⟨⟨(R u86 Z1124 86),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2198,(R (R Z6400 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z3028 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z4611⟩⟩,⟨⟨⟨(R Z254 u22 22),(R Z4891 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5676,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨(R u45 Z606 45),Z5281,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1729,Z5804,Z1729,Z1729⟩,⟨(R u117 Z2747 117),(R Z7064 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3729⟩,⟨⟨(R Z885 u22 22),Z5387,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2003 u47 47),Z6146,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),(R (R Z7392 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3886⟩,⟨⟨Z1158,(R (R Z5496 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2240,(R (R Z6490 u64 64) u128 128),Z2240,Z2240⟩,⟨Z3098,(R (R Z7687 u64 64) u128 128),Z3098,Z3098⟩,Z4723⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5202,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1499,Z5720,Z1499,Z1499⟩,⟨Z2639,(R Z6852 u46 46),Z2639,Z2639⟩,Z3545⟩,⟨⟨Z669,Z5308,Z669,Z669⟩,⟨Z1808,Z5851,Z1808,Z1808⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7122,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3778⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5420 u27 27) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z2038,Z6226,Z2038,Z2038⟩,⟨(R u121 Z2939 121),(R Z7457 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4345 u27 27) u91 91)⟩,⟨⟨(R (R Z1208 u22 22) u32 32),Z5528,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u100 Z2276 100),Z6578,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7759 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,Z5533,Z1235,Z1235⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6630,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3208 u128 128),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z5207,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1519,Z5734,Z1519,Z1519⟩,⟨Z2665,(R Z6874 u46 46),Z2665,Z2665⟩,Z3582⟩,⟨⟨(R u79 Z734 79),(R (R Z5313 u27 27) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5859,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7136 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3787⟩,⟨⟨(R u4 Z980 4),(R (R Z5426 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2050,Z6266,Z2050,Z2050⟩,⟨(R u121 Z2945 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4361 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4847 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1300,Z5555,Z1300,Z1300⟩,⟨Z2444,(R (R Z6686 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3331,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z459,Z5232,Z459,Z459⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5757 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u100 Z2698 100),(R Z6956 u47 47),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3647⟩,⟨⟨(R u79 Z750 79),Z5336,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u117 Z1907 117),Z5970,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2836 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3835⟩,⟨⟨(R u117 Z1067 117),(R (R Z5460 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z6346 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2979 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4547⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4865 u78 78) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1337,Z5586,Z1337,Z1337⟩,⟨Z2493,Z6733,Z2493,Z2493⟩,Z3390⟩,⟨⟨(R u4 Z551 4),(R Z5268 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1649 96),(R Z5782 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2735 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3710⟩,⟨⟨(R Z784 u32 32),(R Z5373 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1968,(R Z6086 u46 46),Z1968,Z1968⟩,⟨Z2895,(R (R Z7342 u64 64) u128 128),Z2895,Z2895⟩,Z3875⟩,⟨⟨Z1129,(R (R Z5478 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2219,Z6422,Z2219,Z2219⟩,⟨Z3060,(R Z7649 u47 47),Z3060,Z3060⟩,Z4665⟩⟩,⟨⟨⟨(R Z303 u15 15),(R Z4896 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1464,Z5703,Z1464,Z1464⟩,⟨Z2582,(R (R Z6792 u64 64) u128 128),Z2582,Z2582⟩,Z3471⟩,⟨⟨(R u79 Z639 79),Z5293,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u100 Z1750 100),Z5811,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2752 117),(R Z7078 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩,⟨⟨(R u86 Z908 86),Z5402,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2012,(R (R Z6166 u64 64) u128 128),Z2012,Z2012⟩,⟨(R u57 Z2928 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4045 u78 78)⟩,⟨⟨Z1176,(R (R Z5501 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨(R Z3103 u128 128),(R Z7719 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R Z4777 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4815 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1253 57),Z5539,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6646,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7786 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5213 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u86 Z1531 86),Z5743,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2670,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2670,Z2670⟩,Z3589⟩,⟨⟨(R u79 Z738 79),(R (R Z5320 u27 27) u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z5864,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u53 Z2808 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3801⟩,⟨⟨(R u4 Z987 4),(R (R Z5430 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u100 Z2057 100),Z6286,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2949 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4377⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4852 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1313,Z5566,Z1313,Z1313⟩,⟨(R Z2448 u109 109),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3352,(R (R Z7848 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),(R Z5248 u106 106),(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨Z1594,(R Z5769 u106 106),Z1594,Z1594⟩,⟨(R u100 Z2706 100),(R (R Z6970 u64 64) u128 128),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3675⟩,⟨⟨(R u79 Z754 79),Z5352,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3841⟩,⟨⟨(R u86 Z1114 86),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2151,Z6370,Z2151,Z2151⟩,⟨(R u57 Z3001 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4565 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4872 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1394,(R Z5663 u106 106),Z1394,Z1394⟩,⟨(R Z2503 u128 128),(R Z6745 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3418⟩,⟨⟨(R u4 Z560 4),(R Z5273 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5786 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u117 Z2739 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3718⟩,⟨⟨(R u1 Z819 1),(R Z5379 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R Z2909 u128 128),(R (R Z7361 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3879⟩,⟨⟨Z1135,(R (R Z5489 u27 27) u91 91),Z1135,Z1135⟩,⟨Z2232,(R Z6438 u47 47),Z2232,Z2232⟩,⟨(R Z3074 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4705⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z4902 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1472 u61 61),(R Z5710 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2608,(R Z6825 u46 46),Z2608,Z2608⟩,Z3493⟩,⟨⟨Z655,Z5300,Z655,Z655⟩,⟨(R Z1787 u36 36),Z5815,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u53 Z2756 53),Z7089,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3759⟩,⟨⟨(R Z938 u27 27),Z5411,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2026,Z6182,Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R Z7430 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4273 u106 106)⟩,⟨⟨Z1180,(R (R Z5505 u27 27) u91 91),Z1180,Z1180⟩,⟨Z2261,Z6546,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7735,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4792 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4820 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1270 121),(R Z5544 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6658 u46 46),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3258 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5219 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1539 96),Z5748,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2681,Z6902,Z2681,Z2681⟩,Z3595⟩,⟨⟨(R u79 Z742 79),(R (R Z5325 u27 27) u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3809⟩,⟨⟨(R u53 Z1038 53),(R (R Z5451 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2064,Z6302,Z2064,Z2064⟩,⟨(R u57 Z2953 57),Z7516,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4413⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4856 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1325,Z5572,Z1325,Z1325⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3359⟩,⟨⟨(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106),(R Z5258 u106 106),(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106)⟩,⟨(R u96 Z1634 96),(R Z5773 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u53 Z2722 53),(R Z6989 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3683⟩,⟨⟨Z758,Z5362,Z758,Z758⟩,⟨(R Z1949 u46 46),Z6022,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2859,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2859,Z2859⟩,Z3860⟩,⟨⟨(R u86 Z1119 86),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2162 u46 46),(R Z6390 u47 47),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3013 57),(R (R Z7617 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4579 u106 106)⟩⟩,⟨⟨⟨Z228,(R Z4888 u78 78),Z228,Z228⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5669 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6764,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3425⟩,⟨⟨(R u4 Z566 4),Z5278,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1706,Z5798,Z1706,Z1706⟩,⟨(R u117 Z2743 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3725⟩,⟨⟨(R u65 Z849 65),Z5384,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1984,Z6126,Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z7384 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩,⟨⟨Z1146,(R (R Z5493 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2237,(R Z6478 u46 46),Z2237,Z2237⟩,⟨Z3088,(R (R Z7682 u46 46) u47 47),Z3088,Z3088⟩,Z4717⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5197,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1496,(R Z5716 u106 106),Z1496,Z1496⟩,⟨Z2623,(R (R Z6838 u64 64) u128 128),Z2623,Z2623⟩,Z3503⟩,⟨⟨Z663,Z5304,Z663,Z663⟩,⟨(R u100 Z1796 100),Z5848,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u117 Z2780 117),(R Z7114 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3763⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5416,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4315 u27 27) u91 91)⟩,⟨⟨Z1192,Z5521,Z1192,Z1192⟩,⟨(R Z2268 u36 36),Z6562,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7753 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,(R (R (R Z4799 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4838 u78 78),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1288,(R Z5549 u106 106),Z1288,Z1288⟩,⟨(R u79 Z2434 79),(R Z6674 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3263,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z430 65),Z5224,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1568,Z5752,Z1568,Z1568⟩,⟨(R Z2692 u36 36),(R (R Z6931 u64 64) u128 128),(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3633⟩,⟨⟨(R u79 Z746 79),(R Z5330 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5954,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2822 53),(R Z7198 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3828⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5455 u27 27) u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u100 Z2073 100),Z6326,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2973 121),(R Z7553 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4513 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4861 u78 78) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1329,Z5582,Z1329,Z1329⟩,⟨Z2484,(R Z6727 u46 46),Z2484,Z2484⟩,Z3382⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5264,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 Z1640 96),(R Z5778 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2728 53),(R Z7005 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3692⟩,⟨⟨(R Z780 u15 15),Z5369,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1961,Z6054,Z1961,Z1961⟩,⟨(R Z2881 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3866⟩,⟨⟨(R u86 Z1125 86),(R (R Z5474 u27 27) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2210 u47 47),Z6402,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4613⟩⟩,⟨⟨⟨(R u86 Z264 86),(R Z4892 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1450,Z5677,Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6781,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3446⟩,⟨⟨(R u45 Z609 45),Z5282,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R Z1734 u36 36),Z5806,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u117 Z2748 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3733⟩,⟨⟨(R Z887 u22 22),Z5388,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2007,Z6150,Z2007,Z2007⟩,⟨(R u57 Z2921 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z3989 u27 27) u78 78) u91 91)⟩,⟨⟨Z1160,(R (R Z5497 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2241,(R (R Z6492 u64 64) u128 128),Z2241,Z2241⟩,⟨(R Z3099 u128 128),Z7691,(R Z3099 u128 128),(R Z3099 u128 128)⟩,Z4725⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5203,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨Z2649,(R (R Z6855 u64 64) u128 128),Z2649,Z2649⟩,Z3547⟩,⟨⟨(R Z675 u46 46),Z5309,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1817 u67 67),Z5852,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2784 117),(R Z7124 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3780⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R (R Z5421 u27 27) u91 91) u106 106),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z2039,(R (R Z6230 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u121 Z2941 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4349 u27 27) u91 91)⟩,⟨⟨(R u96 (R u86 Z1210 86) 96),Z5529,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u100 Z2285 100),(R Z6588 u46 46),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3201,(R Z7760 u47 47),Z3201,Z3201⟩,(R (R (R Z4804 u27 27) u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25947 ok25947)
