import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s16798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144037459110920244) (lf 90117) (lf 90117)) (node (lf 34637770711055) (lf 118756651761676) (lf 34637770711055) (lf 34637770711055)) (lf 123160135155916) (lf 3260711)) (node (node (lf 10403029131) (lf 1035945568885194836) (lf 10403029131) (lf 10403029131)) (node (lf 17047216302) (lf 14765162516) (lf 17047216302) (lf 17047216302)) (lf 1108016365720846502) (lf 139646903238700)) (node (node (lf 10256777027746147745798) (lf 1022408384944848918) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1679437) (lf 990893084097576996) (lf 1679437) (lf 1679437)) (lf 16175194287) (lf 11677630510)) (node (node (lf 15100813457) (lf 124807321288766) (lf 15100813457) (lf 15100813457)) (node (lf 48384216547396) (lf 122059750096976) (lf 48384216547396) (lf 48384216547396)) (lf 136905708437720) (lf 126458467762266))) (node (node (node (lf 1597587) (lf 131948912214070) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795094032) (lf 738668411193950222) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 53332690018385) (lf 3342663)) (node (node (lf 1171471) (lf 1117024657037197396) (lf 1171471) (lf 1171471)) (node (lf 14161600707) (lf 7674701301061115166742) (lf 14161600707) (lf 14161600707)) (lf 893027) (lf 5637619717)) (node (node (lf 5972959257) (lf 1022408385615937568) (lf 5972959257) (lf 5972959257)) (node (lf 8707854109071898132620) (lf 7674701309857208188966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507124990128) (lf 15435874356)) (node (node (lf 88255274414891845003001860) (lf 15235416144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119311441649815) (lf 140203773386943) (lf 139654083887216))) (node (node (node (lf 1237127) (lf 1080976068271767610) (lf 1237127) (lf 1237127)) (node (lf 31339772796967) (lf 114358739402766) (lf 31339772796967) (lf 31339772796967)) (lf 1013431976714764496) (lf 9060139013)) (node (node (lf 10805715087) (lf 9372063007504822370404) (lf 10805715087) (lf 10805715087)) (node (lf 12027736542807803314182) (lf 10335617050) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1958091) (lf 1026938369496236039)) (node (node (lf 14698111115) (lf 1022418281489170468) (lf 14698111115) (lf 14698111115)) (node (lf 1712209) (lf 118759067680816) (lf 1712209) (lf 1712209)) (lf 2023635) (lf 688186)) (node (node (lf 3288670247) (lf 16846143582) (lf 3288670247) (lf 3288670247)) (lf 53332287332425) (lf 3244301) (lf 123151745450028))) (node (node (node (lf 1253509) (lf 1144046255204073530) (lf 1253509) (lf 1253509)) (node (lf 11511308765289750364184) (lf 7231862348601457147924) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 486445941139456068) (lf 14362402902)) (node (node (lf 10403094675) (lf 1022408384407977998) (lf 10403094675) (lf 10403094675)) (node (lf 7047094345) (lf 7305793446681575456800) (lf 7047094345) (lf 7047094345)) (lf 892973) (lf 11677319212)) (node (node (lf 1220749) (lf 1022418282294476848) (lf 1220749) (lf 1220749)) (node (lf 15101206673) (lf 118760007204926) (lf 15101206673) (lf 15101206673)) (lf 7986798679) (lf 14362001492)) (node (node (lf 3959791659) (lf 6493947545257412608012) (lf 3959791659) (lf 3959791659)) (lf 1117012018962432152) (lf 3277079) (lf 9372062977818008420398)))) (node (node (node (node (lf 286731) (lf 1144039658134208564) (lf 286731) (lf 286731)) (node (lf 97318524510351) (lf 666610817155891214) (lf 97318524510351) (lf 97318524510351)) (lf 69825498701911) (lf 3277113)) (node (node (lf 11476787339) (lf 1117012562409111636) (lf 11476787339) (lf 11476787339)) (node (lf 12819308721) (lf 6125039690877872898070) (lf 12819308721) (lf 12819308721)) (lf 66527500755045) (lf 117653515960327)) (node (node (lf 963853893275631750) (lf 1022431474689376278) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 486432745389113356) (lf 108862657576996) (lf 486432745389113356) (lf 486432745389113356)) (lf 2089199) (lf 125356003328046)) (node (node (lf 11208532131) (lf 15235317828) (lf 11208532131) (lf 11208532131)) (node (lf 48934106587207) (lf 14496366680) (lf 48934106587207) (lf 48934106587207)) (lf 136905708208312) (lf 125359358771296))) (node (node (node (lf 172037) (lf 1117010363385823286) (lf 172037) (lf 172037)) (node (lf 16174686377) (lf 7231916388498450808846) (lf 16174686377) (lf 16174686377)) (lf 53332622901328) (lf 3178841)) (node (node (lf 1187857) (lf 8486529212276024311894) (lf 1187857) (lf 1187857)) (node (lf 55531042054213) (lf 114359276273686) (lf 55531042054213) (lf 55531042054213)) (lf 909355) (lf 1144026464464650316)) (node (node (lf 12416393367) (lf 1022425977802244128) (lf 12416393367) (lf 12416393367)) (node (lf 14027415695) (lf 108862791794726) (lf 14027415695) (lf 14027415695)) (lf 974931) (lf 475190)) (node (node (lf 125355601207428) (lf 1022439175700070488) (lf 125355601207428) (lf 125355601207428)) (lf 135804653068439) (lf 1148555359906676926) (lf 1035923578652311596))) (node (node (node (lf 204807) (lf 123151745450042) (lf 204807) (lf 204807)) (node (lf 31339772698647) (lf 9530310670) (lf 31339772698647) (lf 31339772698647)) (lf 1013430876934635680) (lf 11678048302)) (node (node (lf 14026940557) (lf 1022407284762116108) (lf 14026940557) (lf 14026940557)) (node (lf 127008023060679) (lf 7010510433512864399392) (lf 127008023060679) (lf 127008023060679)) (lf 2056395) (lf 1144031962022789206)) (node (node (lf 14832378011) (lf 1022435873675477028) (lf 14832378011) (lf 14832378011)) (node (lf 53331750395921) (lf 7674701319752812838968) (lf 53331750395921) (lf 53331750395921)) (lf 1859795) (lf 15301640250)) (node (node (lf 7046766629) (lf 6493893502061884063756) (lf 7046766629) (lf 7046766629)) (lf 103971162662587912732344344) (lf 3244303) (lf 1144034160575987756))) (node (node (node (lf 1646737) (lf 8855401037858544992332) (lf 1646737) (lf 1646737)) (node (lf 16711622809) (lf 91269397528596) (lf 16711622809) (lf 16711622809)) (lf 1099008066820260036) (lf 15435874311)) (node (node (lf 12013723795) (lf 1022431474152505358) (lf 12013723795) (lf 12013723795)) (node (lf 14564270279) (lf 891800694129475616) (lf 14564270279) (lf 14564270279)) (lf 15906676941) (lf 13690830892)) (node (node (lf 990879889287708812) (lf 124809335144496) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8855446076609772716176) (lf 108864805060676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16712130791) (lf 16107044948)) (node (node (lf 95668988559498) (lf 87970325725196) (lf 95668988559498) (lf 95668988559498)) (lf 52232909905995) (lf 3195163) (lf 123151745237044)))) (node (node (node (node (lf 1138823) (lf 1144046255204073524) (lf 1138823) (lf 1138823)) (node (lf 105015105904783) (lf 7305586271203111387150) (lf 105015105904783) (lf 105015105904783)) (lf 15101321431) (lf 3195205)) (node (node (lf 1155085) (lf 1144037459110920276) (lf 1155085) (lf 1155085)) (node (lf 1515681) (lf 87970996813846) (lf 1515681) (lf 1515681)) (lf 66528037642341) (lf 139646903238708)) (node (node (lf 1677910037) (lf 124804636934166) (lf 1677910037) (lf 1677910037)) (node (lf 114912724033677) (lf 14765293604) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913489) (lf 139649654702126)) (node (node (lf 12013854883) (lf 1022439174492110918) (lf 12013854883) (lf 12013854883)) (lf 48934106488855) (lf 2089087) (lf 139653010145376))) (node (node (node (lf 1220741) (lf 1035953265466703926) (lf 1220741) (lf 1220741)) (node (lf 3959857203) (lf 990893082621181966) (lf 3959857203) (lf 3959857203)) (lf 123710025212113) (lf 3342681)) (node (node (lf 5435957263) (lf 8412724223781565628506) (lf 5435957263) (lf 5435957263)) (node (lf 97926681115941660810297348) (lf 6493974574551758274586) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 495455339215929386) (lf 125351037140999)) (node (node (lf 14563942553) (lf 124809335013408) (lf 14563942553) (lf 14563942553)) (node (lf 16040730767) (lf 101166881374256) (lf 16040730767) (lf 16040730767)) (lf 64877763379250) (lf 14630469686)) (node (node (lf 88859811120685952419553286) (lf 16846094424) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 9076798002144061571222) (lf 3260675) (lf 3892756524))) (node (node (node (lf 335889) (lf 1144031961552699450) (lf 335889) (lf 335889)) (node (lf 4353683833214512447510) (lf 82473304375316) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 811075) (lf 442375)) (node (node (lf 7674638256168252850316) (lf 1022425976460066828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4899528773) (lf 7674638256163890004000) (lf 4899528773) (lf 4899528773)) (lf 7584194661) (lf 1080987064931844192)) (node (node (lf 14832328845) (lf 1022418281623388198) (lf 14832328845) (lf 14832328845)) (node (lf 12396644407632368042000) (lf 990899682509619256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023543) (lf 17046683706)) (node (node (lf 11342766245) (lf 5682263784414951669772) (lf 11342766245) (lf 11342766245)) (lf 123709622509721) (lf 3195157) (lf 1144009971319865390))) (node (node (node (lf 7379454317793767374980) (lf 8855446073854818779212) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 279255615845777434) (lf 101165002326036) (lf 279255615845777434) (lf 279255615845777434)) (lf 1892455) (lf 16644104312)) (node (node (lf 7748434236364146507923) (lf 16845488142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 120957017325600) (lf 1663051) (lf 1663051)) (lf 8523751535) (lf 15033172012)) (node (node (lf 158336117121048) (lf 1022421581366280248) (lf 158336117121048) (lf 158336117121048)) (node (lf 6107619411) (lf 13154189380) (lf 6107619411) (lf 6107619411)) (lf 16577781975) (lf 123159664394326)) (node (node (lf 486415151055323172) (lf 7305703363693911605260) (lf 486415151055323172) (lf 486415151055323172)) (lf 51683154018330) (lf 3244321) (lf 119852807913524)))) (node (node (node (node (lf 1204363) (lf 1144026463994478646) (lf 1204363) (lf 1204363)) (node (lf 62125695688749) (lf 6493974567954688507918) (lf 62125695688749) (lf 62125695688749)) (lf 17114587355) (lf 3162439)) (node (node (lf 9887797121270329483268) (lf 1144039658134208596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1597507) (lf 96767089967126) (lf 1597507) (lf 1597507)) (lf 108807751488355205487820840) (lf 126452763508790)) (node (node (lf 2214797333) (lf 1022435873004388378) (lf 2214797333) (lf 2214797333)) (node (lf 121509793800333) (lf 7674674288259443916838) (lf 121509793800333) (lf 121509793800333)) (lf 508967238280806448) (lf 688180)) (node (node (lf 29140078370853) (lf 124809335406672) (lf 29140078370853) (lf 29140078370853)) (lf 4353827965996922093590) (lf 69826908110910) (lf 131956831289446))) (node (node (node (lf 188423) (lf 1144040757645852726) (lf 188423) (lf 188423)) (node (lf 30789882757156) (lf 882783599270068238) (lf 30789882757156) (lf 30789882757156)) (lf 123709890961617) (lf 3285391)) (node (node (lf 3288604689) (lf 8855473106447699329120) (lf 3288604689) (lf 3288604689)) (node (lf 1026932878448541828) (lf 108861986488346) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941707) (lf 136348502523988)) (node (node (lf 50031738707979) (lf 15235022880) (lf 50031738707979) (lf 50031738707979)) (node (lf 1071971074081079438) (lf 107763951239216) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2007251) (lf 16107044918)) (node (node (lf 1035923583082487942) (lf 1859804) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1777753) (lf 3260681) (lf 123151745237036))) (node (node (node (lf 1187975) (lf 1026943867054456890) (lf 1187975) (lf 1187975)) (node (lf 66524279136297) (lf 7010483405318030360596) (lf 66524279136297) (lf 66524279136297)) (lf 1859779) (lf 13691314252)) (node (node (lf 3422724115) (lf 15234859020) (lf 3422724115) (lf 3422724115)) (node (lf 5436416069) (lf 990893083829141536) (lf 5436416069) (lf 5436416069)) (lf 893029) (lf 1144040758115811430)) (node (node (lf 14832378005) (lf 1022435873809694758) (lf 14832378005) (lf 14832378005)) (node (lf 16174948557) (lf 122058139484216) (lf 16174948557) (lf 16174948557)) (lf 8121147447) (lf 123158993305676)) (node (node (lf 12416524453) (lf 666609717644263436) (lf 12416524453) (lf 12416524453)) (lf 136904298930329) (lf 3326229) (lf 9371909855430677545006))) (node (node (node (lf 1812062219) (lf 8855473095452583051340) (lf 1812062219) (lf 1812062219)) (node (lf 69823216705583) (lf 107762072190996) (lf 69823216705583) (lf 69823216705583)) (lf 4353927053985891008550) (lf 17046757502)) (node (node (lf 10182981044251920580612) (lf 124804502716436) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1663171) (lf 91270471270436) (lf 1663171) (lf 1663171)) (lf 8523735087) (lf 11677368366)) (node (node (lf 15100813465) (lf 124806918635576) (lf 15100813465) (lf 15100813465)) (node (lf 14698569875) (lf 14765572166) (lf 14698569875) (lf 14698569875)) (lf 66528373178456) (lf 136353804124246)) (node (node (lf 26941189349415) (lf 990896381021896716) (lf 26941189349415) (lf 26941189349415)) (lf 9224371956382669815962) (lf 3260709) (lf 1008926169741606964))))) (node (node (node (node (node (lf 90119) (lf 1035953265466703924) (lf 90119) (lf 90119)) (node (lf 4058562945784431853606) (lf 14765096972) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1826911) (lf 3309863)) (node (node (lf 11476770955) (lf 1080981565829988436) (lf 11476770955) (lf 11476770955)) (node (lf 1564857) (lf 122055723565076) (lf 1564857) (lf 1564857)) (lf 1108012517094375590) (lf 139646432804871)) (node (node (lf 84023517546404981246148614) (lf 1022413882503069718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 42336231399437) (lf 990896382632509476) (lf 42336231399437) (lf 42336231399437)) (lf 17114718439) (lf 117659421818926)) (node (node (lf 2617548835) (lf 15235268670) (lf 2617548835) (lf 2617548835)) (node (lf 48384216547348) (lf 13959495760) (lf 48384216547348) (lf 48384216547348)) (lf 136905708437688) (lf 131956025983066))) (node (node (node (lf 1597603) (lf 139646433132598) (lf 1597603) (lf 1597603)) (node (lf 11879702697) (lf 90169483231246) (lf 11879702697) (lf 11879702697)) (lf 53332690018337) (lf 3211601)) (node (node (lf 1215980696489771014) (lf 8855419057754612645974) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8338874188302428700867) (lf 990896381692985366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 892971) (lf 131950455947322)) (node (node (lf 5973155865) (lf 1022413883174158368) (lf 5973155865) (lf 5973155865)) (node (lf 8707854107422429315212) (lf 990896382766727206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1085498367919390896) (lf 16107044916)) (node (node (lf 92370051022980) (lf 16846028880) (lf 92370051022980) (lf 92370051022980)) (lf 135804250415255) (lf 1148555360443678942) (lf 139654620758136))) (node (node (node (lf 1368199) (lf 1144026463994478650) (lf 1368199) (lf 1368199)) (node (lf 34638441930791) (lf 118756785979406) (lf 34638441930791) (lf 34638441930791)) (lf 1013431976714764448) (lf 8926167047)) (node (node (lf 11879456911) (lf 9372026979807314968678) (lf 11879456911) (lf 11879456911)) (node (lf 98531217821732469624815622) (lf 7010501426313609642016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958059) (lf 1035945568885194759)) (node (node (lf 119857170497674) (lf 1022421580024102948) (lf 119857170497674) (lf 119857170497674)) (node (lf 53331750395977) (lf 14765391920) (lf 53331750395977) (lf 53331750395977)) (lf 2023603) (lf 14362001466)) (node (node (lf 3825541159) (lf 852067) (lf 3825541159) (lf 3825541159)) (lf 66526963769429) (lf 3293453) (lf 139646433132588))) (node (node (node (lf 1646725) (lf 1144050653250650170) (lf 1646725) (lf 1646725)) (node (lf 11511308765289750265880) (lf 990882087907393556) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 486445941139456036) (lf 14630838362)) (node (node (lf 12013707411) (lf 1022413881966198798) (lf 12013707411) (lf 12013707411)) (node (lf 7047159881) (lf 990899680899006496) (lf 7047159881) (lf 7047159881)) (lf 7315497005) (lf 426028)) (node (node (lf 14832279693) (lf 1022424879364341808) (lf 14832279693) (lf 14832279693)) (node (lf 16174948497) (lf 14765506622) (lf 16174948497) (lf 16174948497)) (lf 7986798647) (lf 14630469716)) (node (node (lf 3959808043) (lf 84671790792716) (lf 3959808043) (lf 3959808043)) (lf 9150593986187843141784) (lf 3293463) (lf 112155286749236)))) (node (node (node (node (lf 548875) (lf 1080990361923141684) (lf 548875) (lf 548875)) (node (lf 97318524477583) (lf 81373390077966) (lf 97318524477583) (lf 97318524477583)) (lf 69825364451415) (lf 3309881)) (node (node (lf 13624270987) (lf 1026943867054456916) (lf 13624270987) (lf 13624270987)) (node (lf 12819308705) (lf 6789122477532624715798) (lf 12819308705) (lf 12819308705)) (lf 66528037642343) (lf 125351036878855)) (node (node (lf 117657945956486) (lf 1022435872735952918) (lf 117657945956486) (lf 117657945956486)) (node (lf 486431095920295948) (lf 114360215797796) (lf 486431095920295948) (lf 486431095920295948)) (lf 17114718383) (lf 126455514972206)) (node (node (lf 11476967587) (lf 1022431477910601798) (lf 11476967587) (lf 11476967587)) (node (lf 52232775721031) (lf 14899970142) (lf 52232775721031) (lf 52232775721031)) (lf 136905573990584) (lf 126458870415456))) (node (node (node (lf 303109) (lf 1080983764853276726) (lf 303109) (lf 303109)) (node (lf 16174686353) (lf 7674638246268285353998) (lf 16174686353) (lf 16174686353)) (lf 53332622901280) (lf 3211609)) (node (node (lf 1140973581) (lf 8855473100950141190230) (lf 1140973581) (lf 1140973581)) (node (lf 55531042086981) (lf 14765178902) (lf 55531042086981) (lf 55531042086981)) (lf 811083) (lf 1144026463994478599)) (node (node (lf 14563877015) (lf 1022431475360464928) (lf 14563877015) (lf 14563877015)) (node (lf 14966988999) (lf 118758396592166) (lf 14966988999) (lf 14966988999)) (lf 974899) (lf 13690830902)) (node (node (lf 1368103) (lf 124809066119256) (lf 1368103) (lf 1368103)) (lf 135804116066455) (lf 9408965512754617893054) (lf 1144009971319816236))) (node (node (node (lf 335879) (lf 131948912214074) (lf 335879) (lf 335879)) (node (lf 34638307581975) (lf 5903633724897170210836) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 1089588)) (node (node (lf 11879587985) (lf 1022408384273760268) (lf 11879587985) (lf 11879587985)) (node (lf 15503909063) (lf 91270202834976) (lf 15503909063) (lf 15503909063)) (lf 2056363) (lf 1144034161046044762)) (node (node (lf 10403094669) (lf 1022439172210409508) (lf 10403094669) (lf 10403094669)) (node (lf 62127843418129) (lf 990896383974686776) (lf 62127843418129) (lf 62127843418129)) (lf 1859763) (lf 15435874362)) (node (node (lf 3825606697) (lf 7010402336126691033100) (lf 3825606697) (lf 3825606697)) (lf 103972048137830297584074776) (lf 3260687) (lf 1035951066443415596))) (node (node (node (lf 1384601) (lf 8265123241897275113548) (lf 1384601) (lf 1384601)) (node (lf 136351858360472) (lf 96766955749396) (lf 136351858360472) (lf 136351858360472)) (lf 1099008066820260004) (lf 15436144742)) (node (node (lf 14161207443) (lf 1022435872199081998) (lf 14161207443) (lf 14161207443)) (node (lf 14027399365) (lf 108862389141536) (lf 14027399365) (lf 14027399365)) (lf 131957302001868) (lf 688172)) (node (node (lf 1318945) (lf 11811971120) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 114362363281476) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 16643981396)) (node (node (lf 26941055131661) (lf 990882087370522636) (lf 26941055131661) (lf 26941055131661)) (lf 52232909840411) (lf 3244315) (lf 131948912001076)))) (node (node (node (node (lf 1204359) (lf 112155286782006) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651750) (lf 82472901722126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17114603743) (lf 3227973)) (node (node (lf 42334217707533) (lf 1035953265466703956) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450145) (lf 7674593214670058078230) (lf 1450145) (lf 1450145)) (lf 62129454227529) (lf 139646432870407)) (node (node (lf 2214797335) (lf 15234940950) (lf 2214797335) (lf 2214797335)) (node (lf 130306960662733) (lf 6789194543922755797030) (lf 130306960662733) (lf 130306960662733)) (lf 62129454063665) (lf 442420)) (node (node (lf 8338730055520019054755) (lf 124807858159686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 52232641372183) (lf 69826975096895) (lf 126459138850916))) (node (node (node (lf 1351813) (lf 1080989262411497526) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 101164599672846) (lf 3959873587) (lf 3959873587)) (lf 123710025212065) (lf 3318163)) (node (node (lf 2214731789) (lf 8855446081551400173658) (lf 2214731789) (lf 2214731789)) (node (lf 918844288368394372) (lf 87971265249306) (lf 918844288368394372) (lf 918844288368394372)) (lf 1958125) (lf 126452897726548)) (node (node (lf 14564139161) (lf 1022439171941974048) (lf 14564139161) (lf 14564139161)) (node (lf 14966907023) (lf 7305793455477668479024) (lf 14966907023) (lf 14966907023)) (lf 2023669) (lf 15033172022)) (node (node (lf 783718705347707014) (lf 124809469722718) (lf 783718705347707014) (lf 783718705347707014)) (lf 9076770979996205891734) (lf 3178761) (lf 123151745204268))) (node (node (node (lf 598033) (lf 1008926169741606970) (lf 598033) (lf 598033)) (node (lf 1515577) (lf 84672327663636) (lf 1515577) (lf 1515577)) (lf 811043) (lf 1105974)) (node (node (lf 1204243) (lf 1022431474018287628) (lf 1204243) (lf 1204243)) (node (lf 5436416071) (lf 96767761055776) (lf 5436416071) (lf 5436416071)) (lf 925805) (lf 1117018059967332359)) (node (node (lf 1810587) (lf 1022424878693253158) (lf 1810587) (lf 1810587)) (node (lf 12396716473473078722576) (lf 114361557975096) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 8523817079) (lf 13690896460)) (node (node (lf 11879653543) (lf 5903624713299868942348) (lf 11879653543) (lf 11879653543)) (lf 136903762043081) (lf 3227925) (lf 918829986595913774))) (node (node (node (lf 1006739467) (lf 8486529206778466173004) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 990896381558767636) (lf 1564735) (lf 1564735)) (lf 57731273252903) (lf 17046683653)) (node (node (lf 1220629) (lf 1022413882368851988) (lf 1220629) (lf 1220629)) (node (lf 6107537483) (lf 14765260832) (lf 6107537483) (lf 6107537483)) (lf 7584210991) (lf 15301640236)) (node (node (lf 158336117121040) (lf 1022425979412856888) (lf 158336117121040) (lf 158336117121040)) (node (lf 6107586579) (lf 114362497499206) (lf 6107586579) (lf 6107586579)) (lf 2039929) (lf 125358687682646)) (node (node (lf 486415151055323148) (lf 7674638245168773726220) (lf 486415151055323148) (lf 486415151055323148)) (lf 50033282596890) (lf 3277089) (lf 123151745450036)))) (node (node (node (node (lf 1335435) (lf 117653516222518) (lf 1335435) (lf 1335435)) (node (lf 62125695688745) (lf 7674566188674247294990) (lf 62125695688745) (lf 62125695688745)) (lf 17114587351) (lf 3227975)) (node (node (lf 13758472331) (lf 1080990361923141716) (lf 13758472331) (lf 13758472331)) (node (lf 4765294659) (lf 7674674279463350894614) (lf 4765294659) (lf 4765294659)) (lf 108807751456828358694338600) (lf 126452897726518)) (node (node (lf 3825410069) (lf 124804905369626) (lf 3825410069) (lf 3825410069)) (node (lf 8707854109071898132676) (lf 990893084231794726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507191877809) (lf 14362001460)) (node (node (lf 55528894308389) (lf 1022439175163199568) (lf 55528894308389) (lf 55528894308389)) (lf 119311441748119) (lf 69826907979838) (lf 136354877866086))) (node (node (node (lf 319495) (lf 1144050653250650166) (lf 319495) (lf 319495)) (node (lf 30789882757140) (lf 107761669537806) (lf 30789882757140) (lf 30789882757140)) (lf 123709890961569) (lf 3252619)) (node (node (lf 5436088337) (lf 9150621013826612281444) (lf 5436088337) (lf 5436088337)) (node (lf 1026932878649892996) (lf 114359544709146) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941675) (lf 139646903238740)) (node (node (lf 1270046982567772170) (lf 16845635616) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1071978771065159822) (lf 891809490222497840) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2007219) (lf 16643981366)) (node (node (lf 1035923583015338118) (lf 2056412) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332287348821) (lf 3293449) (lf 139646432919596))) (node (node (node (lf 1253511) (lf 1035951066443415610) (lf 1253511) (lf 1253511)) (node (lf 66524279136281) (lf 7969714097152671875092) (lf 66524279136281) (lf 66524279136281)) (lf 1859747) (lf 688133)) (node (node (lf 5570207763) (lf 1022399588314824718) (lf 5570207763) (lf 5570207763)) (node (lf 5973286981) (lf 101165807632416) (lf 5973286981) (lf 5973286981)) (lf 7315693645) (lf 1144046255673950320)) (node (node (lf 1319053) (lf 1022439172344627238) (lf 1319053) (lf 1319053)) (node (lf 14027432081) (lf 12348883000) (lf 14027432081) (lf 14027432081)) (lf 8523800679) (lf 131955086458956)) (node (node (lf 12416589993) (lf 81373255860236) (lf 12416589993) (lf 12416589993)) (lf 1117015867454570696) (lf 3162391) (lf 9371972905825460846638))) (node (node (node (lf 2885902347) (lf 9150621000632472748108) (lf 2885902347) (lf 2885902347)) (node (lf 69823216672815) (lf 108861583835156) (lf 69823216672815) (lf 69823216672815)) (lf 131407143297191) (lf 3490021381)) (node (node (lf 83572884127876) (lf 15234924564) (lf 83572884127876) (lf 83572884127876)) (node (lf 1794251) (lf 6789194542823244169252) (lf 1794251) (lf 1794251)) (lf 16175194343) (lf 11677384750)) (node (node (lf 1319057) (lf 12348842040) (lf 1319057) (lf 1319057)) (node (lf 981902380672499858) (lf 13288407110) (lf 981902380672499858) (lf 981902380672499858)) (lf 66528373178424) (lf 139652339056726)) (node (node (lf 34637904994343) (lf 855760901994168332) (lf 34637904994343) (lf 34637904994343)) (lf 15101305051) (lf 3309861) (lf 1080983764853276724))))) (node (node (node (node (node (lf 548871) (lf 1080989262411497524) (lf 548871) (lf 548871)) (node (lf 4058562945234340462606) (lf 122055186694156) (lf 4058562945234340462606) (lf 4058562945234340462606)) (lf 53332690034775) (lf 3260721)) (node (node (lf 13624254603) (lf 1117010363385823316) (lf 13624254603) (lf 13624254603)) (node (lf 1564849) (lf 9932963860) (lf 1564849) (lf 1564849)) (lf 9076870067985174806694) (lf 3892740101)) (node (node (lf 10256777044238889312262) (lf 1022418280549646358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 44535388872717) (lf 104464611000356) (lf 44535388872717) (lf 44535388872717)) (lf 1958119) (lf 119858445107246)) (node (node (lf 2885984291) (lf 16845881406) (lf 2885984291) (lf 2885984291)) (node (lf 46734747664404) (lf 14765719640) (lf 46734747664404) (lf 46734747664404)) (lf 1121531563521802424) (lf 136354072559706))) (node (node (node (lf 7158066364012550996100) (lf 1008923970718318646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702673) (lf 91268994875406) (lf 11879702673) (lf 11879702673)) (lf 53332689952801) (lf 3244369)) (node (node (lf 9961448974183116652550) (lf 9371927891819419615318) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1613893) (lf 104463671476246) (lf 1613893) (lf 1613893)) (lf 909411) (lf 139646903238714)) (node (node (lf 10268893333) (lf 1022418281220735008) (lf 10268893333) (lf 10268893333)) (node (lf 8707854109071898083468) (lf 104464745218086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507124760752) (lf 16643981364)) (node (node (lf 1026913085091496068) (lf 124809335472216) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 118211661586583) (lf 1148555360443678910) (lf 95661135872044))) (node (node (node (lf 1630343) (lf 117653516222522) (lf 1630343) (lf 1630343)) (node (lf 34638441930775) (lf 14765113358) (lf 34638441930775) (lf 34638441930775)) (lf 1013431976714698912) (lf 1105964)) (node (node (lf 14026940559) (lf 9372063008604333998182) (lf 14026940559) (lf 14026940559)) (node (lf 12027736550504451858438) (lf 990882088712699936) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1859787) (lf 1080981567373705302)) (node (node (lf 10805797005) (lf 1022425978070679588) (lf 10805797005) (lf 10805797005)) (node (lf 62127843418185) (lf 122057602613296) (lf 62127843418185) (lf 62127843418185)) (lf 2056419) (lf 14630469690)) (node (node (lf 7046766631) (lf 1859688) (lf 7046766631) (lf 7046766631)) (lf 66526426865737) (lf 3162383) (lf 1008926169741606956))) (node (node (node (lf 1253521) (lf 1008918473160163404) (lf 1253521) (lf 1253521)) (node (lf 11511308765289616048152) (lf 738671709728833556) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 486444291670442020) (lf 15033491552)) (node (node (lf 14161191059) (lf 1022418280012775438) (lf 14161191059) (lf 14161191059)) (node (lf 13490512069) (lf 882793494874718240) (lf 13490512069) (lf 13490512069)) (lf 16175177957) (lf 442412)) (node (node (lf 1810581) (lf 1022431476434206768) (lf 1810581) (lf 1810581)) (node (lf 132506252353737) (lf 122058542137406) (lf 132506252353737) (lf 132506252353737)) (lf 7986667575) (lf 15033172052)) (node (node (lf 11745452195) (lf 6493974566855176880140) (lf 11745452195) (lf 11745452195)) (lf 1117015867454455960) (lf 3326231) (lf 123151745204276)))) (node (node (node (node (lf 286739) (lf 1117019159478976564) (lf 286739) (lf 286739)) (node (lf 105015240155279) (lf 6124994650483552600078) (lf 105015240155279) (lf 105015240155279)) (lf 123710025195735) (lf 3309887)) (node (node (lf 13624369291) (lf 1035951066443415636) (lf 13624369291) (lf 13624369291)) (node (lf 12819243169) (lf 7010483406417541988374) (lf 12819243169) (lf 12819243169)) (lf 62129454243913) (lf 136347495333895)) (node (node (lf 117657878806662) (lf 124809334931478) (lf 117657878806662) (lf 117657878806662)) (node (lf 114912724082829) (lf 990910676283883556) (lf 114912724082829) (lf 114912724082829)) (lf 1958063) (lf 131953073193006)) (node (node (lf 12013838499) (lf 1022435875957178438) (lf 12013838499) (lf 12013838499)) (node (lf 52232775720983) (lf 1802344) (lf 52232775720983) (lf 52232775720983)) (lf 2089211) (lf 131956428636256))) (node (node (node (lf 565253) (lf 1035951066443415606) (lf 565253) (lf 565253)) (node (lf 1080961229026295952) (lf 792711606722494478) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 53332220182560) (lf 3227993)) (node (node (lf 2214731791) (lf 9150621006130030886998) (lf 2214731791) (lf 2214731791)) (node (lf 97926090784102505085681668) (lf 122055857782806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811051) (lf 117656804573268)) (node (node (lf 12416393365) (lf 1022435873407041568) (lf 12416393365) (lf 12416393365)) (node (lf 14027382927) (lf 14765309990) (lf 14027382927) (lf 14027382927)) (lf 811091) (lf 688182)) (node (node (lf 56628540203047) (lf 14496325720) (lf 56628540203047) (lf 56628540203047)) (lf 9076798002144061571270) (lf 3162371) (lf 123151745187884))) (node (node (node (lf 598023) (lf 139646433132602) (lf 598023) (lf 598023)) (node (lf 4353710855362368127014) (lf 6789077440436839301140) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 827491) (lf 442373)) (node (node (lf 14027071633) (lf 1022413881831981068) (lf 14027071633) (lf 14027071633)) (node (lf 8486466154191170060422) (lf 7231916398394055458848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1663147) (lf 1026943869403299936)) (node (node (lf 14832328853) (lf 124805576458276) (lf 14832328853) (lf 14832328853)) (node (lf 62128917192777) (lf 855785091249979448) (lf 62128917192777) (lf 62128917192777)) (lf 9224480056518695862450) (lf 16107044922)) (node (node (lf 7046832169) (lf 7674485122781442850828) (lf 7046832169) (lf 7046832169)) (lf 123709622509769) (lf 3326223) (lf 1080987063388209196))) (node (node (node (lf 1646745) (lf 8412724216084984234060) (lf 1646745) (lf 1646745)) (node (lf 34088820293674) (lf 7969822183543728963604) (lf 34088820293674) (lf 34088820293674)) (lf 1062975421309026468) (lf 16107233392)) (node (node (lf 12013756563) (lf 124804100063246) (lf 12013756563) (lf 12013756563)) (node (lf 14564270277) (lf 114359947362336) (lf 14564270277) (lf 14564270277)) (lf 1957999) (lf 14362001452)) (node (node (lf 158331889188880) (lf 15235153968) (lf 158331889188880) (lf 158331889188880)) (node (lf 5839167571) (lf 14765555780) (lf 5839167571) (lf 5839167571)) (lf 17114783975) (lf 17046683732)) (node (node (lf 24741897609229) (lf 738667311682322444) (lf 24741897609229) (lf 24741897609229)) (lf 51683154083914) (lf 3178785) (lf 1008918473160097844)))) (node (node (node (node (lf 1335431) (lf 123151745237046) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 6493947546356924235790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14967070935) (lf 3260741)) (node (node (lf 9887652990688889487364) (lf 1080989262411497556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589985) (lf 990883187553255446) (lf 12416589985) (lf 12416589985)) (lf 66528037642313) (lf 112159246352438)) (node (node (lf 3825410071) (lf 1022413882771505178) (lf 3825410071) (lf 3825410071)) (node (lf 121510062301325) (lf 792724800862027814) (lf 121510062301325) (lf 121510062301325)) (lf 508967238281003088) (lf 475188)) (node (node (lf 1351717) (lf 15235334214) (lf 1351717) (lf 1351717)) (lf 4353854988144777773126) (lf 69826438225983) (lf 136354743648356))) (node (node (node (lf 1613957) (lf 1144039658134208566) (lf 1613957) (lf 1613957)) (node (lf 12013813906) (lf 104463134605326) (lf 12013813906) (lf 12013813906)) (lf 123710025179345) (lf 3228009)) (node (node (lf 3288473613) (lf 8486529217773582450784) (lf 3288473613) (lf 3288473613)) (node (lf 8412634141899923931268) (lf 96767358402586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941731) (lf 131950455947348)) (node (node (lf 1269787) (lf 124805308022816) (lf 1269787) (lf 1269787)) (node (lf 1071978771065159878) (lf 7969876242132420296752) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2056437) (lf 15301640246)) (node (node (lf 8486285992611741450374) (lf 14764802147) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9076798002144061472918) (lf 3211529) (lf 131948911968300))) (node (node (node (lf 598057) (lf 1026940568519524410) (lf 598057) (lf 598057)) (node (lf 31339772813353) (lf 6493974571253223391252) (lf 31339772813353) (lf 31339772813353)) (lf 1876195) (lf 1089594)) (node (node (lf 1543675923) (lf 1022435872064864268) (lf 1543675923) (lf 1543675923)) (node (lf 5973286983) (lf 7010591498306157215776) (lf 5973286983) (lf 5973286983)) (lf 7584194637) (lf 1144039658604183652)) (node (node (lf 10805747853) (lf 1022425978204897318) (lf 10805747853) (lf 10805747853)) (node (lf 14027432137) (lf 120958627938360) (lf 14027432137) (lf 14027432137)) (lf 8121147495) (lf 117661435084876)) (node (node (lf 12416524455) (lf 7231790286609372577804) (lf 12416524455) (lf 12416524455)) (lf 136903762043033) (lf 3277077) (lf 1144009971319881774))) (node (node (node (lf 1812045835) (lf 8855464088253328293964) (lf 1812045835) (lf 1812045835)) (node (lf 34638576148527) (lf 104463537258516) (lf 34638576148527) (lf 34638576148527)) (lf 4353927054535982596166) (lf 17046741118)) (node (node (lf 46732801155093) (lf 1022431474555158548) (lf 46732801155093) (lf 46732801155093)) (node (lf 1679563) (lf 122056528871456) (lf 1679563) (lf 1679563)) (lf 8523735143) (lf 16643981356)) (node (node (lf 1297089471455625232) (lf 1022431476971077688) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698602707) (lf 972886378143219782) (lf 14698602707) (lf 14698602707)) (lf 66528440295481) (lf 126458199326806)) (node (node (lf 486413501586505740) (lf 96766418878476) (lf 486413501586505740) (lf 486413501586505740)) (lf 9224371956933029675210) (lf 3326241) (lf 139646433132596)))) (node (node (node (node (lf 1597579) (lf 119852807913526) (lf 1597579) (lf 1597579)) (node (lf 62125695688721) (lf 87970459942926) (lf 62125695688721) (lf 62125695688721)) (lf 1144037465621479638) (lf 3260743)) (node (node (lf 13758505101) (lf 1117019159478976596) (lf 13758505101) (lf 13758505101)) (node (lf 5033746499) (lf 990893083158052886) (lf 5033746499) (lf 5033746499)) (lf 108807751488355205487591464) (lf 131950455947318)) (node (node (lf 5972893717) (lf 15234973722) (lf 5972893717) (lf 5972893717)) (node (lf 8117504253868195217548) (lf 828753597881057318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057660081) (lf 14630469684)) (node (node (lf 55528894341157) (lf 124808529248336) (lf 55528894341157) (lf 55528894341157)) (lf 122610110881991) (lf 69826371108926) (lf 139653412798566))) (node (node (node (lf 581639) (lf 981896874993221690) (lf 581639) (lf 581639)) (node (lf 29140413874196) (lf 891790798524825614) (lf 29140413874196) (lf 29140413874196)) (lf 123709890896033) (lf 3187075)) (node (node (lf 5436219409) (lf 9371981942711529554020) (lf 5436219409) (lf 5436219409)) (node (lf 1630279) (lf 118757591285786) (lf 1630279) (lf 1630279)) (lf 1958115) (lf 139646433132551)) (node (node (lf 1270064574753816586) (lf 1022408385884373028) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1071978771065127054) (lf 108863462883376) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056439) (lf 17046683702)) (node (node (lf 1384489) (lf 124809468772446) (lf 1384489) (lf 1384489)) (lf 66526426882133) (lf 3326217) (lf 1144026463994478636))) (node (node (node (lf 1384583) (lf 1080987063388209210) (lf 1384583) (lf 1384583)) (node (lf 66524279119897) (lf 990879888884105236) (lf 66524279119897) (lf 66524279119897)) (lf 1876069) (lf 1089620)) (node (node (lf 1812127763) (lf 1022405085873045518) (lf 1812127763) (lf 1812127763)) (node (lf 7047028805) (lf 990896382364074016) (lf 7047028805) (lf 7047028805)) (lf 7315693613) (lf 1144046255204073479)) (node (node (lf 14832377997) (lf 124805710676006) (lf 14832377997) (lf 14832377997)) (node (lf 15101206729) (lf 7305793463174249873470) (lf 15101206729) (lf 15101206729)) (lf 8523800663) (lf 136353133035596)) (node (node (lf 1400875) (lf 990874390789013516) (lf 1400875) (lf 1400875)) (lf 1008925627905540248) (lf 3211543) (lf 9371981913024715604014))) (node (node (node (lf 5033385995) (lf 9150666036628746534988) (lf 5033385995) (lf 5033385995)) (node (lf 1432213954964668462) (lf 114359142055956) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 135805189808295) (lf 3892674565)) (node (node (lf 1237015) (lf 16845537300) (lf 1237015) (lf 1237015)) (node (lf 1663115) (lf 96768029491236) (lf 1663115) (lf 1663115)) (lf 17114734831) (lf 11677417518)) (node (node (lf 1843361) (lf 15235219512) (lf 1843361) (lf 1843361)) (node (lf 48933972369429) (lf 118761215164496) (lf 48933972369429) (lf 48933972369429)) (lf 66528373047352) (lf 123159932829786)) (node (node (lf 26941189316623) (lf 108861046964236) (lf 26941189316623) (lf 26941189316623)) (lf 14832853197) (lf 3162407) (lf 1144034160575987764))))) (node (node (node (node (node (lf 155659) (lf 1117018059967332404) (lf 155659) (lf 155659)) (node (lf 97318524510375) (lf 9396092940) (lf 97318524510375) (lf 97318524510375)) (lf 69825498701915) (lf 3227961)) (node (node (lf 10403045515) (lf 1026940568519524436) (lf 10403045515) (lf 10403045515)) (node (lf 1564833) (lf 84672461881366) (lf 1564833) (lf 1564833)) (lf 62129454243941) (lf 5637570567)) (node (node (lf 83573018345606) (lf 1022425977131155478) (lf 83573018345606) (lf 83573018345606)) (node (lf 486432745389113412) (lf 990899681167441956) (lf 486432745389113412) (lf 486432745389113412)) (lf 16040911023) (lf 123156980039726)) (node (node (lf 2886000675) (lf 1022425980218163268) (lf 2886000675) (lf 2886000675)) (node (lf 1761367) (lf 122060286967896) (lf 1761367) (lf 1761367)) (lf 1121531563521802424) (lf 139652607492186))) (node (node (node (lf 106501) (lf 1035945568885194806) (lf 106501) (lf 106501)) (node (lf 16174686383) (lf 6789194530728616263694) (lf 16174686383) (lf 16174686383)) (lf 53332287299617) (lf 3342673)) (node (node (lf 783705509597364358) (lf 9371954913417183887446) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 46734412161093) (lf 108861718052886) (lf 46734412161093) (lf 46734412161093)) (lf 909387) (lf 1144026463994478597)) (node (node (lf 10805780631) (lf 1022424878290599968) (lf 10805780631) (lf 10805780631)) (node (lf 14966989003) (lf 107763280150566) (lf 14966989003) (lf 14966989003)) (lf 132506990543024) (lf 17046683700)) (node (node (lf 1026913085091496068) (lf 138003475005528) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 122609976533143) (lf 1148555360443547838) (lf 95661404307500))) (node (node (node (lf 139271) (lf 119852807913530) (lf 139271) (lf 139271)) (node (lf 65425170178103) (lf 122055320911886) (lf 65425170178103) (lf 65425170178103)) (lf 1013431976446263456) (lf 11678031918)) (node (node (lf 11879456909) (lf 1022395190134030348) (lf 11879456909) (lf 11879456909)) (node (lf 14430052551) (lf 90170691190816) (lf 14430052551) (lf 14430052551)) (lf 1859755) (lf 1117010364392734806)) (node (node (lf 1319067) (lf 1022431475628900388) (lf 1319067) (lf 1319067)) (node (lf 62128917192781) (lf 11812012080) (lf 62128917192781) (lf 62128917192781)) (lf 2056403) (lf 15033172026)) (node (node (lf 3825541157) (lf 5903597691702104670220) (lf 3825541157) (lf 3825541157)) (lf 66526426865689) (lf 3211535) (lf 1080983764853276716))) (node (node (node (lf 1384593) (lf 8486466156383682871372) (lf 1384593) (lf 1384593)) (node (lf 16711622825) (lf 90169885884436) (lf 16711622825) (lf 16711622825)) (lf 134705543946405) (lf 15301640197)) (node (node (lf 10403111059) (lf 1022425976594284558) (lf 10403111059) (lf 10403111059)) (node (lf 14027399367) (lf 107762877497376) (lf 14027399367) (lf 14027399367)) (lf 16175177933) (lf 475180)) (node (node (lf 1810573) (lf 1022435874480783408) (lf 1810573) (lf 1810573)) (node (lf 132506252353681) (lf 990900782826569796) (lf 132506252353681) (lf 132506252353681)) (lf 17114800375) (lf 15435874388)) (node (node (lf 11745452171) (lf 7674566187574735667212) (lf 11745452171) (lf 11745452171)) (lf 1794139) (lf 3162395) (lf 131948911968308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024657037197364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 6493929531958414721038) (lf 131403519221903) (lf 131403519221903)) (lf 15101321435) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 1080987063388209236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515697) (lf 990879889018322966) (lf 1515697) (lf 1515697)) (lf 62129454243881) (lf 139646432870405)) (node (node (lf 1253401) (lf 1022439171270885398) (lf 1253401) (lf 1253401)) (node (lf 121510062301381) (lf 120957285761060) (lf 121510062301381) (lf 121510062301381)) (lf 1974385) (lf 136351119769646)) (node (node (lf 11476983971) (lf 124809335324742) (lf 11476983971) (lf 11476983971)) (node (lf 65426915254343) (lf 14899019870) (lf 65426915254343) (lf 65426915254343)) (lf 2056411) (lf 136354475212896))) (node (node (node (lf 1155205) (lf 1080987063388209206) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 96766553096206) (lf 3691421747) (lf 3691421747)) (lf 123710025212121) (lf 3277145)) (node (node (lf 3288473615) (lf 9150666042126304673878) (lf 3288473615) (lf 3288473615)) (node (lf 97926681079912863791333380) (lf 10067181590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 614443) (lf 119852807913479)) (node (node (lf 14563877013) (lf 120957017284640) (lf 14563877013) (lf 14563877013)) (node (lf 14966988943) (lf 828759095439196208) (lf 14966988943) (lf 14966988943)) (lf 679987) (lf 14362001462)) (node (node (lf 88858040197222780681601030) (lf 15235481688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8191327264458147414166) (lf 3195139) (lf 131948911951916))) (node (node (node (lf 204817) (lf 1008923970718318650) (lf 204817) (lf 204817)) (node (lf 4353710855362368126998) (lf 990874391325884436) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 843875) (lf 1089590)) (node (node (lf 14027202705) (lf 1022418279878557708) (lf 14027202705) (lf 14027202705)) (node (lf 1646665) (lf 7305703374689027883040) (lf 1646665) (lf 1646665)) (lf 9224444023323630321834) (lf 1035951068658057312)) (node (node (lf 1269901) (lf 15235055652) (lf 1269901) (lf 1269901)) (node (lf 62128917192721) (lf 104465953177656) (lf 62128917192721) (lf 62128917192721)) (lf 16712114405) (lf 16643981370)) (node (node (lf 7046897705) (lf 78074720927756) (lf 7046897705) (lf 7046897705)) (lf 136904298930391) (lf 3178773) (lf 1144046255204073516))) (node (node (node (lf 1646761) (lf 8486511192379956658252) (lf 1646761) (lf 1646761)) (node (lf 32438948806682) (lf 990893083023835156) (lf 32438948806682) (lf 32438948806682)) (lf 1099004218327990436) (lf 16644087928)) (node (node (lf 14161240211) (lf 15234875406) (lf 14161240211) (lf 14161240211)) (node (lf 14564335817) (lf 118757993938976) (lf 14564335817) (lf 14564335817)) (lf 7584211047) (lf 14630469676)) (node (node (lf 1297089471455625232) (lf 16845766704) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107603027) (lf 122058944790596) (lf 6107603027) (lf 6107603027)) (lf 17114783959) (lf 119861129461846)) (node (node (lf 26941055082509) (lf 7231916387398939181068) (lf 26941055082509) (lf 26941055082509)) (lf 51683154083866) (lf 3211553) (lf 1144026463994478644)))) (node (node (node (node (lf 1597575) (lf 139646432919606) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 84671925010446) (lf 1450033) (lf 1450033)) (lf 140202699612375) (lf 3342661)) (node (node (lf 9887797105876965343236) (lf 1117018059967332436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 104465954111648) (lf 91269531746326) (lf 104465954111648) (lf 104465954111648)) (lf 66528037642281) (lf 123154362794038)) (node (node (lf 5972893719) (lf 1022431474957811738) (lf 5972893719) (lf 5972893719)) (node (lf 130306155323533) (lf 96768163708966) (lf 130306155323533) (lf 130306155323533)) (lf 508967238281003056) (lf 13690830900)) (node (node (lf 29140078338083) (lf 1022435876628267088) (lf 29140078338083) (lf 29140078338083)) (lf 4353854988144777773078) (lf 69826908110942) (lf 139653278580836))) (node (node (node (lf 122887) (lf 1117019159478976566) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 7305793436785970806798) (lf 31339638464533) (lf 31339638464533)) (lf 123710025179297) (lf 3309929)) (node (node (lf 5435957261) (lf 8855464099248444571744) (lf 5435957261) (lf 5435957261)) (node (lf 1026930679425286276) (lf 101165404979226) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056429) (lf 136347495596039)) (node (node (lf 50031738707987) (lf 10738229280) (lf 50031738707987) (lf 50031738707987)) (node (lf 999913480043151502) (lf 882802290967740464) (lf 999913480043151502) (lf 999913480043151502)) (lf 2007267) (lf 15435874358)) (node (node (lf 1035920284480454790) (lf 1802339) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9076798001593970114710) (lf 3227913) (lf 139646432886828))) (node (node (node (lf 79791760605869320014184452) (lf 1080983764853276730) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 66524279136309) (lf 6789122476433113088020) (lf 66524279136309) (lf 66524279136309)) (lf 1892579) (lf 1105978)) (node (node (lf 1812111379) (lf 124803965845516) (lf 1812111379) (lf 1812111379)) (node (lf 7047028807) (lf 7969822190140798730272) (lf 7047028807) (lf 7047028807)) (lf 7584194605) (lf 1080990363466727526)) (node (node (lf 1319061) (lf 1022431475763118118) (lf 1319061) (lf 1319061)) (node (lf 15101206733) (lf 14765457464) (lf 15101206733) (lf 15101206733)) (lf 8121147479) (lf 119860458373196)) (node (node (lf 11879653541) (lf 990873291277369356) (lf 11879653541) (lf 11879653541)) (lf 136904298930377) (lf 3293461) (lf 1144009971319914542))) (node (node (node (lf 2885787659) (lf 9150611993433217990732) (lf 2885787659) (lf 2885787659)) (node (lf 69823216705591) (lf 990899680093700116) (lf 69823216705591) (lf 69823216705591)) (lf 4353927054535982596134) (lf 17046683655)) (node (node (lf 10182836929063844724740) (lf 1022435872601735188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14698520779) (lf 10738270240) (lf 14698520779) (lf 14698520779)) (lf 7449927727) (lf 17046683692)) (node (node (lf 1297089471455625232) (lf 1022435875017654328) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698569923) (lf 118760544075846) (lf 14698569923) (lf 14698569923)) (lf 66527500640313) (lf 131955757547606)) (node (node (lf 1433647) (lf 990893082486964236) (lf 1433647) (lf 1433647)) (lf 9224362949183415074970) (lf 3227941) (lf 1144031961552699444)))) (node (node (node (node (lf 1335443) (lf 123151745450038) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 6493992582353198022670) (lf 62125695672361) (lf 62125695672361)) (lf 1843297) (lf 3293511)) (node (node (lf 918813498284261508) (lf 1144040757645852756) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13356277955) (lf 101165136543766) (lf 13356277955) (lf 13356277955)) (lf 108807751488355205353373736) (lf 139646903238710)) (node (node (lf 3825475609) (lf 1022407286104293408) (lf 3825475609) (lf 3825475609)) (node (lf 8707800064226900869260) (lf 101166210285606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507124990160) (lf 15033172020)) (node (node (lf 88253503491431971867082756) (lf 13959454800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122610110881943) (lf 572022031244836926) (lf 136355548954736))) (node (node (node (lf 1171591) (lf 1008918473160097850) (lf 1171591) (lf 1171591)) (node (lf 34638441930803) (lf 108861181181966) (lf 34638441930803) (lf 34638441930803)) (lf 123709622460577) (lf 3219847)) (node (node (lf 9731956877) (lf 9372026978707803340900) (lf 9731956877) (lf 9731956877)) (node (lf 12027664485213765386246) (lf 14765211674) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2056431) (lf 1008923973335646294)) (node (node (lf 14698111123) (lf 1022413883442593828) (lf 14698111123) (lf 14698111123)) (node (lf 1071978770662473870) (lf 114361021104176) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2023651) (lf 13690830906)) (node (node (lf 2751782949) (lf 15235530846) (lf 2751782949) (lf 2751782949)) (lf 66526963769431) (lf 3195149) (lf 119852807913516))) (node (node (node (lf 1646727) (lf 1144037459110920250) (lf 1646727) (lf 1646727)) (node (lf 11511025036863824265240) (lf 87970862596116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 57731139018789) (lf 1106004)) (node (node (lf 10134659219) (lf 1022407284896333838) (lf 10134659219) (lf 10134659219)) (node (lf 5973352521) (lf 104464342564896) (lf 5973352521) (lf 5973352521)) (lf 893005) (lf 1144046255808168048)) (node (node (lf 1810593) (lf 15235072038) (lf 1810593) (lf 1810593)) (node (lf 16175079633) (lf 114361960628286) (lf 16175079633) (lf 16175079633)) (lf 8523800631) (lf 139651667968076)) (node (node (lf 3154485291) (lf 82472767504396) (lf 3154485291) (lf 3154485291)) (lf 1117015867454570648) (lf 3227927) (lf 9372026949020989390894))) (node (node (node (lf 9597722763) (lf 1026938369496236116) (lf 9597722763) (lf 9597722763)) (node (lf 17114325167) (lf 120956212019220) (lf 17114325167) (lf 17114325167)) (lf 1108016365720846534) (lf 139646432804869)) (node (node (lf 10256632912558071889926) (lf 1022405086409916438) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14698504387) (lf 7010591500505180471332) (lf 14698504387) (lf 14698504387)) (lf 1974511) (lf 112161863598126)) (node (node (lf 15100813465) (lf 120959030550590) (lf 15100813465) (lf 15100813465)) (node (lf 48933972254741) (lf 14765654096) (lf 48933972254741) (lf 48933972254741)) (lf 136905641107641) (lf 125358956118106)) (node (node (lf 34637904994319) (lf 114358605185036) (lf 34637904994319) (lf 34637904994319)) (lf 15101305037) (lf 3227943) (lf 1080987063388209204))))))
set_option maxRecDepth 524288 in
private def p16798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11aa62cc5030ada11fa62bc3d70b012a0e1bf8a8298ab05f42234c53810e029a628c1c50b6d313e244846189b6118231dc63b171d31361b68380844b08941118070989709fc624c50b0b512eb62b78bac981f0bec6074c4786e2311617983ec9887142420985a2981f0fec1fa4c098ade106c31b4b9383ae06a25bbc0e7020d2cae1e1857887e30bcc1f844618556118231fc5670c6d0cde26083368c7b2cac2398b768c772d642bb8b868c730a7c16646378a12168a31ac3bd0af1162e1798b92811300fc04440118022162a319c365181111a622a84688c6300e4607427184ea09c2230c44d08c103de01480f688eb113c23a419f8056067a157c02d055d0ab601682ac856300b41584095804e025204bc027012d02660138098820700e4081410180720402082c039020903fe01c80fe814b00dc05240a3806e028a0d7c03b035d06c601d81b081f300a407c42c1807a0b02161c03d05850afe01e82be858b00f41624477889e11da007c639001d185631c86148c0318e430045f98c7217e2302c6390c09172e31c85ca8c3b18e430e461b8c7618d2309c63b0c2517fe31d85fe8bbf18ec2ef45d38c76174a30bc63b0c35183e30786168c4f183c31846218c1e189a308c60f0c41183631986368c0718cc30645fd8c66180a2fdc6330bf516be31f85ae8bd318fc30845bd8c7e17a22d6c63d0b5916ee31e85fc80af16f402b45b58b76015a2d9c5b500ad16c62d98056801f16c400745af8b5e003a231c44d08c511962268464854711641514c0d80823032618c58d186130962c68c2498730d6461c4c3789ce30da5e5c58d17952f3e2c68bce979b16345e64bbd80862ef25e2c45517892eee0188bba87bf01041ef4bad8b1a2eb20d9c043036506de02181b68377010c0dd42cd808a0b322d3c58d0b4d16962c685a48b5316342d445a38b1a168a2d5c58d0b5506e602181b887f3163c1fc43f58b1e0fd21fbc58f07ed064e22d8192890b115c242410980820422086c0410219042e020810a814f00fc053409f805e027a07dc03101f5041e020810688d71154235446f88aa11ba241c4570905120622b848088ff115c23f41a38066068a0d4c0330351069e01981a6856b00d415a42b3806a0aca15cc03505710ade01a82b6857700d415d446d88aa11b2620c4e517f12f6e2c78bda836b010c0da4b91806a2e422d6c5ad001d022605380890116133a150c2cd08b20a842a6408f8a9a03c426384c5011e2f0a61fc5370a7e160261ec54f0b0130ee26e819d03e12f8e2b584ff173b115c5f141fd946a07f45924b27964e2dc2234c54f173a11a2605cae308be2b122c5c01d05fa302a2c4c5890a66162a151c2e905da0a8a60cc3d71831161609581290b0930e627f82f5067530de27f83590a4530d622784f70ac630d25f0c1df04f22f825dfc1e3177d30d60d6847697c313e45f04bb982362ee2619c1e104d9308622b8c209863159c6124c2f83c62e5a610c569184130b627d85209857102c2cb4b27964e11cc5b44c2983c609d41364c278822111a0dfc1bf12b9304e6098056984b13f42d24c2389fe0d7c28f4c2189f6120260fc56b079e1602280c501044e14825fcc4550a9e11a22e2c0370c7a171405145b78c7616dc02b45f58c4e05bc30785f486a70d4c5fc8056983b04a40384c1b8c52176e31e85da98330f6403845b98b72015a60bc16f17ff2ffc2ef462b8c56174631f85d0982b015c04a8c1397fa16d2608c5f102ed303e06a8100844307dc1104c0d8256041a572c16d0b7f2b942df4c0b859a0cfa604c3d9180f0d9c038462d8c7618b2602c5ed180718f42e24c0182de18b45ffc63b0be12ff631f85be819704c4065807097f716fc31f85dc8b7316e407c86390ba92fe62db863b0c492fde14785208bef18ec2fb4bf58a7a12fc29a8521051e160a5f9c0c500e12fc6099807097df089c14b4bed845608a40384147828e054c56e4beb8b1a15b428185a497d304cc0ed8be7819e01c25f2c277177d2f8e165847e97c31664295c52b04d92f7e1b8840507d92f762ad84f50b2d2f6e262854907ed179e31e85e697b317cc5dbcbb700ad2f5e2f886078c76181a305c6330c152f561b8839697a7139c28f4bd189e2165a5e7c4fd0b452f362b785a2979713f42d443df81ce04321edc4f10abe165a1dac3db00da0f7a1d7c3b50a820eba5e4c55b09ea166223cc44f08f12f1e22b8505059615c42424bc583a211aa0dac45708b606d25e1c45908b6009257fc1cf03922bfa5e0c4f10b312efe119826c84e3078c1384bbd8366141c0db4bbb81be03ea5dcc26300ae18245dbc6390b71069601981d103492ba62e88ae58c7e17ba072c0b302d9038e07280e30a9906960c481a495c32b8457482d115c92b8616b82dd15c12ed617a84ce9767010c0ea807083432bdc2898aec801307445d94001801200040cf84dd03412ece0218189036d2ec602181d30371000e00580030002015c15f85b30c3318f430c4baf8b1a159c5d6c50b04fe16925d5c26704d201c2256c26d095a14c25d4c06507b92e9e286833e84e308cc1384b95889a13745ca4ba5877610a25d1c45508d12e862ef863b0b912e7e25383ec973b0bb42c04b9b8b1e0dd420a82fb07e92e662c78375082a0bec1fc4b97846209b25cac19d08c92e4e1b783ec97230a7c172854f056d) (ReplayFast.packedGroup 6 0x826104820f099d330e1c881009977035c11b80f68b6b16d4650c60b04bd18ae08980dd182e03fa07cc0f90c560f22606c0e718192ea60348ba8992b04446504c8981722dba60dc4e706452ece0b78ae901f126a603c80a4924f021c5e148b9815a3252449c919084e245a43fc42712ed21f605688e890f7122c44948798222035407f480588ae201443f82ab10fa201e243887a900b124424488790556226a401c45508ae200c403848b100906fe45c81bf129902fe05f890f80fe029a478c45508b6325a406c12f07c91b06360880c917307240e2893c916f02cc05d88d2913b0c6415c4897933a109c4d5488191ee109c47a487f88aa115c450880f912e121c44e46d38202306c1e446c1890e203a35bc0b300ea0254358c5bf02dd1a3666185ec8d17115422d81288d0f1a1c45a849111711a1e244848b116d190e22f89268c73044c080462f88aa115c440848910fd126e29f854907660cac1d8447d938a26bc2bb897c88f7266421389a488cf26241bf89ae87df10141b883ee8757115422c82b6874f2ff404a43a5935e2684213893885930c3c17582b48563092447f4191929a23e411b897882830bac064831106d104fe0648cba825307640d34127932226a41c8890e81d3050409f8024809b13c42a98598809300e40248a1280970ba41f04049809600f451f80e90742290c0268bbb1416012451d8b91053e04a452440499776282c026803d147e03a41d08a43074e291c1c3803b144a0dfc3218687024e012422e81a51446117c52441278082108c2108a1d1482049c06680711766074451982371445042614f82b6809b00f451f80e90742290c1d38a47070e00ec51282c905ce0b940048a49148228ec511842108be01241bf8bbb141501260028049009a0f2415886150c5d03a6074806d021503a60748a4314920434025803d147e008406f82cd14160424094c04b007628946628a330aee1adc346837f046e28ec5118467056d042601e8a3f0076289423d85331722153c6738a3b14460dfc22f86b081d300f451f803b144a2924025812b05d204241f080df172215fc2a78a0b147628cc0d28a23046e117c345404b8076289401e8a3f11e223bc025812b07420ba4084802101d611f4166404b91de23c401e8a3f0096287409380e90096322450e40e9820e03a4094417585f60cea094c3a507561532025c03b144a00f451f88f111de012c1d283ab0a9a03ac0c88129036e01ac0834129807a0b2c51f412582ea17bc2e880f68097290c01d8a25007a28fc094847108fa33b452488ef11e203ac675803b144a00f451f8047009201340258cc5146615dc35b810900da0494505817506fe17c451d861b053e126c22e82b68253290c01d8a25007a28fc31c8a3b02520024511846f1492117c35886c1077a1b4a094ccf102521622678c109003e16240eac1d5036d33be06f8125021133b623e858099d700f451f8427084629041958a46977704945dd4ce98312068a241c1d30905339e0d2848099cb147428d84ce99c7149414a858899c3157c2cc42f785ee0fd266fc55d06e2317266eccdd0b120f5c1ec852797da149629384b30a4933761b3843506ca336e5d5858899b308bc2b2853099af0af41a08334875b0dd41d64c2b859615c41d64c118aba30aa5b7c5b718212a0e5b78a83170d3356298823b06fa15f2669c4fb0a3d2f3627e8bcc99a3104c2d14ccf89e2101c2cb4c6586ea3192666c369018a0cfa665c237033d332608480eb81d603a42a64cc7857e173630885cc864b12cc260831e863b0c9425c831c8beb02ec2fa83508baf03dc12f860b0bad331609481d504d52ed615b82b309d22ed2661c5db01fd0cf625d84cd06410cde19b833c9983140c2d54cbf884e2e1a65ec0cf06d12e2603283e28c7b18f45c44cbb862a0da2186c30d06d1003607f800d035d32e625984c1064132de2898b8e996b121c1574cb389a6145a658cb45084a2cfa657c2d70b6d0c361868317099d32b60e3802b007204545db4cab85ea0c82649c0bf192503b6076854c9953035407c4ca181aa3282653c18d034d32961c383dc8bef17dc2e080949947035c07c4ca18c6217742e880f8993f001c04b45fb8bf6175a64cc0731931171e5fe85c6993b01cc0524c99814632642e34c9b81ba04f408085df0bd532665fe8096992f075c0d34c958226323406e85c90bbe0402649c07f013d318e2058c629923037407f4c8f815e02b45684c8d80f2028a645c0bb0162286259ac2df05b22cd2530c029005a00ac530495985be2672306c98d12b211cc4d5449f8b6a183424f463985ca18e2644c1270215321e07b85d10bb9321628284ce9907136c63d48af85e60c2a441cc8311060f0c4574c83877e0eec4504c8181ce04225cfc529173d2e7628285711739118e0ce846298ff11342984c7d8aaa14c263dc2ab08c916a628485a898d30dbc6314c5f8a0a317a62dc54f18b50fb625583ec8a17142c6344c798ad212121cbc3bd072d31de22785630a612f665ec816c98eb01bc03583e498e714242d24c718256042a637c4a50b2d31b6032836898d70bec1fa4c6984fe16aa633c06507c9319617b83fd07ed318e2a98c5c98c30dbc62e4c5b8ad2316a62fc2cb0669168e2b685030b4531761f684a70b2d0e561ca82bd08fd316e23f84830966141c5e281b30312)) (q (ReplayFast.packedGroup 6 0x156401d80390d26095c128400f883e003a614c233185136ce1b787e58ab208cc3f24db186de31fa6d7c1e304d936b627f83389b2b13d425844d5868e135428c4d8b89e21452369c13508a70bec1fc4117822e1b4a007c45108a6003a6c1c35f088d357e0be8d089ab3351c3fd4d5183c2135c258444181722f620bcc17907f60bec20784ff06be366c19a804b088134261af8c2a998315644274c2b87f630aa416c4ff105930ae2078444909f09dc4278598981b2f94099844297cb110c69d844497a709dc67048a785560e0242fcb9d0e95216e1fd8b9a90a705cc399484f89522f92412c41905f635641bc47e5936e14c23c5c531094a16623b8c1ab04991bc6281856d1abd05ce0b982730e8e1bc41f6c23318650e5e032822c872b362c138423f8c3234220b9c733072a1d1c119884f047e1df45f5836f02e50af61f6853082e731dc3c5400f801e24dc2f9817182e2013c0b9423f90a6216c11f88250aae1f9415e423f90b6214c3b8836d047e35443c582451982100c1cb485b8e6615cc42983b50ab208cc13b88a706da0ef44d6853090a7360c427c73304ee1e42416c35917a51ece075810c875b15841218476872b0e5442783950f66360c42f83ad1792216a1d6c5710f650e561ca83ac8fcb10645e5457186ea10542b88b98875b30cc378439584661f9215ec82f057a20b466085030ada105c1ca8824857b122c277863508ea15e441282bd0772105c1d647b38e8e1ecc2ac8c0d10a60dbc256485390a61eca40ac36f0a611ece606881518661eca606cc0d1855213e2b983b51b2a213a615c8150fcb08c43f24853981a214c61987c4981b08cc11787e88ae315c41658c2b181a0eda6d5c1ad08ed08fe0f3823f1aa136a624584749b4f154c5e84c1189e230426d2c2310479368e1188da183c209ba235c021003e11aa6cfc16b052d36765ff81049b372e6c0a48b989b330ff45cd4d9787fa0bda6cac3bd16c109761e3825d0af911e627a84789b27102c3b843958806155c1de836d0729364611885309b1f074c1164bcd882e2f321fac3f502a60fe26c6c4190b4d362e09a8b9886ef0ddc2c54bdb835a11e21fbc40b18c107965ed81e507ed36260a9814f0641361e17683e49b0b14e41db4d838ade105c2d34379883218da1bbc4030b4507961bb837903ca133a6c0c4e706b232aa6bfc35905ea0c7a6b2c0d5022235926bec2ed05752156155885498fb113c63e4d7b898a15326b5c2331ad5079e1b681e69ad70db46b54d7988be0aba6bbc02f006205a26bac2e116dd35ce17085b69ae3143419d4d6f8ad211fa6b6c4e91a6d35ae2b284ac890b010c02284849ab713bc6ad4cd58ab23352184c4df05e60c2266ac22f19a911de277848b0aaa11da1d6c56f0759129e1a580b30a32129c1844d69980a05ba358c07501661ac26b3c4e91745359664380fe824b035c08c81249ac700a401683848ac3122c2aa857a83cf113c2b041e583ce079401245118556113417984d50962118428883068c6b155c31a45618ac214c26b0c2ed0565357e0d58480872f155c1cb4d5d8042050a6adc48b0a2d35662a083f89aaf0dbc17983f29aab12cc260831a9aa70bb415b4d4d8ad21202235cba31a9a0aca172c54f18b611ac23782e5053e13a41594d518aae0ef42be40fb825e03ea45ec48b1179353e1b783f29a9b01bc0d1846a9a9708cc0d6824c85ff0ddc17f83f49a93077c61d4c0786ca301a6a3c231186521ee248887a861b0324186408d89920232005c0b700152ece08c8bb28baf046c2eb42a1808a0a82699c2e31a65305e06e8c169a8b154c2cb4ce189e2338265dc11b1975350e05880a299d70b746754cc3822e330a665c1c71995315e2b48c569a0704c46814cf1886a33c26a0c0ab1939323e0588c8e991702f46454631822218c2024c0370091042617281089a7f0bb41d54cc18ada33025fac4b717e90236076808d028503e608e80f897e3076c5f842b5856a007404f4d3d83ae068a68ec2b31a3a0ada16fc2df017a16c269dc2ef07c134e601c81170b6d34de2a7846a9a6b143419c4d33839e048c2db4d318186314a697c4c3099a0cfa696c56b076d033606683688b8b17140b74d2b89fe0bd427384ce9a53137c17983069a4f15bc6124c3989ce0bd461c8d258412030c0444b8980d22e2267fc44f09de12c2654c1111951002e0058cfe9a4702ec5b74d2197fa189267cc60b01fd03be67c82cc81db03bc0764d1f80e602ac04b4d1d89d211aa358c6b1012d346e174807099fb009c05d811319f9346601e8b6e858b18641624d178602025a609c075016e304c6854d15887604c41f24d138bc2187415f4d1185360afa346c68d02d9343e14f82e50565343617683dc9a1702dc18280968c4b01d404b46238ade106c2d3400b8c4a188c30b8bfd0016342616982be982f044c60b81008c17182c2f14c9981563262683c0730156028a682c4e50a412f5e0b68bd704c517162e285ec8ceb19e433a80709a070bbc21f83e28017002c04b4caf807a32ba680c18d046933fe169835099fb00e45ec4cfb86c2306267cc505090133de1ab83b499eb04646514083810602142674cf3873e3202678c2ef02560e7c1ee4ce983a233a2676c5f102d916e601485b899d70a6c23982c0990304ac640490f866e0bd419a8cb90a1a243a673c4e51845) (ReplayFast.packedGroup 6 0xf241e183ca8103116c22c802f0101036e0e9820b036903662f886070bde174408d81c7046e03dc132825f01b603642ac8530906b0834629450181ae140218dc4c5096a059c18d8c92886b10d41ee47db870e18c2280c11901ed131e0e18249035d122605680b911c50dde24484870f3d0af648180df11e5021e22a80870a021e5c13987270ea20af426386f7033a0ddc4a644c7897a131c22b800911e2084a3e8c24b1209021e043850192a614fc29b858308ae20e422a88351a9e20ea043c087050a260a158c53f0a6e160a0ddc45708b6074c0db40e185622492043c1bb0e4d0096018845b08b2021c0708024837706ec1bb84550dee0e543cb437792a614fc25a85370a02160c1bb41bb83761eac22a87db097a12d43e883950a422312052c9010149248605689a91203300c411c5ed02d91f86480891108e6241a158c2b1124106ee3f0845708b607dc0dd896712bd1f8629b853f12a6160c0fb8457130e1f840078822930f115c22d81f70376257a4b3c74b035a1f5a4abc56304ea352a4a9c9c503aa255c141828f12a623144af8bf71305231622a84570fba1f7c24387da8fc3231441d81ad0fc1255e25e84c7051e0a0c10948c392ae262a45ec96712510dde45e845508ae1e7c1bb88c292b3256417182e1132d25664ac89aa8593115422c82c892af2674239895692cf2484239893483ab115c22d81d4928b261c22f894492c727144c4845f129d22fe4b18966913f22fc6a888109047227c0d6882297ef07ec4b64953897a12d45fb432188aa11641d582b907fe0c82233c46711f524f622b845907420b3248fc93d08be254a321c643123d175e11b85d6929308dc4a44d7b846208e24b1c8f306fe258a6bcc94f12da07bc46c48c1929e25f411b88fa917b115c45e8491090e231245ec45508ae22f44604d718a2625b26a8c19d0f9d0c862628455096a116417583210571353e24489c4924f039c493489191221e3a691c0b31a3704640b6489190a622425f9c2ef17e5342656389e903de2b4a66fc8530f1d33565798b7f084a2e2a650cb3f161607bc4ff4c87878615f2631c37118c531ae26f848b0a290bde1ba82f6979b0bec5e64c678a120bd419f450380be016c1ee44858a0615b4242432789fe12e4193851e98bb0ba41778334989309fc2098c48989b010402283b6981f1ddc204878c8b4f15042d345c580e617125f7c0451a352fa620985a8979b142419f4bcb85ea35c2173c2e705992cae13f8bee9387163c6bd83f8935b0dc4205855d18b902060408024926f2e7439748ab8e86003c39748a58e8a003c39848a38636059c18f48a1877a313244dc3bd05563132295c52b109122563b1840b0ec1207e0fa80b503e1178e65085e29037330440d43c38786214a295ccc1103d12be42f874283db12bc0f644a98b3a166c254852a90f70dbc155858b1a5210841c0438586de0aac1c2486981aa0444643484f890e1e6a1fbc55d07ed203e2268d508fef13c42ce47e58abe213a3d7c41908a51ea61af8524873300f401d83988ee3103c60746c3873e0ed2344c555091615e20bcc1791a11183e44a88a10912226a27ec87b101d11a62a7846883db07b4185446989fa159c23445ff8a120cd22ecc3350adf0ba416645298a523112234c4e51a0a30f4234851f17d2160a296c0e70a17021c0a144a7881212862ae8bd0840f074c0c78207036500362ef85ff0019041e1808d0e81d7042c083856b01d50e6e2bf839b0a9911e65a08a6b06fe2ce2231c19d0471105e16e8d78878f101c66f43998ab611e20c6c4e71afd04a60c68128872b13742314377891222fa15ec2750e2104e61ab8444801f003c1b682bd02721c6a15ec00f0a5a096e12b8cd484b31064635400f827215642b98377057a358c1c0857d0af20b7412d8259001e0e644d689b7076a10ec21c841f0729003e2ac857d04b2096c2bc82dd089e003c09c8573135a26dc1da842f087610e420f85a3126e267c3618d22872b24dc691899e86ef15641198c7f001e0f0c1de88530a620ddc4db839509ca0f1c2bb89c2878f13f44bd85210a3e0a242188bca872b04e43b943778466156409c800f077a0f0c42985310942358c252844f078e0f140be89b7126e0ffc1fd8377072a096412b85770d1232246594395801e1564119857b092e0e54281856d17d612041398770872b04e443386c307290dde455886906ee228a15ec559055d05ce20282bc801f330409c841706da003c0b983c307061fda20bc5730272003c1da81730ab208cc29883c31359003e00781391982105c1fd87e4873300f401c8398882f0db43bd400f998204e41f9800f114a0ef41c187fc87e70dbc1b688a4872b2f6464484a6827304e42ec8bcd027215c41f981730bb204e42ac860f1656122c20b856f0a160e5413a870a872b08cc61983950f51183e1f981730bb204e420b856f0a16183c13a870c8c1f08cc61983c307061eba2ecc60f027210340be83fb08860ee42ec460f82e60f0c2ecccc107061c9a228c06918cd0fce42d8139981204e21c1c55904ae15f2157c2330a6104e666087870ab208cc1b7813902e60f0c6d88db308020c046a784ab08a20e0c1c08b2b0afa0fcc16e82af04b6095c09b860f0bb203da6a7c2330ab2205209cc36f001f33042ac82331b6614c46b184ab1a9e04e409b815f001e))) (q (q (ReplayFast.packedGroup 6 0x152419783b707b901f6003845508ae236c47688e111ca092434d88310d32117c06581d711bd01ee46c80b50156000446e8923065e0cb400080db117a24d449488ff000e0a9429f854908aa115c49983b70726014645488f10c85009646c8001004a013c21f84391261013e05b89a0804b14fc2a4802508220ec2012c8d900020094028807b00fa013c47f843d121901f6496843d134901ee00382a5098a12d4191843d1271013e20f80b5015600040278053000e115422b807b11ba248c49480db05360e4445e82c310ce22a430c82ab0c520f2203dc43d1371014601288d9016e000425e84c5125626642198334804b107c46c80ab016e014c00382a5098a12d412f831f121223a44cb899d0666266c1c68051122e009447a837f0b0101461c6800708aa037408b877305561d52023c29b008d0006059800101e602b446380db119622dc46b832d11a211cc003845508ae23c4464845f0f25000600086c1000e0a9418d4047809e014c1a84001815a23bc0008151007e0204017807f1786034c15e890c800303f401f802f00fe2f0c06980f301b6116c22a8c97008e013c02880a9000e00b429f84bd08960cbc19683a50362264c488895d1236253414d80df0592060c47c85ab1302021c2ca819101ee173c2ea85ad0bf201f403d80010961064622d8455192e0a3c0c841b188b603cc22a8c9700fe0cbc19683a50a9614dc29f85491386036c02880a9000e0a9425e8457059216ac04380a703ee0ecc48f845f128a33ac4a184730c3e1d2c2fe827703610ece22a877f080e1e241ab8c92874b03cc06d800708aa115c4ad894b132226f422f84730f2503f603f803f005e2f0c2a4854b01fa03c4069816305790d466898100857b03f40278053000e0cbc1968907131e040414d8d1281e702e405d85490a9612244058965007e01fc0178bc301e603f44b4815102c603c2079c03f005e01fc5e182bd1206020448a835101e633d42e885ef02e103ce48180810a9614dc29f8549065e270c01f802f00fe2f0c15e80f3000e0a9445f8969062a10e4200435192060cbc040854b0a6e14fc2a489c3083e25a418a8400824f07340e781c9024e2582190c2d3176d0b9e16b8bb6859308340534007931234fc00341278d1624fa050c0c31069001e05080070d1611ea050c9af13120b9c16480a102d60e9409342b99a4216ca093c98908aa11644c382e713120b244ac800710fe0424050812104a62624164803508aa11641d582b900be0c6445b81270b66015c5fe862106a2262c4698625122e025c68f800311d20e444938908824f00ac013887c82130754401400793120b9c22a84590212001c093889d11ad069e06b85b8824f26241738109000e14fc29b858701420b2422a845905720c6446a88d3119e15dc21383ff0f1d042622a845b037a04240e781c9034e2502084c1bd08ae116c4bc81c3036e2572003c12701421f444c482e70592256400380a10166009c4c48455021234644c9400793120b9c1648007024e028405980270fa225644928d1912e5001e09380a10166009c29f85370b0e1f444c482e708aa1164003832111ee0ae40848301131a32bc2e088cc864315dc3c7898908aa11641ff82b8800f049c05080910a7e14dc2c387d113120b9c1648959124a001c2bb83210f1d001e003898c824f02843e8898905ce0b244ac8455112e18bc440812712ee001c084898c800f073c05080b3004e262401e8caf0b82009c2d985d108aa116c22c83ab057201bc1808097000e03dc0d38948824f02844c482e70592225c31788810166009c29f85370b0e1f444ac80350a92115c21389750aee073c093887f131600f465785b30b82174444983bb12ce0eac474805f00de249c34683b3118622b2449c4bd098a32a44848041124e0ce243fc9251311049e050898905ce0b240598893024e24944c5412780ea009c22a8459195e1704093462f814202cc01387d113120b9c164845508b20ae40848301029a224c03a80970b8218bc657898d084e262a317c62f039e21fa466c0971a3e01d44758025123121f6464868b119d18be0e781c912ea1a2c4a345818a7e14dc31785811109037e02080de85cf26244a982e6901702e405988cc85cf0b9c0504803807a00ec4aa447b83aa06fa173c47b02d612f425a8449187e1e3c28f82e713891f46090811f12ed1b0605d887c8d1b115c22d81b686ef25443e8897082b3115c401868d06ee124440541279a2e0ae2050c0a11272262469f8989130623bc0ac81268d1b115c360880282b3115422c8333137205240ac815d0d1a261e18082b88d1b25644ca89a1135e271446c891d11f600f401380b70c4a04742e085b71a6607344be829512d9049e0be84b5097a147c61f89c5024e1a324c1c953131102864c489531312028425e84c5124a0ce24b3c45508b20ae44cc83010632347c469495385d60eaa49ec9c51ae22682492c4550211241e4d9898f07262432093c9a1137e10844d740e7824e039c1c5838d120d039e4c683931215020602080e7010123ce68388c58b8e025241dc2e9127920e60598c169047010402283b28d1b0b9c3c746878226037434646078bb6208a300c2ef07b9131e177880c87970bbc1f142e788aa115c34340df81be2f0a132c1150492131c13186010c11009601f802484bf115c22c82e6836b) (ReplayFast.packedGroup 6 0x2994504853503de23ca081c0d5020514f648080a28a6b282403989d885cf00f417342ad81920da20d3c11919ea069c2ea80050c2a0ab2111c2230d91148e01c80290b62176c3ed83dc87d30ba41d0812b07c50b1e01e8bd88447088c16389c0876304c468642c78b1e107c2c6868c84470a1c26484bf0676030419a82c718be151c29e8c4d13461b544e084210d960ec409880710a46261436c858f0b1a132c25f84b70a6a1b6c119864f0caa1e1c3ce87a10446084c2b184ef178a1bdc3cb880f07d231fa291c4bf096e08a429146db8b1a1cf236cc58d0ea11b562648c5f1382163c20387811792163c3a282770e611b2e1d0815f134d1b264d1893b084a270216cc2d918250c7e25a84c5063d1b062d88c031a0d070636086c9039a070458e46c98d822c4c0e28b2e8d83070c0e781cb16291af60e78d728c2f074c0d9458796fe280c1828b6c8af315e41b283670b0e0ccc1148296805f00fc01742c18536185c3098cb50581062e0c581a28d77073c014811b195d1aa608e81210246295a352c0d50c7110fe09883dc872f1ce412b879e854301ac1cb41e9803e00640f44181830210fa010c2a100420b32350caad048a2d6234fc55f0ab61574413443f887e1eea297ca7114be294c534852f14a1039e28480e68d1b19bc34687908187030406182968d3709cc6cf46998ab62052348c4b9096600fc022833e8d1b364c3be4685997e2e02340c7eb04ee1f9a33ec06900de08b233dcab51576144c56042158fea1f0c10a884c8cdf19bc3c384050ef519be20484070edd1976212842316f910fe3d3827b0f6106060c0843e8cab09dc388464f84f209d439e464b839e33f22d5cad5158608dc52c40218042008c11a449f80de01ac1ee445f88be099616e849e8307060c132421184220ca4267443f8f6e09d43d5418184f209dc3d2417f82fe06041eb843f0a4d06060c085ab06ca338a2bcc36706ca16aa23ac48707290e262ab8c7d08ea0e242bc44f789ee2f6a323c06d18d9175e06b85d6801b00346764643894a14c22cec4550a9e15322cdc4070b362e7c2ce4633825e3432317c5690c43153c2c1460d99be1d922fecba11a0d020e041809e8a5f0924343446588ca19ec306867c88cb009c01584e108ca17f4342446588ca183435044d993be28041c889fc88cb00ac014852e81f7136423240e381c603ea30fc54f183d183601580291b4914be6b1852f04791196015802d08c9182e1b78d628bfb07840fa45fb84923592017c02f17e517e60178bee88d300bc2344527805e149a0f2c02f03c916e60178c068b5b00bc67d40e9805e03a22d5c02f19b5165e0178cdc844b00bc112408f805e023a2cac02f1831161e01786328b0300bc5f64577805e2f0a038c02f00e1150e2a185828a570b4402844fb8a9215042a385390f65128e01782ef17cd0e6e2b5839a864300f4190400d84960032132c1c304c907b625181ec89cf214c295443d822210f2266c2d11a21013e105804e893710645e6412d825a04bc2c4448989fe30e21d5c3ab17690236262808c88fb2014003447b9a8610946b4443d81aa03da190c0bb064110ce18282bc87932f7433543b3896612e419c43a5808a01041ba8d2c804b060c012400d83f60704006437f980206d21bbc37707861e3c1dd877886ef1d943b083bf0ed50d462738c2108ae2fd46168cd3040e0bd46724333805e2eaa191c393182d0ae601382b88637046c06c80e48607147427542c9804e02ac2d842bf816602ec4ff42bd8166189212fc029004e274a11cc55904ae1bc4126410583860924131860b0209085644c839511321af40f5c1e10462067426e8b9503e2207c6bd823d04de0b740e5811b034d06ee0178bf10b0506c62838d4d19d20b920c8c4e51a6d063601780411839045e10c8d4881fb2db422f8b1081e7054c5a1402f8c9600bc323864f01021952073c5670b49037e2b38c428103078c13a8b9680c31574030407d89be11340ce8b9509620c0c0fa406389f635ba030c4090b2d00d61558b94805f195401787e50c9d00ce12b822f047100be0408baf005d00c60a98b98805f1aec34880810d02037c36a802f0d9600c41fd803302fa35da019c1351b461a92018c19d09c21aec03080310066018c5ca8c7b0d520ff4531837f1b320f74586402f8d020674270802f006a0dbc1ca8c7b0d52063403e8b9d0d3e1b24070c22f0aca31fa06fc033006a153c23740db89c20bcc18481eb19fd032e6058af0810f047c53640818cba19bc32a800f0c9d01fe03980ab118a327203ec6db090e1b6203dc043007e1334260821480a30a6c02b8611194a0afa027c0c31b1d009666585fb19750006012804f02ce0004498404f82b6009600088d9016a0094491815f12d1009602780250936097c0008007054a115422b807b03760a5447f892d126a22f4494839100a101ee02780250936097c46c80ab000214fc22b85370b0e06ec03d807d1216244448287e10aee20da03ec1bb0a7e14dc2c3849b04be115c23e8837105218341c880e7065e239a03dc1bb01c201ec489824912bd01ee0dd828d06ed013e02788d8804b236405b89a100fa236405a80ab11c60cb403d813105de009403f407d80f6009446c80ab00fa0cb4477407d80fa06ec04088ed11ce11cc470407d85de06ec14a807d010304c4177807f8a7e)) (q (ReplayFast.packedGroup 6 0x3c40608021002233dc22283b480230084284806901e2030404d85a309d60bbc62580bf0022027a04dcb8901921112034c0f100d20284010806901e20ed409c81311a06026c1f040c18042312c07885a30181034e00e82b680d331c401085a9050a00842d180f11896030428781f30316063c1b0806918a605a2034c50f01e207cc0c7841f004218dc2a0818b04b20bbc2d18c4b018214cc2848011029201a45f28c0d0372043c0e0803702d20bfc00f81430ade35840d180d30f262bcc237817716de17bc3e8848d0ba214d407b87b3046e17120f9c0210b4603c462586370a7e14242c682f900ca0eaa060c5091a060be406080a7003a0bf42ec41dd869a2e320d9c2110111063e17783e283170bbc21c83e283072dc41828a0682bb071c0e18af88293151c36540a5814a2aaa0a2c11902262942099c2dd05ae2da207ec119023e29c2078c0210c7d03b6177831c81430ffc1da409b85da0c72010c413076a104c010408d82660f72010c021029e00840a9808c811f02b405989ce811b0084287808d175210642848495175e159c17783dd02661694679832f065620a4180849f0ae60a14050854f0352354c62c81b901361bc410c808e8137026c37940a18ace160a04dc0fd1719023e5968b111556060c5ab408d811a053c010408d88320084047856718e602342a784951aa6026c0a9831c81370a14427408d8ace160c13380210b1a31cc2848289011a24f43ca80d0811b160c04681330bf20ce4050850b127a03b2047c021028a023c0a483b10639023e073828d10a500862098020804b144c5b540218042100c2c683b90a1e0ed4281856702ba0d041778cf107ba14240978c73004a02445d7809b01e20c340ee8273011e135c0f9821908521c1a047c6eb0dda1b9c6b586e4804b0ed42b3815d18e60bbc1ee812f0266043c197802105ea142421f8cf1093e140c180858d011e05a418984cf175e0a143d5818b004a063c0d94025874e00943c488270a9717b42f78c0317fa323415e89ce874f0e9c4f28c9914310e9e0b685ed0bde300c5fe8685142a0af44e4415d876a159c5d485030042152c0ae833305da059c6aa82830b49057628783b5175e2ea424f854b004208b417a80bf18e2159c0ae82970b4205842ff8339074e160c0d0867b0a9e2e440b681a90bda17cc6018c8d14821e9c2898a4882bb0bd45d4849f02620ec40ae85f91aaa0ce22a5c3b5175e159c5d4849f0a1e31cc116828318e21c2c010854b02ca17fc180887f8db6068433d88370b7f05b42df82bc8e170ed42b3828718e5152e18e863302d113ce27784f30e15023e29b854b0a92023a3d5c7ab0a8f02e42a347898bfe05b43c4487d8226047c54f46d5955e2a642898aa8874f1b541d34873849609245a74867954a2a5c1218a9e90a71064427c40109d5213664c8a02906b031c0dd4021804220d241bc9f5140e144c4ff4831906229aa41ac41307690f8e32383e290632a142898a7c8f132a4452f8adb15961e245634021804205944188567050a31ca418c021025e13ac1778434814b044c50180a5148913ae5bf8b430a262e32010c4130ace31cc14288250802143c5d48829127a159c63985090b1a0a1c1418169010613ac64983b30a9e18bc174802090530bbc1b44827942e02944f1402595b62acc6848acb158e009452f41a183422b4a1d5c089014e12e400e85d8867b0bec17a8400853f0c7419e82f505da0eac14f833481e3152c2a480f0859b142462e82cc8bab00e42ea406980de209a032c06900ca0f82413c06b07c1203e16982e116750bfe17f849490171cdc24387348db3124424588728bff1b642ff45c5946217144fb48059a362ba467a48038b82347a3f5c11f17ad007e00d801e8f2700a4016802713a9116e0d18ca708b51b6e36d87928bab00f42ea47ab865e1b2a2ffc7ab1496045452b42cd859a17fa3f3c03b00722a223cac0ed0a151b6e05c86da8f271b6c05e80b513cd125600e8d5c85f30cdc17482f8869b0d343ca848b0f25124e17a8338891b124c24a848d11751ede3db81c7039e2c3a3f0c7e116922a841248b208fc31f8454d824315251f86122824b163115de122824b16350d36248884e803f007c0a14345869a0d143ac40f181e215da01bc039006d0be6284833b066e0be416647db817635d236ac0b90da90e9e1d386d48c0f181c31c46d982321b6230ac1131b3a05b21d3c0bd0c290b260728c051a0d03be0d18023031203ba052c07301ca02942f78219074d025603980270b6e0b242e0821901291f463e88b3705a22cea3e8c2dd05ae2cca2a6c0a906d21b6a22dc45b0a991e2611b85fa85931e241644037807600dc50647b7960207245aa41d38086074c03847b393da171451046859a0e32344f0465d8cba1a12043c6a9010d1ec605b80bb13d101ee03d8d348f57046c08c811115151e9e5078a2d144e287c51482dd19591e9605d8b3e88672ad44fa843316711e266018d408ee71dcc5c182d716e51dce17082d316f51bc65178c9913e91b6e36d80b3017627ca36dc9e5016e2b42365c6cb143202ac4f240b18db61bc405b80b1138d1bc64f380ab14351b6e05980bb015a273236cc11f0226293236acc8f191628aa365c0b3015a2722364c2451ac918560578a1a801b044c00645d5806e28422a3c0af016a271a29ac0b913b2) (ReplayFast.packedGroup 6 0x28e27884ef0f39026605980ad1395015e16e82d716b9000e15c827b0df90006052800302be015c0a98001070e247449c83b71225015e001893d014a057c28782ef000e00b469f84bd098a0e1c1cf883b02ca3334180896d138a24e447d89950172049c099811900ad02560fe81fb03fe289203cc079063901fe5ff86a4808f011c0b640738bda176c318810108ea03744e840478bda17bc2ed8bfd008e347c23a8a12808f276c31889de8017297c4f48ab307622a42002cd35073a2f2a001c0050006002a012c34d00fd002e052850f05de11441b4830f06020f94095810f1a2a203409f81530016052437881dd0315002e5ce8387065e0cb4005834d05fa359a005cb47155e2bdc54280b9051100160058003014a059c002812b02ca0fa46c383e500de20c40af81a10232054c33d80d7106e01d436d840107ce21fc012813d060a17ac1358b8316a61aec5b9400b814a059c023800307d202941cf816502860c04052815f070e002c0d04047814a059c002c0a502a6057c36d83e2800702940af83d507a6029402383a1000600c40b2850f034204fc180830f000a2b844f48af715d62b9c50e82c1100500160d0802f037a2b8412f89e914be2bdc5698aeb15ce02d416080050b82046c56d809903b2342202bc03d0b66015c2f48611025101460e481cf0382069457d4005807a14aa001c50f07a602940a2813f008e0e840b28387000a20a405480c500a2000a018c0310801000e04a800313ea2cf459c8073145d02565038b7b16e201cc52440038f2604cc0e68095000604644ed8a79141601ce26680730b9a028a001c0490b6e000c2d885c90c32028c2668a3a812b012453d89fd147e046404a407f841a281a028c3a1073e0bfc2b58d7d0a9e0c342c140058a1e0f4c0528145027e059418787930602011c1d083d5000a29ac4fa8b3d16721f4408c80b3007a1bc401781bd00a100160b2830f0f260e841ea8005140e2a145bd8b71023200f41688441037a086c10f802f00fe2922002c313061e2fe40b2830102a60012094c29b196a0b0a002c7930742001408c80fd14a623f44ed8a7914f60e6c15e829b025217045338613082d00160e683a1026602e41ea82c702662ae44fe8b69057a07942e0803b000a01243098b29005e105c0e88b08828b011c1cf8143074202940b283d3070e05dc0b387731062046401486db0016060c0a28b3f167a109401e816f16de17b424782c483072e0c5bd8183084a0acc0b78299047e17b20a2c773028905de0a1830102ce002e3b98831023200a441b86db0016051459f842502ed002e5c18b7b084a002a0a2c1cd0a260b1c5b94047814a054c02341078632343a023c0a502ca0f541e98387008e2a4428781a1027e041c4f28ab114aa18c42ee85e117fa172c30e814502921534187832d159a133456741458c4a0c0441480c5191a2862083cab313d202d412f89e914be2bdc3188111039a17742f0852305ce2ff416e8aeb0c4a041c57340478a1e0f4c052843b027e0e1c0a280a9016602e40a4836913be2784196830f01ba27c402389ee828b02940b2850f07a610ec09f814488eb17b42f785db17fa327c080443b87c602e43d24145870e05144ef83b713c505160a28387076e044c0b685ed0bb618c45294145814a2a1c0a285bf06022e6420043e383420e1c33d86d5076f044c06e8606876318c45fd86248757037431c43a783e635ea198c04b06620e9c3f28d8b0e96121c3a443a78f3a1e5c39384750ded0cfe33b83990cd10cc639a871310160e54372425984321eea098ccd50eb1029627580a505de0f94098812b025e0e1c5798a8116860cc405c8258814b02942754331950218c4555431d817611ea043c119010d0ae613a86548207044408141e581660ae20d9c4ef18d502be2c781e4814b26e41ea83d30a1e2e6c0528041074202bc0628331005e20a41998bbb0a5a0c040de89bb16862d5c5408b79157e06cc08d802902b6280c05a86250b8232bc5c640af814a0e841cf83d305fe0c345dd850f00922d0c5228b5715022de4057811b00520c740ad80cd060204e218ecb4316ae072c5798bd905ae2e32052c56b07a6029401f80c5065e0cb419983b70a72160a0d9c0c5052e05a418b81b2820b2aac5ab8115020902961c380a502ae056c14f40a5948a2aac0528af3029e22e455f430d8afe0f5407542ff897e132419f42fd8a66361215bc78f09ce224214fca031502291414f8aaa820b2d5c555810516590a7e2fe8630814b052457980a516850a361228614851318c412cc5db0bda346a012cb71004a2ce2109c24504862a52108ccab197212dc14f420d993229220f9c1cb0fd50776413854b02d9063e51c82d7146d062e50e8c9913d105de40785f482872e0465b8b4482732134522409b8db2026a07bc45908ae131425e85d881e312cc25d8212818300a45dc404b89a2135c37940218e4e1b8c38a8be10df10046010863f076a03c421d8011029a04bc1f082ed0b4618dc299850918ba12e45d182fd009634ec17c841f00ca16a467780a7069a083406040f1804218fc008812f07c20bb42d186370a66142462e84b917460772060caf7168e2e3c5578ac116f602e4191409b900e21da034c72b0dfe30a439f40118022008414285a8802303c403480210b46143c00880a103160be462580be8023)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c08d811f14b507be1ea83d300e107ae0ce84dd03e905ce1b8817283cb0efc1c141d789f2075a0eec889198220720ecc11301fd075e2ae840b0b3d074e1b68d9083a3206c44241c1845e08e20d2c56104820e220d0c48b1965063e2b282ae831b09e4617418b8972130428f41838a7215042c1417b864e36b2047c08f01562872088c1110b16328a028c1cd00a105de00382a5063d056e56c8a5d046e2b1205ec0bd0e1d05260ad865d0291056e32e8aee82b30ca428e851b1a49053e16e82d116e9052657a842115d9033e28d80ce828b08c41374143970a2aac1c88b78827302ec34340cf8a3a033a099c0dd198504c63d081298e7209dc3a640c381861e82027c04f0f41049e388864f0ea1030e061879e820b02b429e40ed8ec222ac3bc40e38392117a069caf3170a108c5c540cf8192020a061c74d19821ce205fc7a30ea21cf4007876c817b1c0437d800f0df902c60c782dd05a228f2054caa7155e11cc54b409d85ae0b745b3407d85de1492018c2ed01d900161e983d5000a00c403e803100021e3203ec6650b0101ce01f8045066d019e6d7826d03c21b82018cc090061012e27f8492806300c400283d507a6012c2c082270cae19145f08648809700c400283d507a619e42c0403180020f4c1ea80050062105400083d307aa00140258030809f1d3413c870c8097012c05f4031806219b411240318f421d343c1870d04f2166a002cc09000a1494002800100ce01cc02780010062212c3f28820806300041dc807d0fca00c405f8b7f168602f404e816b085602962038782813b0e1c5798cd50c2a0e7c555407d908202fc42b84070b15019e002800100e6013c03983d300020ee46cc806700fa1f94052809d04e60a5c0b5815f02b610ac2018210813b166c6ac87c680fb1a8c42b8333080e01f42cd406782f60274033874c814b1a74199407d8d3610aa033c7e50f6a034403384e90e46351c13980c304a635ec0ca8d3680cf034403381a91a12328421284a904e6030c1298681106608c4231400587a60ee41c38341000a02a405884ff17c600c41b180bf1a0a35f405280cf0fe61f044328849111622340f084f500f9033e06780e30f5a1bcc3e580d30f89038e27081e101c6041445888b505e6113c6ca4105806a0aac69487f881c71fb4436886b10de034e118844d0d3102960528b4316da034c44387bf108e1fc435781eb1719034e0528573085a02e406987e503e618545ab8aab04ce0632069c8551079033e41f87e90f7200d442c40b1800a02a405880bf80622e6a058c34109fe341410a80bf0f7a1f2405886f2817f085405f80cd8ebe00d43cb40bf8fde1ff440480b1855634a2054c34107a615cc00083b906d2033415680a900622e6c03980b1017e22cc3ff888f0f9a21c4118858b1866164c063c9b7102902fe0528b4314062bcc3fd87c703de1f941d340b190ae029442e407380021e82002cc37068200041dc80051b361e843c680a50f0500166cc834107a600041dc800500e602c4052885d04ee20ba058c85704ee20aa052c407085101ce00083d3008e0012027c85d0fca20ba023cbc9173a1e62002c81110c21b7c3e781e1172e09cc14b835b0665000600080050a1e0a3c15888f1138a056446081651371007e4ff899f15da29f45a9831b1615002e68f85c71a81001600f80050a1e00040278bc7051e0a4c1dc83870016324c0188af316ae2cb450182bf023e00ec0e18027008e0e7c039404796fe2bcc66a834516dd002e2878001009e2f1c604828505260a3c10b83b9070e0c04023839f001601ce082868916ae1c8412b87368017054c0b281670015011e000828f05260a1460480c3007e011c1088cd5121e02fc174822507aa0ada023c3010a1e00040278bc71812085c1c3815302ca059c023800b8bfe028c05884d3067e145c3d8800b0a5e05b401485f100e61af454f404785ea0e8c09583a1066a083c192867d014e361c31080d2800b001400f800105260a1414783870062011c1cf8b7f15e62d5c5b18aab01760a32023c0311736302419b83a119aa2dfc09887910eca1df43a3834b15e62aac3f2862b1aad0016000850f003e0bd400282a10cfa0a4c147838707ca15cc067839f073a0ecc19c80a5008e031c0b381d30209011e1808cab0316059443e8046819f0004287801f05ea001433e82a107ca15ac1808293051e0e1c19b833b008a0e8425984bf014a228c5c880e3106a17fc02340b586ea0fd2058caed15521f8415f8614808f02c4023800a814b13042598d8880970dd46cb402589a6146200fc0a5004a012c0a98001029e04bc00f8387019d007e28782ef173630241a08387092a007c69e829f065a013c17e8bc71a3a11bc198404b814a012c000828f0169033e197829e816b0bbc06781d3070e0f942b98104814b0094025850f00020bbc65e839f05ee053c180852d0271012e0a9802580960094000829305de033c05a812f014902d628782ef197a0bd41c38169062e02d41508abf155626ec57988b90412291205ac2ef019e02960e980a480970004095804105de08940128293177604ac02084a303ae0e8c1d0848305de143c65e8341042e05a418b814108da012c2798518804b000428782ef197a0c3c189813f0602033c052804f03a633a41ea8b9d08da0092052cc090682085c5e384d30a32) (ReplayFast.packedGroup 6 0x29ac06b829b01661ac45d983011a1e11e2089c14d022504ce2f285db0c4e17b412f81b48233059c5a141138c6229aa041c24902263242040c301062a0c640b18b3f167211e453580bb166a069a03fc029028213fc0414079816606f4360402996860a840148ab502d601fc54c8b77008204ac04040298536107c01486b713ea0ffc1fd816314d627d437586ef0dd2324c2c58a2f00f20c22014c07f153205441ff81330536107c0928029023104ce05980ad13ea324c51741198232059c4fa411982de17b42f380d700ea1ac409d84e303c207c2014c0d700520a6c0b583ff00fe2a64020841f033208dc0cb8b3102ce27d405980750d622ecc08c803b162e05ec662411982de17bc5b785af059e0a9c14c82b3167101e608c807880ff05f45a18133167e10e45a08431168a0e34569841f00fe05360a68163053e2ad2099c2b51686058c4fa82b502fa2b4c05d81131686107c0b785ed0bde176c5fe82b91a16025c59c83011a1e2cf40998b4506460ada099cb43029a10bc55a813316810ae65a18075056f053455a42b582fa2b4c05d8113083e25ac53580d502de2ecc2f685ef0bb6174431c8879087a0db466c42b1991a28ba03fc17100fe29aa157c32d145d0a860be8ad28537044c08c8a9902a32eec53540c982a22d0a041c96f01920c44175808309ca0ad214ac1c3038a2d6a13bca0513d2108c50042618e7606b438741db879e15ac60f8539104616240ed852506ca0d9c19941db84ee0f3c2c481db0ad6307c29c882304d202042dc826084ef0f3c2c482950f5109862c482950891097e029816e831300240c48bbd1add09663cd800f0ecd077651282491425075e6048413002207460408442836f161414d41a589c207c20d0c27301cd04e627781a081c72f743cc40bd87de10ac214813917a9028608a8cf904c1022e1af80650116309c048c3cd07a21602045c35f0116309c032408b88721492032c065010205ec05083fb01da022c05f80c301c60fdc12f408b80220562032c17b010210bc21c8091017a019405f85a305f2029c00e808b059902f662580be81230fec040842f02f6164404881fd050202f444a8b64817b16440bd809103fa0fec07680bd03ae097a048c081087202420bdc0df07f60ffc0d28069079e0ee40db817b0ebe1db439e87510ef60fcc1198d6b114e049c3cb8c7703621e720bdc0e302f6074413b874307ee1d120e8c73107ee1cba071c8950ea6038c3b141b7834a1e840d287390fca1d320d2c08107b20f5c21c8526810301a4040835f08263152040c081017e01a404083fb034a07741af8c5508221dac63181d110890696034808107f60ffc12f835f18aa100c2c581a481b7008c0db408180d2360c0348081086202461138524810301a414080810122111a040c4310b120a3c292406980d202041fd876301be097a034c0db00d2056639c879f0ed2003c3a640698102302406d808107fe09640ac8c4900d105660ac82a1189505662098cd10b5209cc07680bd02b230bc39282ad801e1c4a12cc08101b6334412c40db81be020604083fb0f06036c04083fb03671d145e9873081b702041fd878681030ffc04080db0eb60ab439582770e7d036e157836f01b606cc39c81290abe08cc25641b381c60fdc2018c55068234a45e982ab0e5e1cd45ce861f0e6e06cc39d40db855e137c3a684f101c60fdc201874318aa0d04373851901b6217a157c72d0e822f4c3b4408187fe1d7c3a8876d0e7a02fc119836f0b16100c62a83410e4e02043888c771a521e7415581b10f2d0ab6670872a8543100c2c541dd83ba211a14fc83913e9069639f872b001e1d720acc7290e9606943a74007800e0562067c007019d0a6e0038cc88107001c041428d800e3492075c00701d50a260038d2a84f7001c244426f800e3392044c007011109ae00384ce84bf22943c242598ec21dac3b4872d034a1d9a129c4bb0986147a120c74319821cba0d2c4ef0916069423b42398e8a1c1439889570f0107562778da8838f2f4c1d6874a837f15740e9417b89e233842cc855d0e5d05de39387a304ae1cf20a7c17b066d02460bf8578811f0244047400d81720032090c439098d03de16d814e81c714a45e8409b82420dfa015c02b01c500b60e385d6800f26e40af8165005a001c4788167089624e44be894f11f60c6c46c402d851e001e0b280070136059c01680f718ea06fa04dc4bd096a14840ea400782ca001c25a8c2308720752003c16702ee12f4016800708aa12d422b851f138a268446c847d060a026a0eac007054a119c4e2802d08aa115c27e81d48137026c43a41d5805a115422b860e805b14fc29b8583052226e40b2802c800b0f3c00241bf8a7e15242a284550a6e116a016c02d0561042600283dc805b054c01640f7800e0a9422a8238805b30fc016843905de0014046402d987e1a2c22b845901ee00142b7810902ce07540df8007005a24e44d088fb123a236408c82d881ef30fc1e7842f01ed08fe02f805906d108e64b18d790de5087e5af842716c107ce433824503e5086e1228aaa84270ea46774211842215642af87a284231cec2a9873c841f2c944398aa4841b0e5c39140fb81f6199a104c4570b1e0bec64241ff800200420fec0bd017e09ec13c872883e7092c58f411f84b21f5a08dc57704262a72043c0870d52)) (q (ReplayFast.packedGroup 6 0x2f2200ac0490026009c2048017002a0f22020c409094e038a00bc0170806003430680c900b1005e3068013004e102400b4027801a198200bc00d0c1a032402d801107962e1a006c05d007e0044013800d02fa010400b8045075e10e41c380130086198c32f8af3165a2aac05688b90c2a0d7c1ab8d57049633843ad405d804e010400b8011008a0ebc21c8b9a804f01140208017075e016c02f80d10092004c01380450082005c1d783b900b300441a08428804f101c33140178806004c0218bc7079100562828045008631e2009c01301ba037c242801106be312433586710ca619246d5866c80270374008801306b2011401f849b08020172009c045007e126c604805d090a004402c8013002e017c1b4813f00f20c0418784030a060dec03980150c1a01ec01386d6802b163400980150ace08d42ce407b80e6140c008805900be0da41808045008601fc31e860d004e220a039c5030022016402f83690602011402180730da2026c31e86d680e7140c01386cf0d7e01cc36640278cc200fc00680110682011402084d9004e02ac68f85c100f62e94359407b808a010c0208b27015218f407980f7091e34e2039c48701e501766048661070e140c02280410285004606d866d00f60044039840300b6016402e805f0cea09cc3fb407b80f600fc06d80590086017406b8095045a00a206bc07b0c91004606d8045007e0cdc33680eb0836004402480450082142406b86610cb20d1c5b98aa907222df2079c045008601045bd863d072202a2075c41300e5039610c802880f7011401f807a81bb016c02c805d00be19d206dc045007e053a06bc045007e124a068c3a507c9032606486b9077e1ab2064c3c307761b1a04dc6c507761ad2047cbc7083902362b184f681070dd42c7856b0b3901fe2748bf880f300fc022807318ce08fa037c56502e501560148b93158d014e0e581cf0a2d012e10f8ade80931d1c3068049175e1e443f287328093012c38380490e8d012e30681a10e8e1c1c3c88279009330bc38f400d809228cc1488a1d009228cc0218a250082284c141828f146a003401440498086010450981dd0096015402480531415012602a804b008601040ee8a250386284c08a804902aa052c50e8a170bc60eaa024c9cf004e011451f8157011e012416b8a4880930154021804103ba28940e18a13022a01242da4055802a017402a81a31445015611b8a0b02ca2912025c0411426011451f805b00be0e1c1c883931486291c21a80411426011451f839114860e1c02181dd144a070c08a805b00be012c30483e10ae6098a025c045147e29041698043008207743208a130726291c1c88a43144a070c08a804906422edc50e84370d2e0d3c1a4869d00961a52029c869020500be01d8c5080532d0c014815f15a500a603f811900a62d0401489f5005e04bc5dd8a9900aa2cc4037807907b901be0298b41059e0bbc59f864b168d01560298b41005e2eec54c80dd13ea0a6c014808d00de0b3c17782e900aa2cfc5a3863919fa07240e2838715fa2c5c0c483b4805f020c4fa8071026a014c5a0829b01362a64017808d05de2cfc5728432811b014c5a0802900f20232017cb3114d627d414d8071004e026c54c802f01062ce45728625054e33b401c80d70ba6177c2db850104aa03fa04dca6b0106014c5a0802912de04ac064809b16620424038813500a62d0417782e9167e2d1c59e84330d761702064c053168204ac014860d07ca1b0c1778cb0813704ac2bf80ea810727d40298b4100520bb40418a99025604246c3408380a62d04152802f053600a404183b5070e026a041c05316820bb41528071005e0a6c0148079093e02343198b3114d6026c0648083162e2b9431283011afa0acc31780da8193037403a85dd0bb62ff42e885bd0bda189409e816f080a044204dc07519360dbc1c0407981ba0a6c1c38055020100be0178071817602cc0568b3f13ea28bc04d8b42805f2d0c064816301922eec54c80dd053627d402a85bf00a62d04064812f005200bc31c8b3f070e180202ac5db00a900be4fa865f0cb600a43b2802f145e01240298b41019204bc14d816b06820d0c1a380d100f21da403e8070805f032414d8029005e2cfc5a1876502c627d42df83470a4a1da2017c053168204bc09a8029005e0cbc5a28b430242127c3b2863f17321db4203876281932014535409b862a324a02ac5ed01c9014e08c89f5016603cc55a8053168605945358055084e2cfc04d8cf50b9e300c19782b081370ee423c83bb07820c3c687832f05d62cf451782b3053202066638c8c80ab29ac06b807501660ee414d802912d62ecc092816f0d621adc0a0837d0bda17c42718b3d0bce18b416a813b027a06d40f0823105e60e3c32184b080a7014c1c38b45071a2a64677838b167a108c1dc805513ea050403fc0f3156901565a284230536014c1c3838b167a01540b785ef0ba20e3454c8cef14d60ee40648ab519ea11e40838b4280ab02ec05682af167d014e5a28423053600a40298b3d05aa026c0da80bb016618a459f89f50c3201fc2668b3880a72d142118b4300a6054c55a405380520a6c099811315322eec53583b901ae05044fa805500a602ec07c8b3f00fe11e202ac3b900520a6c099811315322eec0a089f514d6035c04d8bb300aa11e40408d0e8283) (ReplayFast.packedGroup 6 0x194428680110e6e15c407684090c6a22843068031054a00ba001c03b1b4e013466081c70006141c2b880ed0e82102431a83bd06da0e0466f8491054a1dc4016874880771d3c01e803b0f4500f601e838709a61d3c5d686230e1e2e74279827303c61e6c39d8cff04c2023461a82710406081416b829d043a020201ec03f007a1e3c3bc874f00861e141b88bdf0956063c39d4043826a209201fc03d0f1e1de43a783ef0f0a00fc6c6827f0e7609c4387403f8ef21d3c2b6879b0e7608cc0f3876a807b026c3d1874f00772f4c39d403781a21ce2018c73909221cd2017c771005b14e42a0846f19d21202015c2590e95008e60787a0803f099c1348053015500762028557077e0e0c05e401b819a1bda00bc01700e630c414580150b1201f4604843e802f159c5e78017002a006c01f858900fa042200dc2831861005e00d8c3104e6016c5d78017003e007200bc01504d2016c2b38bcf003603ec03682bb021e01ac61882730a4a00fc0968589065e00146388379065601440d48017080202742ea815b00562f6200fc01f0e022efc3a0401f803e1c245df8748803f118437f8bbf0e7d0076395872d08c21cd200dc015186d005e389871507da1b8a00ac015050a30c200ac82d00360a4c1158229051e005c1138bf5005e0054067805f03061624036810f0256038c19e8401004609bc103801d00720a1401b879307ea0cac018801f01322f6402b80b1059227ea00fcaff02ba2d3200ac02f00360a4c1158229051e005c11382170096005416781830316162412982a30bf20bb42008063188206e40d48a6100e2064c021828502ce007c3d88079007600f45658adf00aa2acc56d8a5f048600b201ec0fd17b100ee01e803b165101e60ae8295163d01c629d854280970a14025402383462e4c01182b31881012e149822b04520a3c00b8227007200bc024804b01c631040d48b0514ea2d3c11b80208073000c06e403195aa2b2452c85ab0bf62a32017c165003500ae05c8070803b132c044401b8456089c03c802b0036308406f8bf5105a027c64980cf003a02142b78dac8037185c5d8801b06a2027a015c0e9050a037c149828f00f2089c287857302d23204018806d005e33a45d8819108e20d4415d85ff02d200ac0498039028e2b640ad86c9151d024e4fc89dd13d627dc06a8237014100e63db8d23007226d45aa80d9161d00e62f8861b093a126416e844d16a20364583402b949e29744eb8a6314ee29fc01c80b3005500be06f803101d20a3c149807902d232042ff8285044e143c2b980c908ca360407180e118822e4c3db80eb0302280c04980cb0fd600bc53740cb8fce2bc457180cb04c900be0498d230fd617c45aa8b5116360b7401740eb96962b74581897f13f20c6c53940e380da0acc6be80231a7a0642018c07901be03a4149816919020a141158229051e089c00a805f0bf20bb4018806301c503a614280df045608a4147801700f2089c677812f0c66017c2fc818b00c6058460d80e3976203242c380e190321f4c3f1818d1025037e1478588802f005c2c44079851e08ac11480790b1100d601a879681bb049c39482790df5036e3508b6481af2d8c10d8b5680bf017c2c440d183e6083a001c003024d032608d8b2302362a8c1248b4a8143091405040698a1e01a2060c069088502de1878069197901de1058d30806b00d44168076812f1c9c0ce86f680ef025c05b8077023e218203bc7270dee02dc03b836f072a30ec0ef87df090e1f743ea80e1173a1f6205bc727012e01dc430836f0f760e54248848710c61d2c2b4850708fe205c07082cb10a1025e393807706de11742268231012e1f3c44f86dd09ba07841ca8b9508c630cc15481cf0a6215d4123881f018208f204bc077006a0c0437b8d4706de1134118853103c2067426881eb022e207c04b85c30c0609f4123846280ef117410a4035819201dc22e8215006a1aac35387bd108613740ce823103c2034461d881f039a02dc07a823c816f07840ce84dd0b6e17040fa8097816e025a068c36f05c60b741c040b780ea368a01ac45d042a01dc01a845d042a0aac26d82f3019201dc33f86831aae320c1858d2901ae066c03a82e1016e3052064c07701920e543e140c988c21d7a03bc7ef0fea11843f780c90fea136c15582f319060c1c45781c9016e0b8406d807703da17dc06840db8fea0aac26d88af05e60c1c05b841f0d1e1a4c288835301af0dbc1558385023a0e02068c18503da067a064c7ef0fea21ec40040a5818a029445940c5880e0122057c54f0ad2315c3178c1f05ca316c13380ee815b0d7c61340ab80e61494224822b0452005a054c1e10349026e0be80908113130c25d80c50111025664487db0a31003600681d0812300340eb408b801a022a03fc00d01210196006806480f700340bd4079801a07ba039c00d02fd017e00684a280bb00340dd405b801a11a202cc00d015d014e00685b8808b00342d64043801a03a201fc00d0b2d009e0068224802f00342ca4015801a1602009c00d06650046269844f09de122c23b86890aaa356c2b0801100a6145409182f105be12c42dd81f9030e06ba008c4ef0916075466b8514801b0054008835f0cda004c013855d17a2003400980170816198200bc6630806004c022803f05f61a446978657174e0824324866b04f2))) (q (q (ReplayFast.packedGroup 6 0x368409a826d185209cc37c8bad00e61c6c037871c80130124000800900361ca437282311b4204d4311872f0aae05cc03987308037000402480090052006c31180308037006c13a8383077e188c381402980022eb42b983770705006e00d8bad005200c60f28742805307946a386ec803708bc0338257045e156437e81c100960932004c273050a09fc0148283050e006c2ac822f04ae25ec56d8009017205b42f785d104b608ec654824e80371ca461786fa800b1c943a78c2f0e1d000601a80310e7a1c9c37b8039032a00cc3d18ce9000a08bc00d854f00021d446a38273024e06c4078802708d63404041403580621cf439386f7000a08bc3a880071a8e04d401a8126807300c439380050e7a08bc0038135173200c439e80050e4e1bdc3a8822f000e04d46a38127006a006c05f82e5004d00d601883fd18ca00f43b6877b09d200fc3cb4005806200e401880490e7a1c9c117878700de1dec2b58005187a00d201cc7a3042205dc643876c806f00d43c340318b2200e40288049006e01040218729045e157c2b88743081200c41b68740808700dc11880490fca01042c885710e5e1574204803106da0152020c049008200dc5ee8043080613d4030855b089e011c3a186ed046236446d0836b0da5011e0218b9902a62e6a021c04d0073012406283c717ba00e4020c74b0fca1cda01cc4af0fca24da01bc7150fca1c4a017c72f18221cc2013c79d0ef6079c3b6401f82fa008a00ac01f002900966938014801f003c00a40238a1e030200bc017002900861af8014803b149400a400b83b6002a00cc08b00c500563b480150f421d3439c81290abe08cc3c5836d008e1dda00ac1590e722ebc3868c290e99003e416828500022fa400a800f00b201943af400f844e0004007801500b200640c680650dfd0066032873e802b000403f82930159003e00a802e80170f3c20880c0801303f45dd887c800f1d446d086f68003002c0008009044e001c010818d00a5000600580090002100c00a82270dfa13e46a2874e8017001c3a880070dee001c00482270e4e00540fe8d468013001c00084030016018c0078019003a001c3ce80a309a601241478285042e145c26a84870ebe16243cb80051ada31c400480d10e79007600580630002100c024800f051e01045ee8775000a162200cc79917ba1e82007c00f0092000420180190e9a0f6c25389368033003c024800108061f942548b9d00ae04a2007c00b00c6001c14782170ea21bdc3178797012e02a2005c0070092000420182170ae6030c108800300160f9c667808f0e7a1d443938177003a06ac007805e8017028c09c8d450f39001e6048217050a2fac0118001051e012400580250032001a012c72302721c8200cc55700920efc2be8573041a095c09c8736801715cc5f5858d08060a4c6938b2b184a08ac5d88419004a0344035821307be043400c81e9014e0a24005807104ae311c38d40258e5e1cc400e87128047008c1138baf00c5008e01180150e1e1cec614874e8047018c1428beb051e162400281ff18e22ec401b400b94662b6c58f8ab7169e03f4100892080030a142d48000800f1ddc09c877480030a3c14980010092002c00a8023004a034c0a4816502ce021c13b837715de2af44d88075000e041452140258002009c005402382a60ed4069400b8002008c0248285052613ec1ef8c710216034c0a480430c8e059c18082f50626114c346803903ee14344e0828d0015008e0248001051e0a141498217009e02043378023084a01dc17d806d07f20dac042877b0ea200942b282330c85021627880248103036c036873880ef19bc011842500da035c068820700ee0bec2c783e7042e000c01284ed014605d4135862f06260c0a036c73d00af129c397404f95be2a4456d808115e9009e00a83b4800301240138005011a00043cf808501121da43c18c690f41009e0468085050a0a4c06981490086009c03680b702ca04c402a80571505009e1498149009e009c069808506aa1002027c293050a010c0468085051e162402780570c76018a046c227010a0a14049835908020232049c293010a088c66a827b0801023601c8b62811302943d04065803e02240be8af3083e0d7c2228b7f0806104405d83f10b16311c6228c1706e62aac5d98cef150101660af8064803f107c287801700b205f400a8af302e217cc302801f15e600a405c829716ae072c110828081171e8c045877901120fdc3b5408b86be01640be8411088902260468089011605e43b1876f1136339c3bf408d811602245ce81790ec61e046738c4f0efd022e0bc882d0ead02266af8784810b0bec05a4081848a1cf4204872e807f113401f407d8ad2160a03cc285005101ce20c85a70f5d01c63aa872b03ca1c5a035c2390e3a095c3c2406380761e7a02fc22f04763254128405b875a338202cc17d0115015e28784030182015c06286f709a61c9c3a881e1028a0fac67f8b9d0f39015e604805080ab1d0439687e50ed9006e3b6801b0e4d014e37e87110fca1bea017c02f0e2900ae0158736801728140058a4680a31e1c026c7450fca1cc2025c1ad0e95010e5b08b6508462b7a01fc36d031d00f617d850d00b100c66378530805f1c9415687188007000c05f402d8a1a1bea001c03b1b4e100c026850f0366000c39681fd0c9a) (ReplayFast.packedGroup 4 0x24ba004c00500060004002801900121cb4005805b0ecd002e00489ad173a1d82004c001000a00642a983f70c16318420180090aa62f04269839900b611dc6ad801103f600b2004c241173a00aa003c001001e008400e4005800a000400480070c3e004a003c00700120004006807b0016157c3f2822f00aa031c3a2400d82fa0002005c00700120014000861f000200bc00a4007801200142a78001083e1db439387510f0e08c41b7800702fa04dc03d8af3137626dc0b88d910bda15442ed800b036e1dec5558cd903b10026002800110b600243938751046202bc01340098002216c00d8001002a05f42508403001230ac0118267008900160068005000200540098037002e304400dc7430fca1cba00bc77f0e8a1d8c3b7844d037d004e39387190e360fdc38e400d800205f400540058002005400283cf081a007a004c1830ee10016000817d002a01540028771081e30ac29c8541001a0d841ae805d002601f414b869f04e62f02002c7970ef61c9c3a8873d089a15940e9400180920004004801b000a039c3a7803b0e761bd41188da1004a04d43bc807300de1e12002c01b04e609fc00286e1185e1b9a002c27f050a09cc0028d47002e039437e401b8e4a1b8c00b8baf01ce1be410c80788013000402480090e261c54371823303c2)) (q (ReplayFast.packedGroup 1 0xc04880008007001c00080050032107c26980090cee19cc3b687270e7a08440bb8003045e0dbc298838304ba15ec25283b9078a125c0be809500d2) (ReplayFast.packedGroup 0 0x817d000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16798 : (runProg 6 (evenMask 217) (s16798,get4 s16798 0) p16798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h79 h91 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5402 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1146,(R (R Z6877 u64 64) u128 128),Z1146,Z1146⟩,(R (R Z2395 u106 106) u126 126),Z3503⟩,⟨⟨(R u65 Z206 65),(R Z5756 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,(R Z2661 u116 116),(R Z4186 u86 86)⟩,⟨⟨(R Z515 u15 15),Z6182,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1924,(R Z7518 u46 46),Z1924,Z1924⟩,(R u117 Z2836 117),(R (R (R Z4927 u15 15) u79 79) u106 106)⟩,⟨⟨(R u96 Z804 96),(R Z6594 u116 116),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7841 u64 64) u128 128),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R Z3099 u116 116) u128 128),(R (R Z5031 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5469 u91 91) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1207 u32 32),(R Z6957 u116 116),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2459,Z3651⟩,⟨⟨Z281,(R Z5783 u106 106),Z281,Z281⟩,⟨(R u65 Z1700 65),Z7259,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2722 53),(R (R Z4381 u93 93) u106 106)⟩,⟨⟨(R u4 Z564 4),Z6298,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1974,Z7599,Z1974,Z1974⟩,(R (R Z2907 u116 116) u128 128),(R (R (R Z4947 u15 15) u79 79) u90 90)⟩,⟨⟨Z888,(R (R Z6670 u64 64) u128 128),Z888,Z888⟩,Z2224,Z3257,(R (R Z5053 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5528 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1343,(R (R Z7026 u64 64) u128 128),Z1343,Z1343⟩,(R Z2501 u128 128),(R Z3914 u91 91)⟩,⟨⟨(R u68 Z365 68),Z5861,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1788 u39 39),(R (R (R Z7397 u64 64) u116 116) u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2744 117),Z4599⟩,⟨⟨(R u78 Z634 78),Z6358,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z2030,(R (R Z7681 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2937 121),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106)⟩,⟨⟨(R u4 Z976 4),(R (R Z6708 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2253,Z3375,(R (R Z5150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5583 u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1417 u32 32),Z7087,(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R (R Z2581 u58 58) u178 178),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u65 Z418 65),Z6050,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1837 4),Z7461,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u62 (R u53 Z2762 53) 62),(R (R (R Z4904 u15 15) u79 79) u86 86)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z6450,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u103 Z2065 103),(R (R Z7790 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z3013 57),(R (R (R Z5012 u15 15) u79 79) u106 106)⟩,⟨⟨(R u53 Z1032 53),Z6767,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2292 u106 106),Z3427,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5407 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1158,(R Z6899 u116 116),Z1158,Z1158⟩,Z2407,Z3585⟩,⟨⟨(R u65 Z213 65),(R Z5765 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1637 96),Z7189,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2668,(R Z4279 u90 90)⟩,⟨⟨(R Z543 u91 91),Z6210,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1948 u46 46) u166 166),(R (R Z7551 u64 64) u128 128),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,(R u117 (R u103 Z2846 103) 117),(R (R Z4931 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),(R (R Z6626 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2191,(R (R (R Z7848 u64 64) u116 116) u128 128),Z2191,Z2191⟩,(R (R Z3103 u116 116) u128 128),(R (R Z5036 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5478 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1226 96),Z6974,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3725⟩,⟨⟨Z334,Z5802,Z334,Z334⟩,⟨Z1726,(R (R Z7282 u64 64) u128 128),Z1726,Z1726⟩,(R u53 Z2729 53),Z4510⟩,⟨⟨(R u68 Z580 68),Z6322,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u103 Z2007 103),(R (R Z7617 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2921 57),(R (R (R (R Z4952 u15 15) u79 79) u91 91) u93 93)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z6678,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,Z2234,(R Z3261 u128 128),(R Z5068 u86 86)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5544 u93 93) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1349,(R (R (R Z7036 u64 64) u116 116) u128 128),Z1349,Z1349⟩,(R Z2506 u128 128),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u68 Z373 68),Z5974,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1799,Z7414,Z1799,Z1799⟩,(R u117 Z2749 117),Z4618⟩,⟨⟨(R u78 Z682 78),Z6382,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z2045,Z7699,Z2045,Z2045⟩,(R u121 Z2942 121),(R (R (R Z4973 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z986 4),Z6719,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2264,Z3385,(R Z5171 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5676,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1439 96),(R (R Z7106 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R Z2607 u116 116),(R (R Z4103 u15 15) u79 79)⟩,⟨⟨(R u65 Z427 65),Z6078,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1853 68),(R Z7472 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2785 117),(R (R (R Z4909 u15 15) u79 79) u86 86)⟩,⟨⟨(R u78 Z700 78),(R Z6478 u46 46),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z2082,(R (R Z7802 u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z3027 121),(R (R (R Z5017 u15 15) u79 79) u106 106)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z6792 u64 64) u128 128),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2306,Z3443,(R (R Z5333 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5414 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1169,Z6910,Z1169,Z1169⟩,(R u103 Z2432 103),Z3633⟩,⟨⟨Z228,(R Z5773 u106 106),Z228,Z228⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z7201 u64 64) u128 128),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2677,(R Z4310 u90 90)⟩,⟨⟨(R u4 Z548 4),(R Z6226 u116 116),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1963,(R (R (R Z7563 u46 46) u64 64) u128 128),Z1963,Z1963⟩,Z2865,(R (R Z4936 u15 15) u79 79)⟩,⟨⟨(R u65 Z851 65),Z6642,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2198,Z3211,(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5494 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1242 57),(R Z6988 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2482,Z3732⟩,⟨⟨(R u4 Z341 4),Z5817,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1736,Z7295,Z1736,Z1736⟩,(R (R (R u53 Z2736 53) u61 61) u181 181),(R Z4567 u106 106)⟩,⟨⟨(R u68 Z590 68),(R Z6334 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u103 Z2013 103),(R (R Z7642 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),(R (R (R Z4958 u15 15) u79 79) u91 91)⟩,⟨⟨Z942,(R (R Z6688 u64 64) u128 128),Z942,Z942⟩,Z2238,Z3323,(R (R (R Z5088 u86 86) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5558 u93 93),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1365 u155 155),(R (R Z7052 u64 64) u128 128),(R Z1365 u155 155),(R Z1365 u155 155)⟩,(R u57 (R u53 Z2524 53) 57),(R (R (R Z4063 u15 15) u79 79) u91 91)⟩,⟨⟨Z384,Z6002,Z384,Z384⟩,⟨(R u4 Z1822 4),Z7428,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2754 53),Z4660⟩,⟨⟨(R u78 Z687 78),Z6406,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z2052 u39 39),(R Z7708 u46 46),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2999,(R (R (R Z4978 u15 15) u79 79) u93 93)⟩,⟨⟨(R u68 Z999 68),Z6732,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2275,Z3413,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5689,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1473 u61 61) u157 157),(R (R Z7127 u64 64) u128 128),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,Z2613,(R (R Z4112 u15 15) u79 79)⟩,⟨⟨Z436,(R (R Z6100 u64 64) u128 128),Z436,Z436⟩,⟨Z1871,(R (R Z7484 u46 46) u116 116),Z1871,Z1871⟩,(R u53 Z2808 53),(R (R (R Z4914 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z6498,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u57 Z2095 57),(R (R (R Z7817 u64 64) u116 116) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3039 121),(R (R Z5022 u15 15) u79 79)⟩,⟨⟨(R (R Z1098 u30 30) u150 150),Z6822,(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3471,(R (R Z5374 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5453 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z6934,Z1186,Z1186⟩,(R u103 Z2441 103),Z3642⟩,⟨⟨(R Z254 u14 14),(R Z5778 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1659,(R (R Z7237 u64 64) u128 128),Z1659,Z1659⟩,Z2688,(R Z4350 u91 91)⟩,⟨⟨(R u4 Z557 4),Z6274,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1968,Z7582,Z1968,Z1968⟩,(R (R Z2883 u64 64) u184 184),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106)⟩,⟨⟨Z875,(R Z6658 u46 46),Z875,Z875⟩,(R Z2213 u171 171),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5047 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5502 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R Z1310 u30 30) u58 58) u154 154),(R Z7014 u116 116),(R (R (R Z1310 u30 30) u58 58) u154 154),(R (R (R Z1310 u30 30) u58 58) u154 154)⟩,Z2491,Z3823⟩,⟨⟨(R u4 Z351 4),Z5843,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1763 u106 106),(R (R Z7382 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2740 117),(R Z4580 u106 106)⟩,⟨⟨Z619,(R (R Z6346 u64 64) u128 128),Z619,Z619⟩,⟨(R u103 Z2026 103),(R (R Z7666 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2933 121),(R (R (R Z4962 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z968 u91 91),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2242,Z3355,(R (R Z5108 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5566 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1403,Z7073,Z1403,Z1403⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u1 Z395 1),(R (R Z6026 u64 64) u128 128),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u4 Z1831 4),(R Z7440 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u62 (R u53 Z2758 53) 62),Z4706⟩,⟨⟨(R u78 Z691 78),Z6430,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z2059 103),(R (R Z7731 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u57 Z3003 57),(R (R Z4995 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R Z6746 u116 116),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2287,Z3420,Z5284⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5698,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1568,(R (R Z7151 u64 64) u128 128),Z1568,Z1568⟩,(R Z2639 u179 179),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R Z462 u14 14),(R Z6162 u116 116),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z7500 u64 64) u128 128),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2821 53),(R (R (R Z4921 u15 15) u79 79) u90 90)⟩,⟨⟨(R u78 Z797 78),(R Z6526 u116 116),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u121 Z2128 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3073 u58 58) u64 64) u188 188),(R (R Z5026 u15 15) u79 79)⟩,⟨⟨Z1130,(R Z6852 u46 46),Z1130,Z1130⟩,Z2347,Z3493,(R Z5390 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5403 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1151 u151 151),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z1151 u151 151),(R Z1151 u151 151)⟩,Z2401,Z3505⟩,⟨⟨(R u65 Z207 65),(R Z5757 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z7171 u64 64) u128 128),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R Z2663 u116 116),(R Z4187 u86 86)⟩,⟨⟨Z517,Z6186,Z517,Z517⟩,⟨Z1931,(R Z7535 u46 46),Z1931,Z1931⟩,(R u117 Z2843 117),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R u1 Z814 1),(R (R Z6598 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z7842 u64 64) u116 116) u128 128),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R Z3100 u116 116) u128 128),(R (R Z5032 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5472 u91 91) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1213 96),(R (R Z6958 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2461,Z3690⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z5792,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1706,(R Z7261 u46 46),Z1706,Z1706⟩,(R u53 Z2725 53),(R Z4408 u93 93)⟩,⟨⟨(R u4 Z566 4),Z6302,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1975,(R Z7601 u46 46),Z1975,Z1975⟩,(R Z2909 u128 128),(R (R (R Z4948 u15 15) u79 79) u90 90)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z6672 u64 64) u128 128),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2225,(R Z3258 u128 128),(R (R Z5055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5531 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1346,(R (R Z7030 u64 64) u128 128),Z1346,Z1346⟩,(R Z2503 u128 128),(R Z3935 u106 106)⟩,⟨⟨(R u68 Z366 68),Z5865,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1789,Z7402,Z1789,Z1789⟩,(R u117 Z2745 117),Z4603⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6366,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2041,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2041,Z2041⟩,(R u121 Z2938 121),(R (R (R Z4970 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z6709 u64 64) u116 116) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2254,Z3378,(R (R Z5156 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5585 u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1419 u32 32),(R Z7091 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R (R Z2582 u58 58) u178 178),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u65 Z421 65),Z6054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1838 4),(R Z7464 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2763 53),(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90)⟩,⟨⟨(R u78 Z696 78),Z6462,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u103 Z2066 103),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z3014 57),(R (R (R Z5013 u15 15) u79 79) u106 106)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6778 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2293,Z3428,(R (R Z5315 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5408 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1161,(R (R Z6900 u64 64) u128 128),Z1161,Z1161⟩,Z2413,Z3586⟩,⟨⟨(R u65 Z214 65),(R Z5768 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1638 96),Z7191,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2671,(R Z4291 u90 90)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6214,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1949 u46 46) u166 166),(R (R Z7556 u64 64) u128 128),(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,(R u117 Z2847 117),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨(R u65 Z843 65),Z6630,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2194,(R (R (R Z7850 u46 46) u64 64) u128 128),Z2194,Z2194⟩,(R (R Z3104 u116 116) u128 128),(R (R Z5037 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5484 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1228 96),Z6976,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3726⟩,⟨⟨(R u4 Z335 4),Z5807,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1729,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1729,Z1729⟩,(R u53 Z2731 53),Z4511⟩,⟨⟨(R u68 Z581 68),Z6326,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u103 Z2008 103),(R (R Z7626 u64 64) u128 128),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z2922 57),(R (R (R Z4954 u15 15) u79 79) u91 91)⟩,⟨⟨Z917,(R Z6682 u116 116),Z917,Z917⟩,Z2235,Z3263,(R Z5072 u86 86)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5547 u93 93) u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1358,Z7038,Z1358,Z1358⟩,Z2507,(R (R (R Z4058 u15 15) u79 79) u90 90)⟩,⟨⟨(R u68 Z377 68),Z5978,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u103 Z1808 103),(R (R Z7422 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2750 117),Z4646⟩,⟨⟨(R u78 Z683 78),Z6390,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z2046,(R Z7701 u46 46),Z2046,Z2046⟩,(R u121 Z2943 121),(R (R (R Z4974 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z987 4),Z6722,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2267,Z3386,(R Z5173 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5680,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z7117 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,(R Z2608 u116 116),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u65 Z428 65),Z6082,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1857 68),(R (R Z7473 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z2805 u86 86) u126 126),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106)⟩,⟨⟨Z758,(R (R Z6489 u64 64) u128 128),Z758,Z758⟩,⟨Z2083,(R (R Z7807 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z3028 121),(R (R (R Z5018 u15 15) u79 79) u106 106)⟩,⟨⟨Z1079,(R Z6802 u46 46),Z1079,Z1079⟩,Z2310,Z3445,(R (R Z5336 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5419 u91 91) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,(R (R Z6916 u64 64) u128 128),Z1177,Z1177⟩,(R u103 Z2435 103),Z3635⟩,⟨⟨Z244,(R Z5774 u106 106),Z244,Z244⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7221,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2678,(R Z4311 u90 90)⟩,⟨⟨(R u4 Z551 4),(R (R Z6230 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1964,Z7567,Z1964,Z1964⟩,Z2878,(R (R (R (R Z4937 u15 15) u79 79) u90 90) u91 91)⟩,⟨⟨Z859,(R Z6646 u116 116),Z859,Z859⟩,Z2207,Z3230,(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5495 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z6991 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2484,Z3756⟩,⟨⟨(R u4 Z345 4),Z5819,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1760 u106 106),(R (R Z7306 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2737 117),(R Z4572 u106 106)⟩,⟨⟨(R u68 Z592 68),Z6338,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u103 Z2021 103),Z7660,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u121 Z2930 121),(R (R (R Z4959 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z964 u91 91),(R Z6690 u46 46),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2239,Z3351,(R (R Z5095 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5559 u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1394,(R (R Z7067 u64 64) u128 128),Z1394,Z1394⟩,(R u57 (R u53 Z2525 53) 57),(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨Z387,Z6006,Z387,Z387⟩,⟨(R u4 Z1825 4),(R (R Z7433 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u62 (R u53 Z2755 53) 62),Z4683⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z6418,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R Z2055 u39 39),(R (R Z7722 u64 64) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z3000 57),(R (R (R Z4992 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6733,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2276,Z3415,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5693,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1553,(R Z7141 u46 46),Z1553,Z1553⟩,Z2623,(R (R Z4117 u15 15) u79 79)⟩,⟨⟨Z440,Z6122,Z440,Z440⟩,⟨(R u53 Z1879 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2810 53),(R (R (R Z4915 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z6506,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u57 Z2102 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3052,(R (R Z5023 u15 15) u79 79)⟩,⟨⟨(R (R Z1100 u30 30) u150 150),Z6823,(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3472,(R (R Z5375 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5464 u91 91) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1189,Z6940,Z1189,Z1189⟩,(R u103 Z2444 103),Z3645⟩,⟨⟨(R u78 Z263 78),(R Z5779 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u1 Z1663 1),Z7242,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2690,(R Z4352 u91 91)⟩,⟨⟨(R u4 Z560 4),(R Z6286 u116 116),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1971,(R Z7584 u46 46),Z1971,Z1971⟩,Z2895,(R (R (R Z4943 u15 15) u79 79) u90 90)⟩,⟨⟨Z879,Z6662,Z879,Z879⟩,Z2219,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5507 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R (R Z1311 u30 30) u58 58) u154 154),(R (R Z7015 u64 64) u128 128),(R (R (R Z1311 u30 30) u58 58) u154 154),(R (R (R Z1311 u30 30) u58 58) u154 154)⟩,Z2493,Z3854⟩,⟨⟨(R u4 Z352 4),Z5854,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1764 u106 106),(R (R Z7387 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2741 117),(R Z4586 u106 106)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z6348 u64 64) u128 128),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u103 Z2027 103),(R Z7671 u116 116),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u121 Z2934 121),(R (R (R Z4963 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2243,Z3357,(R (R Z5114 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5567 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1404,Z7077,Z1404,Z1404⟩,(R u121 (R u117 Z2551 117) 121),(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨(R u1 Z396 1),Z6034,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u4 Z1833 4),(R (R Z7443 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2759 53),Z4718⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z6438,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u103 Z2060 103),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z3010 57),(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2289 u106 106),Z3422,Z5302⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5699,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1571,(R (R Z7157 u64 64) u128 128),Z1571,Z1571⟩,Z2658,(R (R Z4125 u86 86) u90 90)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z6166 u64 64) u128 128),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7501,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2833 117),(R (R (R Z4922 u15 15) u79 79) u91 91)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z6529 u64 64) u128 128),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z2131 u106 106),(R (R (R Z7832 u64 64) u116 116) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R (R Z3074 u58 58) u64 64) u188 188),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨Z1134,(R Z6854 u116 116),Z1134,Z1134⟩,(R u78 Z2378 78),Z3495,(R Z5393 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5404 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1155 u151 151),(R (R Z6882 u64 64) u128 128),(R Z1155 u151 151),(R Z1155 u151 151)⟩,Z2402,Z3548⟩,⟨⟨(R u65 Z208 65),(R Z5758 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2665,(R (R Z4257 u90 90) u93 93)⟩,⟨⟨(R Z518 u15 15),Z6190,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1937,(R (R Z7538 u64 64) u128 128),Z1937,Z1937⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z4929 u15 15) u79 79)⟩,⟨⟨(R u1 Z817 1),(R (R Z6600 u64 64) u128 128),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R Z3101 u128 128),(R (R Z5033 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5474 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1216 96),(R (R Z6970 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2463,Z3691⟩,⟨⟨(R Z304 u39 39),Z5795,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1712,(R (R Z7264 u64 64) u128 128),Z1712,Z1712⟩,(R u53 Z2726 53),(R Z4418 u93 93)⟩,⟨⟨(R u68 Z574 68),Z6306,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1976,(R (R Z7604 u64 64) u128 128),Z1976,Z1976⟩,(R (R Z2910 u116 116) u128 128),(R (R (R Z4949 u15 15) u79 79) u90 90)⟩,⟨⟨(R Z913 u86 86),(R Z6674 u46 46),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2230,(R Z3259 u128 128),(R (R Z5058 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5542 u93 93) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1347,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1347,Z1347⟩,(R Z2504 u128 128),(R (R (R Z4052 u15 15) u79 79) u86 86)⟩,⟨⟨(R u68 Z367 68),Z5867,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1790 u39 39),(R Z7407 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u117 Z2747 117),Z4608⟩,⟨⟨(R u78 Z680 78),Z6374,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z2042,(R (R Z7686 u64 64) u128 128),Z2042,Z2042⟩,(R u121 Z2939 121),(R (R (R Z4971 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2256,Z3382,(R Z5165 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5665 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1420 u32 32),(R Z7093 u116 116),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R (R Z2585 u58 58) u178 178),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u65 Z422 65),Z6058,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1848 68),(R Z7466 u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2780 117),(R (R (R (R Z4906 u15 15) u79 79) u86 86) u91 91)⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z6470,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z2073,(R (R Z7795 u64 64) u128 128),Z2073,Z2073⟩,(R u57 Z3015 57),(R (R (R Z5014 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1062 117),Z6781,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2294 u106 106),Z3430,(R (R Z5320 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5409 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1163,Z6904,Z1163,Z1163⟩,Z2428,Z3611⟩,⟨⟨(R u65 Z219 65),(R Z5769 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1640 96),Z7193,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2672,(R Z4303 u90 90)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z6218 u46 46),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1954,(R Z7557 u46 46),Z1954,Z1954⟩,(R u117 (R u103 Z2848 103) 117),(R (R Z4933 u15 15) u79 79)⟩,⟨⟨(R u65 Z845 65),Z6634,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2196,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z2196,Z2196⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5038 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5489 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1231 u86 86),(R Z6980 u116 116),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3727⟩,⟨⟨(R u4 Z339 4),Z5808,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1734,(R (R Z7291 u64 64) u128 128),Z1734,Z1734⟩,(R u53 Z2732 53),(R Z4556 u106 106)⟩,⟨⟨(R u68 Z586 68),Z6330,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u103 Z2010 103),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2926 57),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106)⟩,⟨⟨Z935,(R (R Z6685 u64 64) u128 128),Z935,Z935⟩,Z2236,Z3317,(R (R Z5081 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5550 u93 93) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1363 u155 155),Z7042,(R Z1363 u155 155),(R Z1363 u155 155)⟩,(R u57 (R u53 Z2512 53) 57),(R (R (R Z4061 u15 15) u79 79) u91 91)⟩,⟨⟨(R u68 Z378 68),Z5982,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1815,Z7426,Z1815,Z1815⟩,(R u117 Z2751 117),Z4652⟩,⟨⟨(R u78 Z685 78),(R Z6394 u116 116),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z2047,(R Z7703 u116 116),Z2047,Z2047⟩,(R u121 Z2945 121),(R (R (R Z4975 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z989 4),Z6725,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2273,Z3390,(R Z5174 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5687,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7123,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2609 u116 116),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u65 Z430 65),(R Z6094 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u68 Z1859 68),(R (R Z7478 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2806,(R (R (R Z4912 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z6490 u64 64) u128 128),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u57 Z2086 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3036 121),(R (R (R Z5020 u15 15) u79 79) u106 106)⟩,⟨⟨Z1082,(R Z6804 u116 116),Z1082,Z1082⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3469,(R Z5356 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5424 u91 91) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z6920,Z1181,Z1181⟩,(R u103 Z2438 103),Z3637⟩,⟨⟨(R Z249 u14 14),(R Z5775 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1649 96),(R Z7223 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2683,(R Z4324 u91 91)⟩,⟨⟨(R u4 Z554 4),Z6246,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1965,(R Z7576 u116 116),Z1965,Z1965⟩,(R (R Z2880 u64 64) u184 184),(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93)⟩,⟨⟨Z864,(R (R Z6650 u64 64) u128 128),Z864,Z864⟩,(R Z2210 u171 171),Z3231,(R (R Z5044 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5498 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z7008 u64 64) u128 128),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,Z2485,Z3795⟩,⟨⟨(R u4 Z346 4),Z5838,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1761,(R (R Z7342 u64 64) u128 128),Z1761,Z1761⟩,(R u117 Z2738 117),(R Z4576 u106 106)⟩,⟨⟨Z599,(R Z6342 u116 116),Z599,Z599⟩,⟨(R u103 Z2024 103),Z7662,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z2931 121),(R (R (R Z4960 u15 15) u79 79) u91 91)⟩,⟨⟨Z966,(R (R Z6693 u46 46) u116 116),Z966,Z966⟩,Z2240,Z3352,(R (R Z5098 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5560 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1396,Z7070,Z1396,Z1396⟩,(R u121 (R u117 Z2538 117) 121),(R (R (R Z4066 u15 15) u79 79) u93 93)⟩,⟨⟨(R u1 Z389 1),Z6010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1827 4),Z7435,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2756 53),Z4690⟩,⟨⟨(R u78 Z689 78),Z6422,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z2057 103),(R (R Z7728 u46 46) u116 116),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z3001 57),(R (R Z4993 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),Z6740,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2278,Z3417,(R Z5221 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5694,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1564,(R (R Z7144 u64 64) u128 128),Z1564,Z1564⟩,(R Z2634 u179 179),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨Z456,Z6146,Z456,Z456⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z7487 u64 64) u128 128),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2817 53),(R (R (R Z4918 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6510,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u121 Z2121 121),(R Z7825 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3061,(R (R Z5024 u15 15) u79 79)⟩,⟨⟨(R (R Z1101 u30 30) u150 150),(R (R Z6828 u64 64) u128 128),(R (R Z1101 u30 30) u150 150),(R (R Z1101 u30 30) u150 150)⟩,Z2342,Z3475,(R (R Z5381 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5465 u91 91) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,(R (R Z6945 u64 64) u128 128),Z1192,Z1192⟩,(R Z2450 u79 79),Z3647⟩,⟨⟨(R u78 Z269 78),(R Z5780 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u1 Z1672 1),(R Z7244 u46 46),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2691,(R Z4356 u91 91)⟩,⟨⟨(R u4 Z561 4),(R (R Z6290 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1972,(R Z7586 u116 116),Z1972,Z1972⟩,Z2901,(R (R (R Z4944 u15 15) u79 79) u90 90)⟩,⟨⟨Z882,(R Z6666 u116 116),Z882,Z882⟩,Z2220,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5524 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z7020 u116 116),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,Z2495,Z3866⟩,⟨⟨(R u4 Z353 4),Z5856,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1765,(R (R Z7391 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2742 117),(R Z4587 u106 106)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z6350,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u103 Z2028 103),(R (R Z7672 u64 64) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 Z2935 121),(R (R (R Z4965 u15 15) u79 79) u91 91)⟩,⟨⟨Z970,(R Z6702 u116 116),Z970,Z970⟩,Z2245,Z3359,(R Z5137 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5568 u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1410,(R Z7078 u46 46),Z1410,Z1410⟩,Z2560,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u1 Z398 1),Z6042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1834 4),(R Z7457 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2760 53),Z4719⟩,⟨⟨(R u78 Z693 78),(R Z6442 u116 116),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u103 Z2061 103),Z7769,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z3011 57),(R (R Z4999 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z6760 u46 46),Z1023,Z1023⟩,(R Z2290 u106 106),Z3424,Z5306⟩⟩,⟨⟨⟨(R u1 Z193 1),Z5702,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z7162 u64 64) u128 128),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,Z2659,(R (R Z4133 u86 86) u93 93)⟩,⟨⟨Z493,(R (R Z6168 u64 64) u128 128),Z493,Z493⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z7511 u64 64) u128 128),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2834 117),(R (R (R Z4923 u15 15) u79 79) u93 93)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z6530 u64 64) u128 128),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z2140,(R (R Z7836 u64 64) u128 128),Z2140,Z2140⟩,(R (R (R Z3075 u58 58) u64 64) u188 188),(R (R Z5029 u15 15) u79 79)⟩,⟨⟨Z1135,(R (R Z6868 u64 64) u128 128),Z1135,Z1135⟩,(R u78 Z2383 78),Z3498,(R Z5396 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5405 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1156,(R (R (R Z6883 u64 64) u116 116) u128 128),Z1156,Z1156⟩,Z2404,Z3583⟩,⟨⟨(R u65 Z212 65),(R Z5762 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z7187 u64 64) u128 128),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2667,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6206,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1945 u46 46) u166 166),(R Z7542 u46 46),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,(R u117 Z2845 117),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R u1 Z823 1),Z6602,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2189,(R (R Z7847 u64 64) u128 128),Z2189,Z2189⟩,(R Z3102 u116 116),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5476 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1217 96),Z6971,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2472,Z3696⟩,⟨⟨(R Z328 u79 79),Z5801,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1723,(R (R Z7277 u64 64) u128 128),Z1723,Z1723⟩,(R u53 Z2728 53),Z4509⟩,⟨⟨(R u68 Z577 68),Z6318,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u103 Z2005 103),(R (R Z7611 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R (R Z2911 u116 116) u128 128),(R (R (R Z4951 u15 15) u79 79) u90 90)⟩,⟨⟨(R Z914 u90 90),(R Z6676 u46 46),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2233,(R Z3260 u128 128),(R (R Z5059 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5543 u93 93) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1348,(R (R Z7035 u64 64) u128 128),Z1348,Z1348⟩,(R Z2505 u128 128),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u68 Z372 68),Z5954,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u103 Z1796 103),(R (R Z7410 u64 64) u128 128),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u117 Z2748 117),Z4612⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z6378,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z2044,(R (R (R Z7687 u64 64) u116 116) u128 128),Z2044,Z2044⟩,(R u121 Z2940 121),(R (R (R Z4972 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z984 4),Z6716,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2258,Z3384,(R Z5168 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5675,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1438 96),(R (R Z7094 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2606,(R (R Z4097 u15 15) u79 79)⟩,⟨⟨(R u65 Z424 65),Z6074,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1851 68),(R (R Z7467 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2782 117),(R (R (R (R Z4907 u15 15) u79 79) u86 86) u93 93)⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z6474,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z2076,(R Z7799 u46 46),Z2076,Z2076⟩,(R u121 Z3026 121),(R (R (R Z5016 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1065 117),Z6787,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2295,Z3441,(R (R Z5323 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5412 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,Z6905,Z1165,Z1165⟩,(R u103 Z2429 103),Z3613⟩,⟨⟨Z225,(R Z5770 u106 106),Z225,Z225⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z7198 u46 46),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2673,(R Z4309 u90 90)⟩,⟨⟨Z546,Z6222,Z546,Z546⟩,⟨Z1961,(R (R Z7562 u46 46) u116 116),Z1961,Z1961⟩,Z2859,(R (R Z4934 u15 15) u79 79)⟩,⟨⟨(R u65 Z849 65),(R Z6638 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2197,(R (R (R Z7852 u64 64) u116 116) u128 128),Z2197,Z2197⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5039 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5490 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1239 57),(R (R Z6981 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2481,Z3729⟩,⟨⟨(R u4 Z340 4),Z5811,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1735,(R (R (R Z7292 u64 64) u116 116) u128 128),Z1735,Z1735⟩,(R u53 Z2735 53),(R Z4559 u106 106)⟩,⟨⟨(R u68 Z587 68),(R Z6333 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u103 Z2012 103),(R Z7641 u116 116),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z2928 57),(R (R (R Z4957 u15 15) u79 79) u91 91)⟩,⟨⟨Z938,(R (R Z6686 u64 64) u128 128),Z938,Z938⟩,Z2237,Z3319,(R (R Z5084 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5552 u93 93),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1364 u155 155),(R Z7049 u46 46),(R Z1364 u155 155),(R Z1364 u155 155)⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4062 u15 15) u79 79) u91 91)⟩,⟨⟨(R u68 Z379 68),Z5986,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1818,Z7427,Z1818,Z1818⟩,(R u117 Z2752 117),Z4656⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z6398 u64 64) u128 128),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z2050,(R (R Z7704 u64 64) u128 128),Z2050,Z2050⟩,(R u121 Z2974 121),(R (R (R Z4976 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z990 4),(R (R Z6730 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2274,Z3412,(R Z5189 u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5688,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7124 u46 46),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2610 u116 116),(R (R Z4110 u15 15) u79 79)⟩,⟨⟨(R u65 Z431 65),(R (R Z6098 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u68 Z1862 68),(R (R Z7482 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2807 53),(R (R (R Z4913 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z6492 u64 64) u128 128),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u57 Z2089 57),(R (R Z7816 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3037 121),(R (R Z5021 u15 15) u79 79)⟩,⟨⟨Z1088,Z6821,Z1088,Z1088⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3470,(R Z5362 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5430 u91 91) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R (R Z6931 u64 64) u128 128),Z1182,Z1182⟩,Z2439,Z3641⟩,⟨⟨(R Z250 u14 14),(R Z5776 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z7226 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2684,(R Z4344 u91 91)⟩,⟨⟨(R u4 Z555 4),Z6270,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1966,(R (R Z7577 u64 64) u128 128),Z1966,Z1966⟩,(R (R Z2881 u64 64) u184 184),(R (R (R Z4940 u15 15) u79 79) u90 90)⟩,⟨⟨Z869,Z6654,Z869,Z869⟩,(R Z2212 u171 171),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5046 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5500 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1302,Z7009,Z1302,Z1302⟩,Z2487,Z3799⟩,⟨⟨(R u4 Z347 4),Z5839,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1762 u106 106),(R (R Z7352 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2739 117),(R Z4579 u106 106)⟩,⟨⟨Z618,(R (R Z6345 u64 64) u128 128),Z618,Z618⟩,⟨(R u103 Z2025 103),(R Z7665 u116 116),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u121 Z2932 121),(R (R (R Z4961 u15 15) u79 79) u91 91)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2241,Z3353,(R (R Z5101 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5562 u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1398,Z7071,Z1398,Z1398⟩,(R u121 (R u117 Z2544 117) 121),(R (R (R Z4068 u15 15) u79 79) u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z6022 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1828 4),Z7439,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2757 53),Z4696⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z6426,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u103 Z2058 103),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z3002 57),(R (R Z4994 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R Z6744 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2285,Z3418,(R Z5234 u93 93)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5695,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1566,(R Z7148 u46 46),Z1566,Z1566⟩,(R Z2635 u179 179),(R (R Z4119 u15 15) u79 79)⟩,⟨⟨(R Z461 u14 14),Z6150,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u117 Z1905 117),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2819 53),(R (R (R Z4920 u15 15) u79 79) u86 86)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6514,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3072,(R (R Z5025 u15 15) u79 79)⟩,⟨⟨Z1129,(R Z6835 u46 46),Z1129,Z1129⟩,Z2346,Z3491,(R Z5389 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5466 u91 91) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,Z6947,Z1195,Z1195⟩,Z2454,Z3649⟩,⟨⟨(R Z277 u86 86),(R Z5782 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u65 Z1689 65),(R (R Z7247 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2692,(R Z4366 u91 91)⟩,⟨⟨(R u4 Z563 4),Z6294,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1973,(R (R Z7587 u64 64) u128 128),Z1973,Z1973⟩,(R (R Z2906 u116 116) u128 128),(R (R (R Z4945 u15 15) u79 79) u90 90)⟩,⟨⟨Z885,(R (R Z6669 u64 64) u128 128),Z885,Z885⟩,Z2222,(R (R Z3237 u61 61) u191 191),(R (R Z5051 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5525 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1342,(R (R Z7021 u64 64) u128 128),Z1342,Z1342⟩,Z2498,Z3868⟩,⟨⟨(R u68 Z361 68),Z5859,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1787 u39 39),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2743 117),Z4596⟩,⟨⟨(R u78 Z632 78),Z6354,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u103 Z2029 103),(R (R Z7677 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2936 121),(R (R (R Z4967 u15 15) u79 79) u93 93)⟩,⟨⟨(R u4 Z973 4),(R (R Z6706 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2248,Z3373,(R (R Z5149 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5571 u93 93),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1415 u32 32),(R (R Z7081 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2576,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u65 Z415 65),Z6046,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1836 4),(R (R Z7460 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u62 (R u53 Z2761 53) 62),Z4720⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z6446 u64 64) u128 128),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u103 Z2064 103),(R (R Z7786 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z3012 57),(R (R Z5001 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6763 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2291 u106 106),Z3425,Z5309⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5755 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1588 96),(R (R Z7168 u46 46) u116 116),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R Z2660 u116 116),(R Z4185 u86 86)⟩,⟨⟨(R Z514 u15 15),Z6174,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u117 Z1914 117),Z7513,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R u96 Z803 96),(R Z6585 u46 46),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2151,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2151,Z2151⟩,Z3094,(R (R Z5030 u15 15) u79 79)⟩,⟨⟨Z1137,(R (R Z6873 u64 64) u128 128),Z1137,Z1137⟩,(R u78 Z2389 78),Z3501,(R Z5399 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16798 ok16798)
