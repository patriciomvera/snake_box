import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s28603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 1026922976333217820) (lf 11879653541) (lf 11879653541)) (node (lf 14027415751) (lf 9298194966416557129828) (lf 14027415751) (lf 14027415751)) (node (lf 16980517101) (lf 8560027921910960783380) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 95666571690014) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 1008908577555300382) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 1130491477466808342) (lf 14564237461) (lf 14564237461)) (node (lf 1728691) (lf 107762474844186) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1026922978548154426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 9150422825756193669166) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388194831515674) (lf 1022435874480783408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 114361826410556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020865789331144716) (lf 1080989263955099748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369609413) (lf 1144016568389943354) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 7969714092754625363980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1080981565829988380) (lf 12550758539) (lf 12550758539)) (node (lf 999913480043151502) (lf 1022401787203895308) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 136348368306206) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466531) (lf 1035945568885194782) (lf 1466531) (lf 1466531)) (node (lf 12617969311018801217558) (lf 137999044558874) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2007269) (lf 990895282852429856) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 1008918475777507404) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 8855473078959908634670) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1585320401054597152) (lf 15235252284) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555360443678942) (lf 127556637229126) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87046200935750735069642768) (lf 1135033558995271782) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973286983) (lf 9372062984415078187066) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 5903633721598635327502) (lf 136904835916005) (lf 136904835916005)) (lf 3506491))) (node (node (node (lf 188423) (lf 9059942428) (lf 188423) (lf 188423)) (node (lf 1062952877965000868) (lf 1035953265466703900) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15101206733) (lf 1130488178395004942) (lf 15101206733) (lf 15101206733)) (node (lf 13577312604388730732592) (lf 114359276273686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 1008901982968873006) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1135030259721961502) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 124805307678752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089207) (lf 103365099356196) (lf 2089207) (lf 2089207))) (node (node (lf 14563877015) (lf 1035945570965700694) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 124809469624400) (lf 827491) (lf 827491)) (lf 3326217)) (node (node (lf 12148056227) (lf 6040043548) (lf 12148056227) (lf 12148056227)) (node (lf 15638077641) (lf 9372062994310682837068) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 90169483231246) (lf 909421) (lf 909421)) (lf 3260753))) (node (node (node (lf 1187975) (lf 123151744991239) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 95663551791134) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1022407285298987028) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 6936768489915630878746) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1026919680013271092) (lf 14027202705) (lf 14027202705)) (node (lf 101167016493206) (lf 1144052852273938462) (lf 101167016493206) (lf 101167016493206)) (node (lf 123709622509769) (lf 1022425978070679588) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 107763951239216) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12483518610) (lf 138547525812314) (lf 12483518610) (lf 12483518610)) (node (lf 4765294659) (lf 7896125300132025040954) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 6493893502061884063756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293461)) (node (node (lf 8486285992611741450374) (lf 1144009971319816220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 1117024657037197402) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 675621312126959636) (lf 1958091) (lf 1958091)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 1135009369000722460) (lf 15637815465) (lf 15637815465)) (node (lf 16040730823) (lf 9298276031209849946212) (lf 16040730823) (lf 16040730823)) (node (lf 15906676941) (lf 101165002326036) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 112159246352414) (lf 10403029131) (lf 10403029131)) (node (lf 1450129) (lf 1116994970222805022) (lf 1450129) (lf 1450129)) (node (lf 16443285653) (lf 1022425977131155478) (lf 16443285653) (lf 16443285653)) (node (lf 8121131109) (lf 990910675612794906) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182728842672787832836) (lf 1080966174210916410) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 963865983809404974) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 15235153968) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 127555966140476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022421519) (lf 1117018060974129252) (lf 18144022421519) (lf 18144022421519)) (node (lf 12027736542807803314182) (lf 9371954898024021098554) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243941) (lf 7969840193544191967244) (lf 62129454243941) (lf 62129454243941)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 11476967565) (lf 123151745499164) (lf 11476967565) (lf 11476967565)) (node (lf 1071978770662473870) (lf 1022413881831981068) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 990876590483390486) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 138546786844679) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1144031961552699422) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 124809334964250) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 10737926176) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 1080976069681348684) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504349) (lf 9372026949020989390894) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025179345) (lf 127558583386174) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678942) (lf 127557308317776) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813457) (lf 1144046255673950320) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 9150548943038434689100) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 82472901722126) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 1237127) (lf 98959536390151) (lf 1237127) (lf 1237127)) (node (lf 1062952877964951692) (lf 1080990361923141660) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16174948553) (lf 1022413881966198798) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587536) (lf 14899396630) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288604689) (lf 1080959577006932014) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 1117018059967332382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 14899511332) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 1117010364258517078) (lf 12416458905) (lf 12416458905)) (node (lf 69823216607263) (lf 9150593965840568942644) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859779) (lf 124809469689944) (lf 1859779) (lf 1859779)) (lf 3260685)) (node (node (lf 15369412773) (lf 131948911771676) (lf 15369412773) (lf 15369412773)) (node (lf 6107537483) (lf 9150611998930776129622) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 103363622961166) (lf 909355) (lf 909355)) (lf 3178841))) (node (node (node (lf 1187973) (lf 126452897726492) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866318) (lf 1135002771930857502) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728707) (lf 124804502372372) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 6936804518712649908250) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1116991671687872519) (lf 1812111379) (lf 1812111379)) (node (lf 135252279607446) (lf 8264952088618760306734) (lf 135252279607446) (lf 135252279607446)) (node (lf 15101272265) (lf 1044959919126413348) (lf 15101272265) (lf 15101272265)) (node (lf 9187586568371679461560) (lf 14765391920) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888236565) (lf 1026943869403299936) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 9150503897146556252218) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 6936642381429482881036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277079)) (node (node (lf 3825541159) (lf 98962086723612) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849485) (lf 1144050653250650202) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 990876590349172756) (lf 2056395) (lf 2056395)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 1433771) (lf 1080976068271767580) (lf 1433771) (lf 1433771)) (node (lf 16040730767) (lf 9372026979807314968678) (lf 16040730767) (lf 16040730767)) (node (lf 1941709) (lf 103364025614356) (lf 1941709) (lf 1941709))) (node (node (lf 11476787339) (lf 9060433950) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 112156226453534) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070428668052) (lf 1044959918186889238) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852564533) (lf 14765211674) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 1135009369739460666) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 1026916379263713326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603743) (lf 1022435875017654328) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 15570108478) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636696870935) (lf 1144039658738401380) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023060679) (lf 8855473085556978401338) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 114358605185036) (lf 66527500754985) (lf 66527500754985)) (lf 3309873))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 15906250917) (lf 138546787336220) (lf 15906250917) (lf 15906250917)) (node (lf 62127843418129) (lf 1022431474018287628) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 720658407912374294) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956875) (lf 139647037456414) (lf 9731956875) (lf 9731956875)) (node (lf 33538661720085) (lf 131948912263198) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1044959918455324698) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 114359947362336) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1135019264605519879) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 837768492777685044) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961569) (lf 16845930564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 15571058792) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 1144050653720461432) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1135019264605634636) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 8559982882616152113166) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 204807) (lf 112159112134684) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 1117024657037197340) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 124809469083662) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 7231844337501482516506) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715087) (lf 1135002772535476270) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 1117019159478976542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 138003608764448) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 103365233573926) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 32437673631771) (lf 123154228576346) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685025441) (lf 9150611980239078457396) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280644) (lf 15235530972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244303)) (node (node (lf 10846892702916925472774) (lf 810743593928343580) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 9372026971011221946454) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 114358739402766) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342681))) (node (node (node (lf 1253521) (lf 136348502523932) (lf 1253521) (lf 1253521)) (node (lf 62125695688745) (lf 1008905279020367902) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564352197) (lf 124809334915092) (lf 14564352197) (lf 14564352197)) (node (lf 2023651) (lf 7674692296060883664922) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 918836587491065914) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262794264) (lf 9297969756748374245422) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711884953) (lf 1022425978204897318) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 103366441533496) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025429) (lf 1080987064931844192) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 9150548933142830039098) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 6936669403027247153164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178785)) (node (node (lf 7046766629) (lf 1080962874132037660) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 8855473106447699329120) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 6936696429023057936404) (lf 1941613) (lf 1941613)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 117653784674332) (lf 11745452195) (lf 11745452195)) (node (lf 16040845511) (lf 9372081028500401651824) (lf 16040845511) (lf 16040845511)) (node (lf 7584210991) (lf 118757188632596) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 125353386082334) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 1135019264605519902) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 1130491477735243802) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114357) (lf 999889287967440928) (lf 16712114357) (lf 16712114357))) (node (node (lf 84023517438318590189256710) (lf 1144016568994218042) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399648923) (lf 8486511175887282241582) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 1022431477239513148) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141374) (lf 127556503011396) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18144022470681) (lf 1117019160351539302) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486466154191170060422) (lf 9150666026733141884986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 127552744914956) (lf 66527500738601) (lf 66527500738601)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 15906349221) (lf 1080987063388209180) (lf 15906349221) (lf 15906349221)) (node (lf 12396716465226405969936) (lf 15234859020) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 87970996813846) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 837765197262700590) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 1026943867054456862) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 1022408385615937568) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 96768029491236) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 1008923973201428566) (lf 5973155865) (lf 5973155865)) (node (lf 16980091067) (lf 9150422829054728552500) (lf 16980091067) (lf 16980091067)) (node (lf 8302034753247350751392) (lf 1044959921408114758) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211529)) (node (node (lf 29139809902627) (lf 98959536406556) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027399365) (lf 9298194953222417596492) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 7969714093854136991758) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260743))) (node (node (node (lf 335897) (lf 117653515763719) (lf 335897) (lf 335897)) (node (lf 97318524510351) (lf 1144050653250650140) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353737) (lf 16845488142) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 999887088541499418) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 918833288956182580) (lf 11879456909) (lf 11879456909)) (node (lf 16577405095) (lf 1135039055815114782) (lf 16577405095) (lf 16577405095)) (node (lf 15101272279) (lf 1022408385884373028) (lf 15101272279) (lf 15101272279)) (node (lf 136905775325369) (lf 127554489745446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738707979) (lf 131950321729626) (lf 50031738707979) (lf 50031738707979)) (node (lf 12617973920) (lf 9298239976024551850036) (lf 12617973920) (lf 12617973920)) (node (lf 130307766132901) (lf 1859806) (lf 130307766132901) (lf 130307766132901)) (lf 3178773)) (node (node (lf 127005338443943) (lf 95663551791132) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 1117015860944044122) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 14765113358) (lf 1941707) (lf 1941707)) (lf 3473755))) (node (node (node (lf 1646745) (lf 138547525812252) (lf 1646745) (lf 1646745)) (node (lf 1369155862660448272) (lf 1144013269854748702) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832836805) (lf 15234924564) (lf 14832836805) (lf 14832836805)) (node (lf 2056403) (lf 8560136011600552755226) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 102263507599418) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 8264979110216524578862) (lf 16711622837) (lf 16711622837)) (node (lf 1558312547387064394) (lf 1044959919260631078) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089211) (lf 14899675192) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477261) (lf 1144037459715145824) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369543875) (lf 1035930175722438714) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 84671790792716) (lf 128108608413863) (lf 128108608413863)) (lf 3178789)) (node (node (lf 11342766245) (lf 918836583665713180) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 9372026976508780085344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 999887088138846228) (lf 8389501029) (lf 8389501029)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 1035930175722176540) (lf 12416524453) (lf 12416524453)) (node (lf 14966989003) (lf 9150666049822886068324) (lf 14966989003) (lf 14966989003)) (node (lf 16175177933) (lf 90169885884436) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812045835) (lf 98965106622494) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 1026922976333217822) (lf 16174686383) (lf 16174686383)) (node (lf 16443449493) (lf 1022407285433204758) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056518695862450) (lf 990900780007997466) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 1026922978682372154) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 9297996778346138517550) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 124809335144496) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756220) (lf 118759872987196) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18144022454295) (lf 1117018059967332357) (lf 18144022454295) (lf 18144022454295)) (node (lf 8412634141899923931268) (lf 8486511182484352008250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 990879888347234316) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 11879669925) (lf 1117010363385823260) (lf 11879669925) (lf 11879669925)) (node (lf 1071971074081079438) (lf 1022405085738827788) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114734831) (lf 5903651740395191353366) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 136348502523934) (lf 13758472331) (lf 13758472331)) (node (lf 1466515) (lf 1080981565829988382) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788950) (lf 1022425977399590938) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 8560136014899087638560) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 1026932871938015237) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 9298194936729743179822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212121) (lf 16845865020) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204511772910) (lf 1044956073788506192) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10625756950164884619280) (lf 1144040758115811430) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047028807) (lf 9372080998813587701818) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659657) (lf 675618013592076302) (lf 128108608659657) (lf 128108608659657)) (lf 3522875))) (node (node (node (lf 319495) (lf 95666437472284) (lf 319495) (lf 319495)) (node (lf 1062946280492531852) (lf 1080989262411497500) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16174948557) (lf 1022405085873045518) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 122060555862038) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731789) (lf 1008901983103090734) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 1144037459110920222) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1022424878290599968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 11006361636) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 1035945571099918422) (lf 10805780629) (lf 10805780629)) (node (lf 34638576082975) (lf 1080962874132348980) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (lf 3178765)) (node (node (lf 15369281699) (lf 123151745007644) (lf 15369281699) (lf 15369281699)) (node (lf 15638143177) (lf 1080981565830021206) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 91268994875406) (lf 893003) (lf 893003)) (lf 3342673))) (node (node (node (lf 1253511) (lf 123154362794012) (lf 1253511) (lf 1253511)) (node (lf 792729753094504590) (lf 1008901980485435422) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107586627) (lf 1022408384810631188) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 999895884634652698) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 1026919677798285319) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252279705766) (lf 6862999539014284247086) (lf 135252279705766) (lf 135252279705766)) (node (lf 136904298930391) (lf 1022431475628900388) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 108863462883376) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12483518602) (lf 139646903238746) (lf 12483518602) (lf 12483518602)) (node (lf 5570617411) (lf 918836584605384762) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 78074720927756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162391)) (node (node (lf 1384489) (lf 837768490630152220) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 1135039055815114842) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 5903651739295679725588) (lf 1958059) (lf 1958059)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 1144016568389681180) (lf 15637881001) (lf 15637881001)) (node (lf 14027382927) (lf 9372063007504822370404) (lf 14027382927) (lf 14027382927)) (node (lf 1941733) (lf 846758097967349780) (lf 1941733) (lf 1941733))) (node (node (lf 11476770955) (lf 117656670355486) (lf 11476770955) (lf 11476770955)) (node (lf 1974449) (lf 1135009369000722462) (lf 1974449) (lf 1974449)) (node (lf 1098999269854691524) (lf 1022431474689376278) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121131061) (lf 999917874867535898) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 1116994971095728186) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 8265105211006091182126) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 16845766704) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703804) (lf 13959299134) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 34636831121431) (lf 1135032459349426276) (lf 34636831121431) (lf 34636831121431)) (node (lf 98531217821732469624815622) (lf 8486529196882861523002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 990895281510252556) (lf 66527500755045) (lf 66527500755045)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684976269) (lf 125351037190172) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 1022418279878557708) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 999883789738131478) (lf 1958119) (lf 1958119))) (node (node (lf 81604190059559036492267526) (lf 138547525812254) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 123151745499166) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 138003474497562) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 107762877497376) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 1117004866700378188) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 9298276001523035996206) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025179297) (lf 1859646) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 14765719640) (lf 3195139) (lf 3195139))) (node (node (lf 123156108083344) (lf 1144046255204073479) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 9298122895628379537484) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 5903651735997144842254) (lf 132506789388489) (lf 132506789388489)) (lf 3195205))) (node (node (node (lf 1368199) (lf 98965106622492) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1117019159478976540) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 1022425976594284558) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919587504) (lf 127553416003606) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436088337) (lf 1080959577141149742) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 1135032458745249822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 124809335013408) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 127554355527716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1117010364392734806) (lf 14563942553) (lf 14563942553)) (node (lf 1432179320012783646) (lf 9298167918430513791028) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (lf 3326221)) (node (node (lf 8412526037914533249156) (lf 136347495153692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521091) (lf 9298194958719975735382) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 9529966606) (lf 811083) (lf 811083)) (lf 3211609))) (node (node (node (lf 1253509) (lf 131950321729564) (lf 1253509) (lf 1253509)) (node (lf 1071953480082833550) (lf 1144009971319816222) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728659) (lf 1022425976996937748) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 999900282681229338) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 1135006071070359604) (lf 5570207763) (lf 5570207763)) (node (lf 135251876954262) (lf 8412526041208705155118) (lf 135251876954262) (lf 135251876954262)) (node (lf 16711950553) (lf 15235055652) (lf 16711950553) (lf 16711950553)) (node (lf 1121531562716496056) (lf 14899609648) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888236557) (lf 1035951068523839584) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 9298077849736501100602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 3293463)) (node (node (lf 7046766631) (lf 1008905279020367900) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 1144052852273938522) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 999883789603913748) (lf 2056363) (lf 2056363)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1117004865827602460) (lf 1400995) (lf 1400995)) (node (lf 14966939847) (lf 9298276032309361573990) (lf 14966939847) (lf 14966939847)) (node (lf 1957999) (lf 9932619796) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 123154228576286) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1008918473160097822) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 15234940950) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 14899429402) (lf 16980582645) (lf 16980582645))) (node (node (lf 810731505810817156) (lf 1144016568389681157) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 1080959575597465646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 1044959920468590648) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 114362363281476) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870927) (lf 1080990363332509798) (lf 34636696870927) (lf 34636696870927)) (node (lf 14430036163) (lf 9150620990736868098106) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642341) (lf 122060555780108) (lf 66528037642341) (lf 66528037642341)) (lf 3424565))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (node (lf 12685025421) (lf 139646433181724) (lf 12685025421) (lf 12685025421)) (node (lf 62128917192777) (lf 1022435872064864268) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958063) (lf 7969714098252183502870) (lf 1958063) (lf 1958063))) (node (node (lf 11745239183) (lf 810743599364210734) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299797) (lf 136347495645214) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976631447) (lf 15234973722) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 14765260832) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1135019265344110668) (lf 5972893717) (lf 5972893717)) (node (lf 1548475) (lf 8264979113515059462196) (lf 1548475) (lf 1548475)) (node (lf 123709890896033) (lf 1022431477910601798) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 15571075176) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1144052852743716988) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1144026463994593356) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 84671925010446) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 335879) (lf 112159246352412) (lf 335879) (lf 335879)) (node (lf 34637904994319) (lf 1135039055815114780) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 138003608616974) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 7305631313796454940698) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456911) (lf 1135002772669693998) (lf 11879456911) (lf 11879456911)) (node (lf 12416606375) (lf 1135033558256893982) (lf 12416606375) (lf 12416606375)) (node (lf 12691792317210438467608) (lf 1044959918857977888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543862660726840) (lf 11140579366) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50029859676187) (lf 123154362794074) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416589985) (lf 8855473082258443518004) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 1859804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260687)) (node (node (lf 10847144904496058220550) (lf 837765192095219740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 9298276023513268551766) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 118756785979406) (lf 1958125) (lf 1958125)) (lf 3359067))) (node (node (node (lf 1384593) (lf 138546786828293) (lf 1384593) (lf 1384593)) (node (lf 62125695688721) (lf 1080962874132037662) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564352149) (lf 138003474448404) (lf 14564352149) (lf 14564352149)) (node (lf 2023635) (lf 7969840201240773361690) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 918836587625283642) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 7527109347266800336942) (lf 1515701) (lf 1515701)) (node (lf 136904298930377) (lf 1022431475763118118) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007707) (lf 12348538936) (lf 1007707) (lf 1007707))) (node (node (lf 33537051025421) (lf 1135030260326170720) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940561512800755716) (lf 9298122885732774887482) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777095) (lf 7969687071156861091852) (lf 131407277777095) (lf 131407277777095)) (lf 3211553)) (node (node (lf 3825606697) (lf 1116991671687872540) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 9150621011627589025888) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 7231844334202947633172) (lf 7584194661) (lf 7584194661)) (lf 3506533)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 1008923970718318620) (lf 12550791339) (lf 12550791339)) (node (lf 14966907023) (lf 1022395190134030348) (lf 14966907023) (lf 14966907023)) (node (lf 8523735143) (lf 122060555845652) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 126452897726494) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1144026463994478622) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 96767761055776) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777027746147745798) (lf 963882479369502796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 8855446057362144362542) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769360) (lf 138003474776124) (lf 193520556769360) (lf 193520556769360)) (node (lf 1720444884832075838) (lf 1044956073117417542) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18144022470673) (lf 1117019159478976519) (lf 18144022470673) (lf 18144022470673)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 5903624714399380570126) (lf 66528037642313) (lf 66528037642313)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 15906152589) (lf 1117015860944044060) (lf 15906152589) (lf 15906152589)) (node (lf 12396716473473078722576) (lf 16845471756) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992432) (lf 96767089967126) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 918829990421299246) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 1035951066443415582) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 1022413883174158368) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040055) (lf 828752495550857252) (lf 2040055) (lf 2040055))) (node (node (lf 10268893333) (lf 1008923973335646294) (lf 10268893333) (lf 10268893333)) (node (lf 1548469) (lf 9371783757939645825076) (lf 1548469) (lf 1548469)) (node (lf 1013431976714764448) (lf 15235334214) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227913)) (node (node (lf 55528894308389) (lf 102258473943068) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 9150666036628746534988) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 990879888481452046) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342663))) (node (node (node (lf 598057) (lf 117656804573212) (lf 598057) (lf 598057)) (node (lf 97318524477583) (lf 1144052852273938460) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 1022399588717477908) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 8560009910810986151962) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 963869285229969460) (lf 14026940557) (lf 14026940557)) (node (lf 16577405079) (lf 1144046255204073502) (lf 16577405079) (lf 16577405079)) (node (lf 14564384969) (lf 1022413883442593828) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238745) (lf 101166881374256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85231410240267290920763402) (lf 131950455947354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12617908384) (lf 9298276004821570879540) (lf 12617908384) (lf 12617908384)) (node (lf 134705812644005) (lf 2056414) (lf 134705812644005) (lf 134705812644005)) (lf 3195157)) (node (node (lf 11745419427) (lf 1026916379263352860) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1035953265466703962) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 14899331086) (lf 1941675) (lf 1941675)) (lf 3490139))) (node (node (node (lf 1646761) (lf 139646903238684) (lf 1646761) (lf 1646761)) (node (lf 1450159) (lf 918836583665713182) (lf 1450159) (lf 1450159)) (node (lf 16443482329) (lf 16845537300) (lf 16443482329) (lf 16443482329)) (node (lf 2056371) (lf 103364428267546) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 102263641817146) (lf 14161207443) (lf 14161207443)) (node (lf 1515689) (lf 8412553062806469427246) (lf 1515689) (lf 1515689)) (node (lf 1558312547387064346) (lf 15235072038) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056379) (lf 12616974396) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 1035953267547095140) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758963909) (lf 1080966172667232314) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 6493974566855176880140) (lf 131407143297191) (lf 131407143297191)) (lf 3195173)) (node (node (lf 11879653543) (lf 963872580610506780) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 9298276029010826690656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 8560009907512451268628) (lf 7315693645) (lf 7315693645)) (lf 3342697))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 1080966172666970140) (lf 15637749925) (lf 15637749925)) (node (lf 14027415695) (lf 9298240002412830916708) (lf 14027415695) (lf 14027415695)) (node (lf 1974509) (lf 96766955749396) (lf 1974509) (lf 1974509))) (node (node (lf 1812062219) (lf 102263507337246) (lf 1812062219) (lf 1812062219)) (node (lf 1450153) (lf 1035930175722176542) (lf 1450153) (lf 1450153)) (node (lf 14832672917) (lf 1022408384944848918) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 999913476820959258) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 1035930177802911802) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 9371783754641110941742) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 124809469362224) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690684) (lf 14765490236) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 18144022454287) (lf 1117018060839911524) (lf 18144022454287) (lf 18144022454287)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 87970325725196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 11879669901) (lf 1135024762163740700) (lf 11879669901) (lf 11879669901)) (node (lf 1071978771065159822) (lf 1022407284762116108) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974511) (lf 6936669408524805292054) (lf 1974511) (lf 1974511))) (node (node (lf 13758505101) (lf 138546786844677) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 1117010363385823262) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1022431474957811738) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007221) (lf 103364830920736) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 1026932874152804428) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 9150666020136072118318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212113) (lf 124808529051710) (lf 123710025212113) (lf 123710025212113)) (node (lf 140204511772894) (lf 14765654096) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10625756950164750401552) (lf 1135039056419192944) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 963882476483821644) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 990874390923231246) (lf 136905372803303) (lf 136905372803303)) (lf 3309887))) (node (node (node (lf 581639) (lf 95666571690012) (lf 581639) (lf 581639)) (node (lf 1062952877965000844) (lf 1117018059967332380) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027432081) (lf 1130491476929937422) (lf 14027432081) (lf 14027432081)) (node (lf 132507057856721) (lf 1044956069896192022) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473613) (lf 1026916381478387758) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 1035953265466703902) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1022425977802244128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 114360215797796) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 1080981567239487574) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 1116991671688183860) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 13959454800) (lf 1876195) (lf 1876195)) (lf 3195149)) (node (node (lf 12148088997) (lf 125351036698652) (lf 12148088997) (lf 12148088997)) (node (lf 8560262142083443769540) (lf 1117010363385856086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 96766553096206) (lf 892971) (lf 892971)) (lf 3359063))) (node (node (node (lf 1384583) (lf 125353251864604) (lf 1384583) (lf 1384583)) (node (lf 1071953480082866342) (lf 1080959575597105182) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6107586579) (lf 1022418280415428628) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 8560081968405024210970) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1080962875541815348) (lf 1204243) (lf 1204243)) (node (lf 135252279705750) (lf 7527082325669036064814) (lf 135252279705750) (lf 135252279705750)) (node (lf 123709622509721) (lf 1022435873675477028) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521933496) (lf 114361021104176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102264984453258) (lf 1026943867054456837) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 8486421110491804434490) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 5682263784414951669772) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211543)) (node (node (lf 2751782949) (lf 918833285130780700) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1144046255204073562) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 6936669407425293664276) (lf 1859787) (lf 1859787)) (lf 3473761)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 963882476215304220) (lf 1400875) (lf 1400875)) (node (lf 16040845521) (lf 9150666050922397696102) (lf 16040845521) (lf 16040845521)) (node (lf 16980484301) (lf 990895282047123476) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 117656804573214) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 1144016568389681182) (lf 16174686353) (lf 16174686353)) (node (lf 990910679371776148) (lf 1022435872735952918) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566565) (lf 118757591285786) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268876947) (lf 1116994971229945914) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399003) (lf 9150548926545760272430) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321431) (lf 1022425979412856888) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054572732) (lf 1802302) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 34636831121423) (lf 1135032459483644004) (lf 34636831121423) (lf 34636831121423)) (node (lf 12027736550504451858438) (lf 8855464078357723643962) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642343) (lf 103363488743436) (lf 66528037642343) (lf 66528037642343)) (lf 3211569))) (node (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (node (lf 12685025445) (lf 131948912263196) (lf 12685025445) (lf 12685025445)) (node (lf 53331750395977) (lf 1022420478901846028) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 8559982887014198624278) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961376916589078724614) (lf 139646432690181) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538930286613) (lf 125351037190174) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 124809469181978) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 108862389141536) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 1135019264605519877) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860061) (lf 9372062977818008420398) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025113761) (lf 2056254) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227907) (lf 14899937368) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 1135043454465704056) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 9371909871923351961676) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 693632412101591054) (lf 132506789388457) (lf 132506789388457)) (lf 3227973))) (node (node (node (lf 1630343) (lf 102258473926661) (lf 1630343) (lf 1630343)) (node (lf 34637904994347) (lf 1135033558256893980) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206673) (lf 1022431474152505358) (lf 15101206673) (lf 15101206673)) (node (lf 8892402629997261095088) (lf 6936696432321592819738) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 1116988374025961518) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 1144039658134208542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 138003474546720) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 96768163708966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 1135024762768031830) (lf 14564139161) (lf 14564139161)) (node (lf 12685090993) (lf 8486529193584326639668) (lf 12685090993) (lf 12685090993)) (node (lf 1876069) (lf 15235481688) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 1368103) (lf 138546786844700) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 9150666042126304673878) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 107761669537806) (lf 811051) (lf 811051)) (lf 3227993))) (node (node (node (lf 1384581) (lf 136348368306204) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 837768490630152222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134467) (lf 1022431474555158548) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 846761396502233114) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1135006071204577332) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 8486313017503677579310) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1022413883576811558) (lf 15101272217) (lf 15101272217)) (node (lf 1121530463204868280) (lf 127555160834096) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537319477275) (lf 1035951068658057312) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 5903633720499123699724) (lf 57731273252903) (lf 57731273252903)) (lf 3195163)) (node (node (lf 3288670245) (lf 1026919677798285340) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 8486529217773582450784) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 8559982885914686996500) (lf 1663147) (lf 1663147)) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1532075) (lf 1135019264605519900) (lf 1532075) (lf 1532075)) (node (lf 13624729743) (lf 9298276037806919712880) (lf 13624729743) (lf 13624729743)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 123154362794014) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1080976068271767582) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854576788) (lf 16845553686) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114405) (lf 127553684439066) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1144016568860000314) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1135002771931217966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010940118) (lf 15235219512) (lf 139653010940118) (lf 139653010940118)) (node (lf 1720444884832141422) (lf 14765555780) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 34636696838159) (lf 1080990363466727526) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023044291) (lf 9298194943326812946490) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 14765096972) (lf 62129454227529) (lf 62129454227529)) (lf 3309881))) (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 15906250893) (lf 1026943867054456860) (lf 15906250893) (lf 15906250893)) (node (lf 62128917192721) (lf 124809469067276) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 990879889018322966) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 810743599498428462) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 138546787336222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 16845586458) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 14899478560) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475609) (lf 1144026464464650316) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 8486340042399976734772) (lf 16980091067) (lf 16980091067)) (node (lf 123709622460577) (lf 1022435875957178438) (lf 123709622460577) (lf 123709622460577)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1144052852877934716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 9150593979034708475980) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 6493974567954688507918) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211591))) (node (node (node (lf 598023) (lf 117653515763717) (lf 598023) (lf 598023)) (node (lf 34637770711055) (lf 1144046255204073500) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353741) (lf 1044959917650018318) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 7969714100451206758426) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 1144009971790233646) (lf 14026940559) (lf 14026940559)) (node (lf 12416606359) (lf 1144040757645852702) (lf 12416606359) (lf 12416606359)) (node (lf 12691900403601495359512) (lf 15235022880) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496542763149099064) (lf 1044956070969933862) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 50031738724379) (lf 125353251864666) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442483872) (lf 9150620987438333214772) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076771388835266596) (lf 2056412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293455)) (node (node (lf 10847144907794660253702) (lf 918829986595848220) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663171) (lf 9372062999808240975958) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 122060555796494) (lf 1941731) (lf 1941731)) (lf 3391835))) (node (node (node (lf 1646737) (lf 138547391594524) (lf 1646737) (lf 1646737)) (node (lf 1369121227842846736) (lf 1116991671687872542) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832787605) (lf 124809469132820) (lf 14832787605) (lf 14832787605)) (node (lf 2023603) (lf 990895282449776666) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 963872583764852794) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 7896044228741662457902) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930329) (lf 1022435873809694758) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 107764488110136) (lf 1007675) (lf 1007675))) (node (node (lf 18143888187405) (lf 1135030260460388448) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 9371909862027747311674) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 990876589812301836) (lf 131407277777063) (lf 131407277777063)) (lf 3244321)) (node (node (lf 7046832169) (lf 1135006070465789980) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 9150666047623862812768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 7969714097152671875092) (lf 8389533805) (lf 8389533805)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1026938369496236060) (lf 11745452171) (lf 11745452171)) (node (lf 16040845455) (lf 1022398488668962828) (lf 16040845455) (lf 16040845455)) (node (lf 7449927727) (lf 14765162516) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 131950321729566) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 117653784674334) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 1022420479841370138) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072821) (lf 999900283083882528) (lf 2072821) (lf 2072821))) (node (node (lf 10256777031044749778950) (lf 112159112249420) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1126003273486450858) (lf 9150593962542034059310) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556769312) (lf 124809469460540) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 14765572166) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528793629) (lf 1117019160485757030) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899528773) (lf 9372026955618059157562) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 81373390077966) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440955))) (node (node (node (lf 1105927) (lf 125353386082309) (lf 1105927) (lf 1105927)) (node (lf 15906349197) (lf 1135030259721961500) (lf 15906349197) (lf 15906349197)) (node (lf 101553901350691461164236816) (lf 1022399588314824718) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 103364159832086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 963865986695086126) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 1080987063388209182) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1022418281220735008) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 101166076067876) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 1026938371710943318) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 7896125296833490157620) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976446263456) (lf 16845946950) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260681)) (node (node (lf 10773132748219717271556) (lf 112155286552604) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012101) (lf 9298239989218691383372) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 999887087736193038) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 9060433948) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221927) (lf 837765192095219742) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609772716176) (lf 1022401787740766228) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 87971265249306) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 98964972716084) (lf 11879587985) (lf 11879587985)) (node (lf 12013854871) (lf 1135043453861691422) (lf 12013854871) (lf 12013854871)) (node (lf 16711885015) (lf 1022418281489170468) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238713) (lf 103365904662576) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102264984453258) (lf 136348368306266) (lf 102264984453258) (lf 102264984453258)) (node (lf 12349472928) (lf 9372062981116543303732) (lf 12349472928) (lf 12349472928)) (node (lf 128108474179749) (lf 15571116136) (lf 128108474179749) (lf 128108474179749)) (lf 3227925)) (node (node (lf 15503515811) (lf 1116988373152940060) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1080989262411497562) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 127552879132686) (lf 1958115) (lf 1958115)) (lf 3539291))) (node (node (node (lf 7379454317793767374980) (lf 139647037456412) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 963872580610506782) (lf 16174686383) (lf 16174686383)) (node (lf 14832836757) (lf 1130488178931875862) (lf 14832836757) (lf 14832836757)) (node (lf 1859795) (lf 122056125956122) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1008908580038639674) (lf 12013756563) (lf 12013756563)) (node (lf 1515673) (lf 8486340039101441851438) (lf 1515673) (lf 1515673)) (node (lf 1558312547386998810) (lf 1022418282294476848) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072701) (lf 107764756545596) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962132) (lf 1035953267681312868) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125907840344261) (lf 1116994970223067194) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 6936696424625011425292) (lf 135805189808295) (lf 135805189808295)) (lf 3227941)) (node (node (lf 12416524455) (lf 102260621656092) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 9372063005305799114848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 87970862596116) (lf 8389501005) (lf 8389501005)) (lf 3359083))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 1116994970222805020) (lf 12416589993) (lf 12416589993)) (node (lf 14966988999) (lf 9372026978707803340900) (lf 14966988999) (lf 14966988999)) (node (lf 16980484325) (lf 828743699457835028) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 102263641554974) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 1080966172666970142) (lf 16174686377) (lf 16174686377)) (node (lf 16443482261) (lf 1022418280549646358) (lf 16443482261) (lf 16443482261)) (node (lf 8389599349) (lf 114359544709146) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 1080966174076698682) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 7896125293534955274286) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218701) (lf 1044959919931719728) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 14899707964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121435) (lf 1117018059967332359) (lf 34636831121435) (lf 34636831121435)) (node (lf 12027664485213765386246) (lf 9298167921729048674362) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 12684976293) (lf 1144031961552699420) (lf 12684976293) (lf 12684976293)) (node (lf 1071978771065127054) (lf 1022408384273760268) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194287) (lf 693636810148102166) (lf 16175194287) (lf 16175194287))) (node (node (lf 918813498284261508) (lf 138547391594526) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 1135024762163740702) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022435873004388378) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 972865486348337184) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 1035940073407561804) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 9298239972726016966702) (lf 1548349) (lf 1548349)) (node (lf 123710025212065) (lf 124809065988158) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204511707358) (lf 14899871824) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 15100813465) (lf 1144046255204073477) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 8855401037858544992332) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915977) (lf 999881590177972238) (lf 136904835915977) (lf 136904835915977)) (lf 3350935))) (node (node (node (lf 1171591) (lf 98959536390149) (lf 1171591) (lf 1171591)) (node (lf 1062952877562298508) (lf 1135032458745249820) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15101206729) (lf 1022407284896333838) (lf 15101206729) (lf 15101206729)) (node (lf 132506789224625) (lf 14765178902) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 1026916381612605486) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 1080989262411497502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1022431475360464928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 14765293604) (lf 2023639) (lf 2023639))) (node (node (lf 14563877013) (lf 1080981567373705302) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705567) (lf 1135006070466101300) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 15235416144) (lf 1892579) (lf 1892579)) (lf 3244301)) (node (node (lf 15369314469) (lf 126450682544156) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 101164599672846) (lf 909387) (lf 909387)) (lf 3424599))) (node (node (node (lf 1646727) (lf 125353386082332) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 1116988373152940062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 1022420479438716948) (lf 1761491) (lf 1761491)) (node (lf 2056437) (lf 96767358402586) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 1116991672560844852) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 810743596478529582) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043033) (lf 124809469263908) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 118759067680816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 1026943869269082208) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 8855355991966666555450) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 5903624713299868942348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227927)) (node (node (lf 3288670247) (lf 963869282075574300) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849541) (lf 1135043453861691482) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 693635710636474388) (lf 1859755) (lf 1859755)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 112156226453532) (lf 3959808043) (lf 3959808043)) (node (lf 14966988943) (lf 9298240003512342544486) (lf 14966988943) (lf 14966988943)) (node (lf 2072813) (lf 8560136008302017871892) (lf 2072813) (lf 2072813))) (node (node (lf 10403045515) (lf 8926216222) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 963882476215304222) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854691476) (lf 124809469149206) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566517) (lf 122060555894810) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 1135009369605242938) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 9298122879135705120814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862871) (lf 1022431476971077688) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548160517701820) (lf 1818686) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 17044242358287) (lf 1144039658604183652) (lf 17044242358287) (lf 17044242358287)) (node (lf 14430052551) (lf 9371972912422530613306) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243913) (lf 9395748876) (lf 62129454243913) (lf 62129454243913)) (lf 3244337))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 11879620749) (lf 136347495645212) (lf 11879620749) (lf 11879620749)) (node (lf 62128917192781) (lf 1022425976460066828) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089199) (lf 84672461881366) (lf 2089199) (lf 2089199))) (node (node (lf 9961448974183116652550) (lf 139646903238686) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 126450683035678) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 138003608715290) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 8560226086891635212320) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 1135019265209892940) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810909) (lf 9372080992216517935150) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961617) (lf 15235317828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326211) (lf 1818844) (lf 3326211) (lf 3326211))) (node (node (lf 11208532131) (lf 1135043454599921784) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 1080976068271882316) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 999883789201260558) (lf 136904835899593) (lf 136904835899593)) (lf 3260741))) (node (node (node (lf 139271) (lf 102263641554972) (lf 139271) (lf 139271)) (node (lf 34637904994343) (lf 1144040757645852700) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948497) (lf 1022435872199081998) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919390896) (lf 720660606935629850) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 1116988374160179246) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 1080990361923141662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 124809469231136) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164280) (lf 101166210285606) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 1144031962022789206) (lf 1269787) (lf 1269787)) (node (lf 12685090977) (lf 8855464075059188760628) (lf 12685090977) (lf 12685090977)) (node (lf 57731139018789) (lf 16846094424) (lf 57731139018789) (lf 57731139018789)) (lf 3211535)) (node (node (lf 56628003282983) (lf 139646432690204) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679563) (lf 9298239994716249522262) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 108861181181966) (lf 614443) (lf 614443)) (lf 3277145))) (node (node (node (lf 1646725) (lf 136347495137287) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 98962086723614) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1022435872601735188) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 7231970438291049119770) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1144013270325116980) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423310975000) (lf 9150395804158429397038) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16711885001) (lf 124805710331942) (lf 16711885001) (lf 16711885001)) (node (lf 1024123) (lf 846777889176649784) (lf 1024123) (lf 1024123))) (node (node (lf 15944730714125) (lf 1080987064797626464) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953832472922519257092) (lf 8486466146488078221370) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 5903651734897633214476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490077)) (node (node (lf 3825541157) (lf 1035926877187244060) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 84672327663636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1400971) (lf 1144026463994478620) (lf 1400971) (lf 1400971)) (node (lf 14966939791) (lf 9372063014101892137072) (lf 14966939791) (lf 14966939791)) (node (lf 8523751535) (lf 114359142055956) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 125353251864606) (lf 13624369291) (lf 13624369291)) (node (lf 1482931) (lf 1117004865827602462) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1022405086678351898) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 6493992592248802672672) (lf 2040053) (lf 2040053))) (node (node (lf 10256524826167014998022) (lf 1144016568389681159) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124557991190806554) (lf 1144009971320176686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 16845832248) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 14899773508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 1117019159478976517) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 9371981919621785370682) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 14899314700) (lf 62129454227497) (lf 62129454227497)) (lf 3326265))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 12684927117) (lf 1035951066443415580) (lf 12684927117) (lf 12684927117)) (node (lf 12396644407632368042000) (lf 1044959917515800588) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129454063665) (lf 999887088273063958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783705509597364358) (lf 837765197128482862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 139646433181726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 1022407286104293408) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 127554087092256) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959257) (lf 117656670388310) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 8855274923874838855732) (lf 12685107381) (lf 12685107381)) (node (lf 1013431976714764496) (lf 124809469542470) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178761)) (node (node (lf 1351717) (lf 95660598870044) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 8855473095452583051340) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 720654009865863182) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227975))) (node (node (node (lf 335889) (lf 117656670355484) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 1135043453861691420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 15234875406) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 990879889286758426) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 12416508055) (lf 1117024657037197342) (lf 12416508055) (lf 12416508055)) (node (lf 12691900407449987383320) (lf 16845635616) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 14765309990) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738740763) (lf 126452763508826) (lf 50031738740763) (lf 50031738740763)) (node (lf 12617973936) (lf 9150666023434607001652) (lf 12617973936) (lf 12617973936)) (node (lf 130307766132933) (lf 127558584352872) (lf 130307766132933) (lf 130307766132933)) (lf 3326223)) (node (node (lf 11745435815) (lf 963865983540641820) (lf 11745435815) (lf 11745435815)) (node (lf 1663115) (lf 1080987063388209242) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 1044956069359321102) (lf 2056429) (lf 2056429)) (lf 3440987))) (node (node (node (lf 1384601) (lf 138546786828295) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1135006070465789982) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14161584277) (lf 1044959918052671508) (lf 14161584277) (lf 14161584277)) (node (lf 2056419) (lf 999902481704517658) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 837765194242801710) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 124809469280294) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072827) (lf 14765457464) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477269) (lf 1144037459580928096) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907840311491) (lf 1008908577555562554) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 999883789067042828) (lf 135805324288167) (lf 135805324288167)) (lf 3277089)) (node (node (lf 7046897705) (lf 1144013269854748700) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 9298240000213807661152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 990879888884105236) (lf 7584194637) (lf 7584194637)) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 1035945568885194780) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065159878) (lf 1022399588180606988) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735087) (lf 14899380244) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 131950455947294) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 1008923970718318622) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788998) (lf 1130506870898262042) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549813) (lf 7969840204539308245024) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 1008918475643289676) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 9371954891426951331886) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 193520556703776) (lf 1044959920737026108) (lf 193520556703776) (lf 193520556703776)) (node (lf 140204310388959) (lf 14899789894) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10625473221738958618640) (lf 1135033558861054054) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436416071) (lf 9298276008120105762874) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 5682272792713718054926) (lf 132506789404901) (lf 132506789404901)) (lf 3473723))) (node (node (node (lf 122887) (lf 126452897726469) (lf 122887) (lf 122887)) (node (lf 846773498378748044) (lf 1144037459110920220) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027432137) (lf 1130485979371716622) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488242360368) (lf 10066837526) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473615) (lf 95666437832750) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 1117015860944044062) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 1022420480244023328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 846766894060372004) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 1026938371845161046) (lf 12416393367) (lf 12416393367)) (node (lf 2072765) (lf 9150503893848021368884) (lf 2072765) (lf 2072765)) (node (lf 1013430876934635680) (lf 1022435876628267088) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293449)) (node (node (lf 10773348927599102173188) (lf 117653515780124) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14564335817) (lf 9372026965513663807564) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 87970459942926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244369))) (node (node (node (lf 1106053) (lf 123154228576284) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 963865983540641822) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1022405086275698708) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8560036932408750424090) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1008905281503756340) (lf 14027071633) (lf 14027071633)) (node (lf 16577257623) (lf 1144050653250650142) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 124805576114212) (lf 14564384921) (lf 14564384921)) (node (lf 136905641107641) (lf 11811668016) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403070090) (lf 138547391594586) (lf 10403070090) (lf 10403070090)) (node (lf 103366442483872) (lf 9372080995515052818484) (lf 103366442483872) (lf 103366442483872)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301)) (lf 3277077)) (node (node (lf 15503581351) (lf 1135002771930857500) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 1080990361923141722) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 5903633724897170210836) (lf 2056431) (lf 2056431)) (lf 3318163))) (node (node (node (lf 1138699) (lf 95666437472286) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 102260621656094) (lf 11879702697) (lf 11879702697)) (node (lf 16443449541) (lf 1022405086409916438) (lf 16443449541) (lf 16443449541)) (node (lf 1859763) (lf 10335272986) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1008908580172857402) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 8855274920576303972398) (lf 2039993) (lf 2039993)) (node (lf 12765696388194831515674) (lf 1022431476434206768) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 108864268189756) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478020867438799962124) (lf 1080989263820882020) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15369576645) (lf 1135009369000984634) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 7231844329804901122060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260709)) (node (node (lf 15637749927) (lf 1008908577555300380) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 9150621013826612281444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 738671706910261268) (lf 16175177957) (lf 16175177957)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p28603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x406e3d487a2967f184459f86f52042208441887d3168a0f2480d8a74a05709ec13247f990161fe2814c3970afd20be41787990e2f1bc438b865d061d409e7b88820a04b18ec811c26f04c9408637a85f10dfe1a343058b50a03f118427c501d8dea406e0ab84fca03320943f150178d5e186c38a501584360c827e9c7e71fa5404e2218422a0230f3c1fa500f877a01f23bbc777201b1cf402e500b8df60cd43875009840a16f23cac7df0f29401e23084a29fe713647f950058c2e3f7a801c7350e29400633a831c9fff185c38a4ffd8a0a1c323ffc6270c9d1c3619a870c8ba31ffc2e8470d8df61a743864fb38c4e0992390c6bf0e411cc639888228e6b1bcc41788330e6a1cc441087d51f66170c3824fc38de60f242fe8fc29ff71cd441087009ff3086c2f74ff787a217ba7fac38107e93f7e37987e71fbe3f4a7f9c46709853f7e3e987150e6a19547ef4ff190621f4a7e9c6f309fa13ec2e38fd28e371bc438d4fef80ea01e40d54fed872e16da3f3c6ef105e20cc39a873110421f547f647338e661f9a7a0c6fb1e813fb627e84fb0b86195c37f44c7866a3d2218fc6fb063d11a6234846b00551306263867309810f561eb83d500553fae37886ff1f6e3fa637886af0c361c5a7f3c5470c560e5c36185849fcb0f3c7e34fe383fe07e42b14fe18a8e152c0f047fd8ba2208441887fc9f2f18147cb824104fa07823edc7330fb53f7e41086fe9fbb0a7c0a783258df60c921e9c8250fa90f461e983d100553db67b687d49fb700a40af4fd9829e3daa7ebc5890ae13f563fb88349fa7196c38a4fd18a92152c01543218df60c827e7c6b10e291ef640587bc8a0f141c306870e9f9b08541998f489f9718ec402c823104a20127e4cf3710053f1e3088f909f8b0f243788fc390661cc43ea882f0e6a208437f865709f13f0630b8fbf8de21c5a7dec8211f731cd47dc4fbb8a8a182c7c84fb9905e1c527dbcfad105d1fde40c87f69f6b0cfc3854fb38de613e432b87028e2b1bc438a4fb18a0a1a743844faf8fa63eb641888208f17202c3c54fab85fe1ba239ec8010e7915d6151868301f60b9212ec04b0aea09740f042d1807207e40d781ca858f0b1c33682d09f531d6c40f87729f4f030c0cf4fa581ea03cc3414fa38d8e048a7d0c29705c93e7e01b82970546044a2dbc6c50b6d3abe1d783ab1d5d3e7601b814500f93e6e35282ca9f33012c108821303c13e5e0fd81f904813e5630486030b713e4e2098f930732101c1b283f49f270ec41d983f49f231bec10a85ee9f1f18ac1e785ee9d2f07d40f88e969f1b012c0fe807c9f1703c40894f8983e60bba000c00b000207bc0de4f8781e205140894f85809a0edc03e4f839d6e18dc7584f81814e18441204f7f86a63b7a3bdc81f0ef51ece40e87b29efb1be435a8f7a88a3114403e47078dde1e643d087350e6620843ed84fb09fa195c2e187069ef718c43914f79862a198427f470b8dee181c34d870a9eef0c1c184807c9eeb0bfc1ac4f73878201f27b8c8310f313046608851a9edf20c43f04f6d8e6220ca7b5c6fb042a0c86199832096432c845674f538dee1a747a9435586760d5279ac69d053e1bec19a8f350e153da637b860f0d3a0cfc3854f6785320b3a7b2c5450ac13d8e3b388110ea13d8636386829ebf0c141654f5d87761b8a7adc157062d3d0e14f868298233cdc3f04bb785320c72590cbb7181a30445908f43181e1a4c7acc6f71ea7183c3854f439e962e441a38f431ea53d5e0e48f558a8a0e042b44f4b842a3d2637d829f06392c865db8c0d18221bc4590834717221aec19a82ff181e29240ce8f4910461cc43f1851d09963ce634b86e696430c9c6088b210dee1bec6078bdf1722055c7a54b2198221bc479c8b9116421cd44108335181e3d2619387030d1e0cdc5a94b21905e1f4c6088f3917221bc438c871b053e196c2e3861f1642086c192814f1e913ce61938f39181e3d4e7a78a489ea31bc47a84f4b8de23d2a7a8c7190e3619542e087009e9f1bc40a88f4b9e961cd441087030caa196438c83111e9b20cc3cdc8250f353d2e3788799105e0c4432e87189e731bc479c879b0f421cc439988330fb61bc438c871b0cb6171c52481511e9314045ef4f3d852a0c3a736c6f70e152ede79e8c0f0dee30447368b911e922edc1a48b211e830a7c10d831c9e6b176c18e4bb798221aa437887191cda2e447a48f3d181e1bdc34e8f41176e3cd45ef4f499e7a0cd46074e6d9e7a303c60886a90de20d1c38c88330e621e6c7368f399e920c9c188829506822d4a736cc110d521bc41a3871910661cc43cd8f3d181e1bdc79c8e6d029e0c4414a8b530c1e1a7c5db87109cdb30441a38f491cd93ce679c8f4982a2292279ccc110d521bc41a387191e7a303c5db8f4716a60ca45244bb790661cc43ea8509176e3ce45ef4f478d3e3d1637b8f418c1e1c4279ec68718221aa43788f3f1e82208439a882f0e320d1c5c88f3d17bd3d063438c110de21c0c7a08b911e870cb45244f41842a1bec193831d053229241978b529e7f1bc43e987d50e6a1cc441088330dfe170438a4f3d8df61bc438a829f0b8e187c27e8b21029e086c1924f3b82ae083c27d8661062d3ce61e484fc863f0a7c18f47278df21c9a79bc831105d3cd60a98a488b6f151c31681df0b0916d62da807b0b6d) (q (ReplayFast.packedGroup 6 0x20cc41287d509fd0c3e37a830e862f1bd418b43118dea0c4218ac6f506291bfe37786fe8e0b1bbc38244fd8de613f227cc6f309f113ee37984fa89ff1bcc27f45538a82154a2aac5410aa90a36302828ca0e71be48394e9d88863a7280cc603203142163019084a063084481847218df21c827d1c0491f4509760fd825c9fc715147f145078dee141a5dbc6fb176d3e1e01b8f869f1700dc7c541e1809607821ccc04d07311c9637c87248e471be439147298df21ca2053c035014d06d62a581b486d715241b54113806e044a2c2c5470b09048e0248122816f011c05b45638a8a158a2b3c5450acd160e2a385828b03151c2c0457f8a8e15fa0e5c03903950e0e01d8382863b1bec18e43238df60c8a2b2c5450ac915a62a285688e231bdc388470f8dee1c3a384c6f70e1136ae01c8daaa07f17fc81f507b8c0a41ea7f0c04b1fc142b60669035873e40d2049c0b70122024c2f750ab9bba061474a4e239dda3b9c3658eda9bbf0e642a483690d0535b66b68ddf02de388a854c5e70442087c34190a788da11bc01550a59d4a3c0428c8f02a147179c2f280991fa1428630d8570a13f19a433886e2a13b011c0258266a0d7151c0ef906aa0531ae431285470b4a40a284dc04d09811c7630e86af0e3940ee34b903a851b0a346f94f5d9b96094476945618d2a3d742b04e99823e3a6284cce6702d6361a846c6b90d2e421e26e86e69647187c30d8b22a0bb119c24846ed8d2e4172375c6eb0cca1bb2838c141027e1b9a74ec625079e109274cc4e7098138d6829802701ee078417543018d7616cc18086e49bf33a646fc82af1d3936ae032801f0395366e6d58d5f02de366a6ddce571c6a063c6dd5063803600740af50198c4a110c3274f998d2e13bc3714df38c4a113c32744498c4a16c422486488f331bbc3cc47eba02e1c0679b87ea803341ec82f903d20c6006401d903f212e423438088b311c2235c47785f90d1a230610788c0920b1aec83848c1868a421a380d03d20c6425c84680190dde00ec81f8701118a24044c7828b068a187c7d68f3d12f61e8c35787a910761c72380c5f90d1e1bbc01a803900da241414582430d760bfc7d685e31f320d7432782e3032e10ac33686e7099614d446087010a431484411d0191045241684680191be624141a28343115d241684689150516187c7d689050d5e400c47c4df38bf21a3c8468019006a00e46f9861f0516090c106882f05163eb434780191fd6241284bc03500720c9c84ac28b0491421e30f882f8dde20ba836c0370076421a6f9c03b207e37cc4c7401980be01b400c906ca1271a342fc90918dde1c02847c28b042a090a836c6bb053e41c40f085a520d9423635a9072a117417c47750899d8238441578ef0a10f13ac2465085806a00ec22a83fea10705bc64b5081806e00e434c8f66a0ff189422584268e071bbc3814f3d841e3cf2835c5a50d6e41aa83ecdfd1b0a05bc72e4ffb8c4a112c3274fad8b4a18843254e5188c213ea417c7011f5a20ba6becd711afa05bc7264d7182d205d46b84df38bf21a3c377891511aa083c14a8799061d35fe01b8035007637cc6bf816f1ca11e667fd8798a0c741ec35d88d120da16944cf903d0c3a00d401c828b0486178c3919062a0f700d401c827d0422090a82fc69920bd41e6145906ea0c726cc3579062a0bf00dc01c829720bd41de0f28cf8a0eb18942258648a0e7188c391507185fe0b8a837c2ff06b941b634b9064a0d718842c05069806e00ec24884cb0a351f4e3e988310fc2146a833c6270506192a832c2ff0d761b9281fc545207d418e01a803904920c9c19d88eb04861bc41068215121e0d1438e829510661e6c1875061853e0b8a81fc6950b52158281ed03d006a00e481f85eb20c2191c12147f190161fc2830c5df0516193a82fc2ff059941762758490a087186c2b7473b90221cec02e50358876334681a805c8ef701743bd81bc98fb1fbc40c882698a704fc03e4c41894e356a61fcc7d18a6310425c8183187d31f60c4818518fa12e46574c81a08a410c3734c4599a2326462284b9031e320282dc7c90ec720743b150438292410a826d04d0ecd41663e5875b903e1d6a82bc50b1aa91f363e6881120931dd40d2504781ce046281ed03f0b6640f42ef90490c9e0bfc823505588b601f2823c66f0cce1b9c33d866f20aa415c823807ca0af037c1ae50558cf619bc829c04900960baa407c819101e198a828c8110f99413e3b8874d903a1d32826c8110ee94126824866f0cce412e17f86e68e8b207c3a25049a07e19bc33d86e1208240fc81e86e10cf619bc147904782820b92822c14b2087037403e50418092012c173503f8cce19bc17f86e4a07b19bc2ef86670b6219241df86e2a07713c4373477b8ef61ce281cc4d70e7b017439e87cea06b40d439d443d875604dc28c84d7087a40de3e6903590221efa3bec8110ef926464c7899100f90a4606a807c82c7053403e416182c600840b0428f85220a3c03e503184fa189c1344501862640c4280449585d60b8c07b813f02451236246866b092940ce0ce851e9ef71be47bd50318f461ea43ee502f8df21af43148722a05b147c7b7cf6f0fa53ec637b8fb0967f2cfc7e68b38a003400439147c790321f1a59fcb3f0c1e2d6a764cf170a9e3b22810c0e100f93de637a81551ef1) (ReplayFast.packedGroup 6 0xeac6a151f18d5e3fa47ea88009eb70ec47ad51ef8f8620d28f6c1ad037947ae37d829f1ec147a63368322a3cf3edc3824feb9fd609a28f2c62b03ba16128f1c75b0ec947861b5802aa3bf02240af51dd811e057a8edc61f1f7d36de0c78db6a3b3086c7bd86750649475e3438702a3ab1d243af51d384360c928e7d00d239d47463548718a39f1f3c26a51cd8d7645928e5c6b10e3147260ef82eaa38f17f438251c581ee048a8e1c65b2383171c27c50cd85f243328dfc6550dfd46f631791bb8d821c8a8dcc6a922e146de3528682a34b1f743ed901b107246928dac60f231946ce31586c3072e15fa8d8c3c30b7d46be2e78316a35b20cc3cd8816a35728848d4c4612249469e1a48718a34b0d1c38d87190b92197418b519b8692466a8d1c2f323430a5c7cd519f8cba3efa8cec32b1015466e30f871aa19b0a5c86651778d7645da8ccc2f306b1465e199912ca32b1b047bd51938d56203a8c8c0dd0355463e34f833d1cd9463619f8e6ca3170a840f051898686083c40b51878b8a0c528c2c2ff2119460e2e29090a3030a5c17c82c8a2ff0844122517d842209a28bdc2110bdd45e60ab8314a2ef1a5c825517586321a0a8b9c3d50bdd435635190d4a2e31bfc7db8718a2df0f3c88dc62b223545b6043802a8e5318c439450ff8d1e43fa8b5c32d0e0e1f528b4c6b522c9459e2fe90d0a2cb1a6418286e6a2c73cfc7e951618392158a8afc7e70e3145762e784fca2b7161c2c0515982ae0c5c2e7901c9eaf1a847ab5157839215a28aac21b2231454e19791518d1e1c0a8a7c66310411dde3bb819ea29b1a1c85f4f5f8d323d7a8a5c5ed048945263838310a28f035c1fc5145a28a2d641948b9aa28b0cbc1968b36a28701cc03b81aaa28301d41c1513f88ce123a89ecfaf09f944ee1ba848aa27305441885137847217ba89ac75b0e6d44ce0e491318c1615a2897c295062920661a38818a25b085418e512b85321a0a894c8230a3933466688438a24f1f6c41c8718a24b1aa43439114a2471cc437f51218bf21a3437f511f842a4462110c21f044211a288ec1c10481446e1cb841ea2330cc45db51178b4242ea35ec6bd0c521ca288acf3f09f2170c2e38fbd0dfd444e79b84f90b8e1c52888c7db09f5443e26586cca21b3edc848510b8306128a884d091204e0c42883c467091544160c18e3ea20720ac37f510187a613e287fc32f212143f60ce8eb4a1f70dbc3d3805ca1f31f7c40945618b5e15821bec60906fa3d9287bc327212143d617682c8a18f181c86350f3811e02da878c69709de1b9a877c731102943b60d48f76a1d7082c2dc50e98d12162c36750e7841616f2872c7890e71438e0f5873aa1c3051408950df84360c7286ed0d109f9436e1a387a30fa942ee30490baa1b315141c0849121af3e9408942778e721e2413b50d583920b22869c5030a7d43467d79090a19f0e042454f6f833a054c7b750cd8d320b2a865c11b0ec61cba864c6a11ec9431e34d8f649feb11041e786090a063fd2862c6091fe90a0622083cf083d09fe140827f00f91c863188720a18718c439350c1852a0c5a7b7c4fb1ede147285fc5fd0dfd42f630486a121770e047b250b98d0e42de2fe90a1216b3ebc37f50b3a04e0c4a858c62f0e4142be30685090e1142b606f81aaa143118484ac3c909f1423e31785110e51411e6df818b1b51410e10485b8a06b0a24142807ca03f054c800c3c909f909e639c878904f13fae068807c9f8b17f47f54f97899a1b327c9c20f062d3e0610485bc9ef31ad43924f2d8f8e127a210c5e108413be677c86cb1e593d6e1b283989e9f162c3664f3d808a42b279dc0452069140637a85009c6b0d0c79d4093808e024a622c2a31c6930fe61f8c449ca30f247bc4495a0a612526b8c04b1f2d20c601a8f808ac315142b0443d819610f2412c6f92001207e2fa8fc4903b01347c94819865a3d3a40bc6f51eb520462a190a08e3b1bc438e480d82ee35c2405c6f51e79202602090469003150c82147fb8c0a42523fac605211d1fbe3788e508fdb1bcc80f43138dea0c4a2a8c5410aa1041e01781068adf150c2b741bd806206f21b8c03306e10dbe019836e814300b4050409d805a027204fc02d013d046e020811a8233010408c411d8082047208bc041022d042e017810a815700fc05540af807e02ba056c03f0159074e02181d283a3010c0e8437380660dca0dfc031037d075602181d4821300bc0844389808a0e221c5c04507150e1e0228386871b01141c647198de21c622b8c5430ae11fa641287ec8cc720c433147df90621fd23e2c8310f891ebe40087ae8f0f20043c3477f90021dfa3a4c8010e911d4e40087528f8320043e047b990021ee2396c8110e591eb640887ac8f0b20443c2476790221d9a3aec8110eb91ede40887b68edf1fa43b745d1901617423e8c80b10111f0e40c88168f2720643c947b190321fba3d3c7a70f611eee3d387fa8f571e9c3e847a98f4e1f0a3d2c7a70f751e463ef87a48f131f7c3c847838fbe1e223c0c7df0f011cae40f872a8edb207c3d54741903e1db239fc81d0f05198e406866280bb1d0402e47398e7e017239bc73900b91cbe39b805c80271cbc009472d8e5a004a395c72b00251e8e3d187a910763efa7ebc6150a863f5a3eac34702ae0c4433086f10626173c32e85c91f7e))) (q (q (ReplayFast.packedGroup 6 0x374c2388483097b373425e8d9c896b0da40218dc3008a373c0248c5918ae0b7c16e82d71b8e238c25784b5211a374c35082d125d237049738ddc91c7371c0218dc3008a373c7ad8dcd1bbe1a5c35082d11b824ba46ee92e70a9e374c471848324454ba60ff92ec9bbf01146e78f5b1b8e010c6e18c591bbe0ed41db90f11ba64ba416892ef8c163d92974cddd1b9a37042b392e8a5db0edc2dd52e78d421a5c97486cb1b9a23a42449223855e36723e5c0ef02250da60218dc3008a373c62c8c570d4a488c35280431b8601146e78c5918ae1f2c976813f02820da46e38dd30af21b2c6ee47cb8552001c02892ed02224b9c6ce87cb0eb6042a976c6a50086370c62c8c5705be0b5c2ba8122a5d70cc418f52e780a2015409e81411b7e374c97384d6a5d31b2c2a789868f5f1ebc3e744bd855e153c47144b5896a12f43415223896a12f491141a38eea068a1b4c07907320da416f9222a5cf01146e785191ba2101c6ed52e59f46488a971c13b027e36741578dc6a15f1a74857449f88c2127a970c29f0d8a0b9210fc2a5043e0c7296fc14302254b762b482051ec94b6e308824693bb1a244ee52d98d6a1c8a96bc0d901c20fe28a3c0df228d4b5606b83faa5a7034487952d18d2e3d0a967c65106a61baa966cf7700fa16cc3754fb99f72204a965c46723d54b2624883f1091d46de23391b6a58f1aec17252c58d62118488a5167a2ce4282961d10d0e294b0634e87088ca70a3c328c6530ba6194295fc60308aa1922311c62323754af609e8122a5771ab426692b98dfe4ade87786cca56b15bc3668385099612fa3efc7df10414ace41487d10c714ac61cb86c3097d412639d90489e871aec7a152af8856161c31c52ad8b261b32955c2ab0aa54aa634e8e6c9f1f151c7c752a78b4a4192952c697215d3d0e37d8f42a54720d43e186cca5431c0c94fc821253b3cdc80b4f558d423d5294dc6a303924a6619d82c8a52f0784171437986f2154a94ad28b13bd4a4e284870ea5231b3c3e18806a51f18047d844e589ca14f2946d1ef1f7d4a2e3078fb0a513438437352878b421ba2942c82b0e094a0e35a92818c5e1c8a93ec6f90d8248ba930c6170bee10bc31c5203870240fa8f0c6c50d053d1634e8f44851309041238289014d404622090109eaf18447ab50f5906e20d43f887c30aa61b3c0db90f4a2af17d4382512da4fa20da4edc1c90c1609023f4c3050dd50b1e2fa82c70fd22b9c38286ff064e1a1c4ed8b01053244b285dd20310692bb62c9855306f21b3a575c46709ed27762c9855093b71a1c3478aee8fd30b1c2fa86ff0d0e27721bcc7e910290b1e4ed90bf0caa2b942fa8705064e1a3c346868513b22b9c57588b711722b8c57d83050392182c163856905920444087837906fe0a6c0159035042e0902575c3271e952b9630b881f0e29276e57285f513b6276457b8ae7865a1c124edc69715ca17d430b8fdf0dfe1a3434789db15e605544ea49db95ce2bac1c089da95d718448ab89db95f605544ed4ae795c605544e84ae58bea185c34b911f0e0a0c9c37f86550d1a1a3c5758ae5116a22cc88b838121762bb457385871fbe1c540a78837079e49843fc87d10ade18e410a8fbb070a10ac19183ff0d020a9c05191e0a4ff16242a8527d8fa218ea93dc6bb05f23e8293cc5f50dfd49de347832b212149d67e48714a4e717d434786fea4e30e0424951618c1645825f8cfc90c712c865908bf08db716cc00c807c8daf03e407d86db0dae1a0a0dec2af037949be7c783988b031b8436c82d70b0149b607d80f90d0549ae04380cf014e02dc934c3cf0c664922933c011001202b41c387578f4a1d5a932c62d04c9498e073810a87ff174c2f083f887ef0ffc2ec83f687e70fcc1f485eea4c30a9410f83228ec3041c17787950ec1497e30585628e7f1cfc0e8824b016d4976061802d0082039c39b875b24ad496e2ed85ed07f549661e0845d0c87191432185eea4af05d4084525581d205a4084405b80b6016402b87cd8f9a134a929c6e1078616ec2b486e124861e9e2ff85ba884f14bc32744218842109a3a5c36f0f4e1d2a928c0e108b9493e03884f6a49b0fbc22e400f822e003c0e8524b8ba617841fd52498c2245ea923c14b09ed491631b8f3286e316241b852438dc216f2905c5f5241549061d1873aa47f0a5c904523d8d821c9291dc6c50c5a077c2c052398bb217b412042e983de00c4020812b20190b86174867505c148de10583c30dc216fa91ac4f70d2e1adc341447188e211fc341523381fa1a0a918c0e7021148be14b8682a45b0aec08942c5840a009c7d282c50ab6072a915c55d0b7d48a6083922780120272912c2db05aa1a0a911c2dd0d054886074816f0211487e04480a6a43b02540af41d383a61cfc3bc47818f021d8290dc081015a027c3a2874ea433041c8f18118a42f0a8c01551f9a3f21d4238bcf371ee21c5a90ac67f0ce20b9a909cfbf24233d34187520f8116036c053520d8402072a905cfcb0dfd482635d82e2a40f062409491fb01da1d443b38118a01f00ec8075205a01a01743b487a5023600441c352038f861b3a24fc6ad099a127a900c6a508d2124240dc6890d521b3c40d88130fe23cdc2a885c11f7d47fe63e8550a3fb197418751fb810a02b28fcc767022d47de3628584a3eb187c107882ea3e7) (ReplayFast.packedGroup 6 0xa5c179929aa0cb16a434a906482c7081c0b145678d42159a244c47709121a0a9d4c0870c6602da902c63321e5000e902933100064ea29f0c041025a1cea9efc63308454f762ae81caa7b707dc09c873aa7b3181432653d782721b2c26b53d581b60fbc90f53d38ebe042a9e8c5d30bc609027b9c2091ee54e8e04b80950bdd1ebe06d93a285370a6c015436f8f5e0dba895c6fb2255096630183cf1d3a09649e7c0d301254d76402863ca5330a5c94c524f8cd619cc37351f9a6ba03b48fc426b80ea493a131c26b0bc6098a9e6c21104f6014c12253cb8d1e4b0a9e4c27b06ad4f1e30883f4a78b1b1c26253b9853e4ee293fc5f324fd4f0e1798fa0a783126c77f53bf8cda0b929dec32906214eee30182090c8e403c1fa53b985fe0b929dbc5f524ed4ed634392c2a767085c04c4b4f81ce2d3a918c12724613e8e7d1933b0d054ec625c8122a75f0a8c080523381fe48ca9d6c08127593d563048f54a74309549d053ad8176027a9d5c2290bdd4ea63b4811aa74f0d841ce836ea74b011482450598212416426a53a387da029a986c0db26194e862b681d4a73f05a40c181a0a46b0ed40a584a70a5648d41cc46458c8a16fa99cc2af26714e761e19396849340343b48116847f08fc2ed8248a737011498b52018042007400b802724014e66154810aa72f052c9a851e1804e078415191e08f5f1ebc269539582de4e129c9c3b707314e4635081caa71f4bbc0e5538d87e2029a9c5c0d7014d4e267d4819ea70f031c1ef809ea70b020c04f5383873e0e1a9c0c20b00f94cce3ca876a969f049c9998b4ea6ff1764214537d810202ec056537b8b5217fc3255379a4da048a0d2c77303494dde04380cf014d4dd61028f84a6e711cc2419224a6e322c4457807ca4830114920536f802e007403e536d802a006c03e52298e8a48a2575c07100ea2baa9b5c04103061dda1b3c36707054da608986971f4943ee022836121f54d9e10585baa6cb0afc8705255825e49527c3c2bf1f0d022e045808d0bdd4d562559354800f00bc0d287730eea1d6c39d800702114d8e2ae8382a6c30954055535f8eea067a9aec18f23f54c5e0179316a6b728044f6832b148d4d661b0856d07114d5e2828f44a6ab05048e2535388ce13229a8c03501ae01f29a7c405082217ba9a6c39d06c20e1c9a5c36f0eda1ed29a4c68721213d1e28990b086830d047a3425f8bfe41d212cc25904be17ba9a3c49b0231041e07482af020d48ae1de922aa68b149c0d553438ab60b429a0c1410956048a99fc7390f2a0bba99ec13302124164269533b896603ec091533983de0bba99bc1e1004602da2b1c20b0406158a99ac46709ba1a5c2485333a3c60422998c7b9201a00141c341a38192068a997c1a11f5204227b9c0e11ee54cb601983a72019359604280aa901b20346b2816d1ad14cae4e789bb068a26da34fc69f0d36072a616cc2d02f205b4610532989363242993c08f1fa1481e05e9206a64b329c28c8ca4a643179c9904c4d817a3132991c60f0cd24632990c247241a091298fc637198d4c7617c857aa0ef19f4334836d09212d460938b4f81ce045a5a6c5450a8e2d345a8858d169d336666c907719d14c6e15891eca63304dc0978c6ea62f40343af8108a62b033c64ec087016d30b664e816b18594c4e01c8035048d48362a2854b24194c4606680bf18994c3e2848382a5f34be45aa530d87de029a66cc1f103d633623bdc1ad0ef5319e633817702da3172633cc6702d23272985c0c3019630c297bd2f7147548a63ad922899f333e4616817518cd33e60bb8cf8a613006c03080a6a60f0904982c2c10af54c0e6a185191a954c0612082f30af533e60bc8c1c99db33b468381e719f133b60fa81eb19d9488e1da9222a5ff350428c8d48a5fb31bc28c8c6ca5f7331c0b48ca498b731ac24d8c5aa5cf3574471c5450a8e238a82dc11920b6134a471c8e325ce29062c6859314814be62c48b568f9704ec3e5457b8a8a152c2bd52f78a8a151c51b858b14694bd601080a69987153c66152f3819209e2644c04500823222978c0a70042044a976c6710cfa131420384c2a5d335746a686cb1a294b9e2a285471492162c52152e382aa493623084faa447151c2a484a7073145863a2809ca1cb210c422807ca08335346a3851919a9377e1f58c8f87720e0a525c6710cfe410225ac037096923a6338867f05c9238e2a285470f772914528858914951e5e1dc80db07da117239ec0db2499068e39d81a28b3b439413a458185a209922bdc203039512f669b8d490936323a25ac0f101123f42238c07900ee16e21b4cc3902ea31e2178c6170d523efa16ec6a322c1014602080511b51015639e84d280a7174c2ed826880a301140218dcf1b8612d42bc857b0afa238c02886e30b021b92028cc5718b2010c6e180451b9e12d42be88e30af20da40288dd305ba11c4977405186d215340218dc305ae371c0228dcf096a15e46ee856b00a2015402986cb0b3a1eec3cb82f086d30da40218dc305ae371c62b8c59008a373c25a857d11c649b42bc8ddd05a2370425e8dd30d9623a497182af0226367225ec0431b860da41688dc118ae31640228dcf096a15f447185791bba0b74341847108e612f2471c0451b9e010c6e184b50af237742be836918b2315c33686a105ae0b446e38dc125ce)) (q (ReplayFast.packedGroup 6 0xf242e84501868e1402a40c5452901499e1cf9266a96b1434a5a544d8bfe5132a45c33b291551263019448a2f71bdc8bd52438786490a8c7c601231d43d634490f4a9d301cc2df54e788aa193aa72c6030c924eec32754e38886107aa70c1752435537e1e987ec8c0f181ca2254dd85160cec35181c913b64f443fd82170f5e501aa6dc36d0b0e431a90cc0e7243152ce36194b2a9b331f437f54d786ca0e0a8d7c79b07a646baa6ac6a125dd534e3ae9230a9a3181483354cf8c2e18e2a26c6212899533635090bd0702161c887848aa2e718948b9505b825a416a088c6a50916123c1bd8110a77b05549de51afa35e13fa990c1af2641532e14594c98c0a3fea37ac6f50c3e083c2e854c782a22ac2956c6892559527e37b949e8223044403e54c58422502aa61c4d92983143429b54bd8c0a52f2a5fc60f231d52f6145823f27a209049079406a97718cc8be45018faa3d3428054b98422189c13e8264a96f406c41d87a10fb611847df85c709fd44d689a810aa96b119c26c92b08b9705542e554b3872e1322a58c6250c06110c32454af8c02419a578c32915e1088e11182310bdd52b60b98d84a13b0844a1286050c4e1ffc8338241213a081482a54ab88aa1942a54d1b315090dde85383d106ee00aaa53c5eb04d152962c68800a9474f8c9f654a182a63a42a4fc63322f552760aa8aaaa937189412c54998c0a192aa4bc799061d525610993208b0b50442c2549387260daaa48c1490355523e01d803507f9522e13d948aa91b1afc7bd47a38f460c5aa45c21113b552262c6856ea90f1aa47ff4f6d8fde3db47e754858c2e3f3aa41c28b203152062a385b51ab950f6362943ca71702249c542b7852a0adaa3fc34505e11ffe14187fe9c3305a470c5213868a187c1079212a8fb17b41345189852e0bcc171479d839a43e22e6c1570dea46242e685cb0f3951ee14182629e5b3cb441a54798bc60912a3bc605048551d60ed82e286ef50441bb836aa8e709ec12154718b162042a37c60504894fce14a93e327e649daa36c34523b551ae360946986624f0c88c831f01ee4872859d0b30e052fb62c98beca8a70caca29514f852a453c93b5265842209ec93254678be61742a32c34327b9485e1509216a7fb08449fe54639e063c243658ef0a8c300e401b82cea7ff04ec9ff545f8b3e46caa2ec157234a13eaa2dc2110c0a09f4a0554598c4a110c32654579e6e0bc2a2ac1f903c1514e9f5880aa8a3020405d80a0a7e3189c9f8425984b240627fcc6f90c623fe2a27ceb31c3a05d46ca544d8b3e1932a25c6030886507aa24c443288f0f3c1fc542ba74650aa6b7c17b1add45ee307932322f5511601d80390ad1510e0d7824288df04842378100a883167c91d51938a86464aa1fc6c7215150f6315857e8fd3161c3f4543b82ae054451954398c120fe2a1bc6b70afd50d68618b129bab063c6ea5433809601342c247878bda090a0e8c1d10f0e1da2a0ec615283950c60d781e0a85f18542c686ab0ae146062c686ab0d9d2bf657a91b315f91a6634c9180a85b1aac2b7542ba46605922e5c4ff0b96203aa14c155156d456e3c587d104ae18ec0e6915a8fbb073417682e28faf18bca0d45cd8dea1f5c3ee880f2036173418b54278bb217b4123541b879e506aa12c039006a08faa11c15102ae28c2a10c441283f0f3c1fd541d8b1a18eaa0dc4410849301660a8c050b16303aa0cc59318252bb62f98aeca82f022c05342898512022412354158ba617841fa4fdb804a3f6aa09c05d0f5210daa08c04d072a00aa0fec1fd03c1503e3198264a81b0504091526583be49928e4c6c52391502e122937722f94b7696e85bd1ec93f8e7f181e0a1f31aac30a858d0ae243e436750e78ad20ef487351019f9e11848808832a8131f6c27e540785165016302864ea23b084c88e5403827e048aa00c1df0d8a48ec171858705da1b3a9ffc0ef02454ff6313827d0c0a192c1208587036e4fee2fc868d0aa5115e1e4913d2241114622b8450a7f3055c8af53f782a63f4a9fac593225b42ec17850258c2e17cc1788593225918b6316923b03be161c81253f3a7da4fa641085c927d14fc610886050bdd14060ab871b0e3217242e3865b0a0143761e490dca7df0f249f35291a52218ea9f6d10d1f7d415622c9054a7bb49dc813919ca2730a541949138800f04bc003536b82524daa36dc5b10db5000e0208002a1b31a8486c436f874e0dba997c12f265d48d69119234a0b304cc82c50fb873a43ea998c04526611d860988760a1531bec8544e358dea38d29edc3af27b547e60c791f8a74307ac9d051e19fc247829dac6a927694e7e094939ea4cf0304933525d82524972929c20b24a54f5e1d793d6a5330bcc94c41078262041a9d4c0c123f54d8e06080aca6b30ea49ac5347825a4d1a98dc1e52635495e0979256a43702ec90d41bd83de06f2921c20b248543a635590e8a64308149ee5201821e4802915c20524554a4e1de9362a3db07948f649dd8be6277291fc5d52641479617c923ea2671b148f251178d2a445a408c6af10212026093880890031abc40049d39f9a274a067c0cf2751014601f80508d471a8c899460d8c1a4a4a81ec5d720790a6e14e829aa2ff09f48bf53eba03620b438153e99ee20c3a9f3c15509f94f967b68fbea7c717042e29212a537) (ReplayFast.packedGroup 6 0x20d43e3910aa023062c0c38e28880718942ec84030c91305e2d29436982b0cbc1414c0d80724dd25fdc049009a13225fac61120212f8636382a10d052f3634b91ea87970f2c27f4bbb814e18140454b998bda176ca474b57879e0dd4a494b2583e64bca56bcbe114a33da460a8b2517322b5c3ed882b14a2454c88f8b56964b2b5c3ed882b14a20cb45fd4ad794a22c940a98ad6964b2fd45288c171f9a2e64592950b182a29447e68b9902aa0cfc5dd4b259f9a2e6460b87db1072405c5e68c0d068a49945924bbb89fa0f243068bba9fab3fc47e94c03827e471219ec33d26ad20be1e7844108451c4630f882e8673183c19c821523d21c425fec50f24792fee38287030d1e2d5c3468c030bfa3d5c5dd4bcd8e361c647f4861f0d6230345928fed17990c5e23094b7235e0c5c41985c91f7d2fd627d84611e8e2f325f7cfe91faa20425ecc3b307312e1614a868f292d2afe19d915e94771ac47df47d584de098a133cbd90faa2fec51d8abf07923f345c2815504cd2ed61948155225d2d262a09466957f42bc5da47fd8a8217e43fe90928fab3f345c287d516920cac3478295147605549f58fcd170a0c542e782668f331e6418a4267a812099a3eaca3b1f9a2e140aa832d06761bf413387db157e058473a850b1eae2fbc2fc868d212220847b887d52a4a2ff25f9c20f2a0d2c762a385450b751fce7e68b8517fa1fcc2fe8bb50bf22fbc7ab8b4906562f642808abe8fe73f345c294fb17fa3f345c287f3068a2c749328bf3253e1c123f9cbfd0fe6186c5f9861f163a43dc5fa944117de1a3488647f397fa3f345c2882f041e2c743f988211e6e3fa49328bf2905f20bc8c186592421460e7df8655105d43de5fe85f51f9a2e1487b8b49276e0cac347882111823cdca978b1ca1ef4a6c2fa8bfd1f9a2e145f7868d14760cb44608b1d06760bcc9e447f394763f345738b8484cf3f345c287f317f653ec1334bc7a05e0782133c26717ea1fcc5fd85f525091ffe32a8ffe8fe73f345c287f317fa54b43f98bfd10722f1a3f9ca3b0ffe1fcc3d08fcd170a43dc9de8bd8a1ef3f345c29521157d1fce7e68b85052a2d243f994bf17f51fce7e68b8529f6099c3f98659105643dc8488bfaa1ef3f345c282950fff52fc5a447f39f9a2e1414a8b4917ea17cc94d8bee850717d4848426790563f345c2919f17b2099c5f78fb517f6522c5a4829506561a3c8c187a11f9a2e14a94831484cf467c14186272a3e17642f687ff20ce1fcc5fd918f067e46d41209343080a099a3f9d19f10561fcc2fc93fd0d1a43daa8fd19f0c4e20ac7e68b8522f62fec51d85f90d1a547a8cfcb1d10721e847e68b850c462ff430f834517b2467ca958f92aa5f49945f98fe92a5b0d1c55f552b9f9a2e14a94c155147540ae108902aaa4f38f40c48dc8a5971a74965510da21a2f1e38d8719202e187c3588bf3163a3fb45e3502b8c6240aaa92c15309f611847a38bc6aa4702240155127a24e13f29f4c33f1e894f8e9f194a327d24242a90c343232a2c72a71c6a5007200dc16651ed879e538a0e9c1ad03a647b23bdc0430ef545e60ab91790cc213eaa8fc32d21213e5e3568f96a2ff18148bf551d819a504aa8dc5d3083d4ad635592b4aa333b842a78eb8aa2f43bc9a44801870a162c4005515868a29a2a89c625083d54460f793faa2273fc4889550f8726107a8f7c6a9290e47bc956550da4762c3aa85c1551fa554263588a22aa0f0d0c1895505868a1c6aa7dc32d147553d61cb94b3223644cc09083d4a3fb1c6c38c85c923f9528630293d10c9d4f96196815127da197488452b98b122b428afc2f306ad42ee30b871a9c6b3fc47b88e348fbb209c3e188290ff21aac342866d0cca15c43ee86cea16b0bcc1ae4c098ff215ba5cbc6ab0bea163495c4b958bea50bc3ef86fe8fdf4f943f74b938d5242eca434b918b1a16246044b8389d63ce25bcc42f18212d96288923c8433076c10c82648fcf1f9c5bc4a858d721ba2501c28b28dd1f9e54291bd172e1f9c5c986a91ed22e543438f3f2a091f9e3f38b65166a280a5b7c5fd0cb6195485a9094966b1a5c8da4a03950a280c28594a08fcf2a1450181530fce2e4c59a8b970d5242bc5ca868722c52cd65428a0302a62dbc3ed882b166a42bc5ca4b35a2a6448459a8f5717152dbe8af84fa8fcf541c59a8a851406054c5b28b83254a2e543f38b6f172e3f4c3ed8ff110561f84a7a9121206619545c594fb1ffe2e425b7c30516ca2e0c5429169211a132c5b784611edd541e5428a0302a64a945ca915310423fc49fb84fb172e457e2309506a2071f9c7e9915f0e361f6c32a85c1220554169fb8a0296cb2de45b28a852942280aa80c50d27fd2d96a829501172a2a14281852702c22de45018b6502a617f41e484fd08ae39743ed8b8b10561c1487f8177166a37bc24286a2a7030f049c055079e8e2dbaa82ca8516f2280ca81c16102a63a4aa80c505150a280c5bc94a182c25282a7fc3c9220153f635d86e8a9f717fc21585a90c4a1922a7cc2ff0d761b9aa7bc6a90e2953d689086ff171617d49018b90a9e7492c23c83fea9e347bc7e7477b83ca1dea007c7670f0a003a9cfc08101551a4e34987089acb062405e939f209e3592a77c1431f1544d609980e9226953b61e7844307e931f69fd8c7d2241539e30194e6a9d7)))) (q (q (q (ReplayFast.packedGroup 6 0xee46ef80df233e1d0c1c14785815234bc01d85dd0bca15142a38785077a35440268f5b084a14348a185bb190242323c2c0a90bba179421185dd0bca175421292230c92427c97340af84f202a469785dd0bca0e1475780af084615142a483b90706467c06f8ddf0baa1d0ea108111822206aa1d1c5450a8e1e12057c5450a8e152466383b91bbe467c1c18c2307b200b404080bb013e1d1c3a1874d015e092c1d1910d1972094465d87858c8e410a1d1c75d007e334c1d187851992120462f923118fe330465e813103ee1cea660c2d719720954660478587461e1401f867d0cd2132c9ed848f197a4c1465b81f127c231fc16b8cc1274232e2757c385015217742f2842b08453a5e33e85450a9219a4808838298eb18d42dc42799a5e54b463a8c971e7a332c8cf8cc7018200fc23c848519924a1462f8eaf0266334c0178171197e08dc1198cbb1d2e41fc13c4f3d9846420c2428cca98eb54b463a8f3caa4b4ba456b94d99aba34246a34f3d9a5e02a46a98f3d2147377c01d85dd0bca19f433f8547009a3d6c8518425090a12e40804f3d9a5e354c6ef8d51815217742f284229a93126c82d4d418bba17543244111807619f42a2854900f201dc0318071029604441c14d1d8d1a4b1263ac0a91a5e17742f285450a8e152406b919f18ea0ec47ad84250706143491183f11a3a06aa63ad52d18ea34bc6a9852707e2536268ec03b0cfa01dc0318111822219f4334837b091e050c9b7811298eb34bc8cf8cad1a6e3504a9c8d1d2a4a31d40178d5108f20fc49428d491aae04cc99182370466142c6738d050a2e07b431b8f3caa7305c4a928c74aa6f1b9c94ec5dd0a8a17542a385b5253a193a8cfc5450a920ee48cf515f8d1a17e48af51418a8a152404483f122824e32a9ac04901ee52daa99c5292a63037ca97c14b035554b60b083330bce19fc18e552b81ae06aa942c67d0a8a152433483bd250954a688f8160aa4b12146a85523828642b21ccc3b507315486338867d00920134262516d808e45b2a8fc3bf09ed545e0778fd0a9f71754a7d550781de4d02a7dc6690e115366991850a97b3151c2a48bd8a96f152c2a480352a45524e0fd825b1fc14ce60989338a41b1d6c92a42cb8cfe19a411682cb2419523e05e80c9189150de2c5858915ad30f6a1b8183030a30f2a33c047009609b2402c63b100a0a0a7dac6710a8a151c3348fb50dc950eea7188eea86f31fc0c78c42a85350eca1489cea293055c8a4540982ea3092855c67f0cd2538c16482cb045e42aa9fed3eb16be2cec19689f6a7d74fac197832917454fae52d832b14154ef69db8d32a6ff4dfc66251f3a3e60ebc1d68d3ea3e747cc6a54ddf8a8a15246ef53b79a8615b4679537f997215b466953759aba33ec2b68d3aa64f3574697854f19d5330e6618cd2a5eb438428192f49903082c33885450a8e19a48758c8124214c7e1e1929ca107420c979c17502d63172952c20b16f14a761048b1c848f179c2ea8246a50b4b241c152118bba175432751e9857a09128e0d5170d9d420e8418c5e949707ec7f046db949619c433f82e505c604f42ee85450baa151c327864b0782037c0ff86db0b752e161958b84a35f0f04a03519f87da0e0a1ccc5470a9212bc1cc518d8a060e0a661ccc3196d460e2f385d5048609f41438fe0a2bf53642a8512f99d634541578c78a21b07fc7f04d098c6e3422855c0ef214541fe669931f197540461dd848e9fd7002492b4fb58dce0f0c8214f6181ee4c9a78fc1fb06b930462ee85e71fd63f825e6c3c30b7124662a2891896f30f0458e491988ce1a848f5490d8bea4b0a484cc110e29240e23384c485230efc14848fb8c2e17d49da48f788ce2f323f2cc3918f205d466a47d389ba1b8a2d8d2171ec116162fe86870b1a4acc85f452f8b6216cc03e44038ba64dfa0b3c687172d017e0b388ff00be0134023840308411276023804d20fd100e2978f2e82cf017c265816711ee100c479804d0092392478f849d11f642547f887e10b09059e02f86c702cd161602680470a3610ac21045838c5e0f3c214440380be013402384cb08420f3c21584290a3618bc31587e11f6a24620b3c46717f5017e265816711fe1f4c48888fb0b0623cc5b7805f0c5e2de448c405f8996059c47f87d3122223ec2c188f3009a012c00e801b00be007c0238fc30fca1f8c28d842b085e108c484840310423fc485088f70a2612a42c28919202e1f9a201d14d2242243448185a908051f961e98731212a195c85f4583809a011c1e79013121217d480884230856146c3f287e30fa20f4c39886ff0cae47042c15011a02624242fa86130c5e18ac48c87e71fbe405c41988390e621ccc382851d02da213a2c1d013121201340258047084610ac31c8587217a160c80889029f6b4a743f34b798c26189438a8b7912111f4e47d910b1212059c47f84cb1f6a23dc85588f3085e1f4c85050ab82ce019c03192a509ed3ed688589091f6a240c2658513123247bc855510b8c021a748c650138c4a013402383cf20253d3e3558f4ea1ef20cc3989120a157137448650118b121f9a3f7d0ab1d6d059e29585230a52013402384cb0a1a144447b88fb123211840b387e70c5650cc21186b70bb224347d891251221059e359801d0036011c0248511110e059c47d89191b76186c8088fbf0fde) (ReplayFast.packedGroup 6 0x4c6497e805d02ea49743d587a5262e32349928011238a125c9c14111815234bc6a98ddf000a34fc065800723e615142a4848507e24c6497e838300ea0ec401e87ab243e4c92002cd2f1aa6377c05486cb0152001428c80071a5e354c6ef91f3059600f409b85450a920444017873700ba1d143ad87a509ae0e0c03a883f0f564c942cc921f18611666699925724ba0044645838b05ae4ef226bcd2f1aa6377c054851907b20fc461881751fd6027a088c0a9000a34bc6a98ddf090a4bf2002c0071a5e354c6ef91f3059600f408880a9026e0bb42a28549000a0f641c1848500f2135c2cc83890e7601543ba84970dd2307462d91c525e631740d0818718d11ba601e813705da0e2481c805500f21eac24b8cb30dd205d4617849b238a307a374c6c9190116666a98d2f1bbe47cc165800507b217742f293770845135e6978ddf015231349bb930a800b354c6978ddf23e6001c08882cb00090e360b59384871300bc018802d0b32307201eccf105ae3222002c0a9026e34bc6ef803b0a8a0e34374883f086e1efc3d4875d20a2135c01e8005090a31ac017925500ba328c01f8c891ec2312a002c7b7248200141c4858b12ca140c491483f892e02a409b8d2f1bbe34cc022849b191604fc8e28ca50f56121463647ab82d2261a374cd2f1bbe02a4365c0b9189a4c2c043938c871b04dc26987c90f661b2c06580c9189a34cc67f838d29264eda365c4d30f9e40dc9988d32859734bc6a98ddf015215142a3854907623d6c1c18497090a0f641f885030d964c2c16546cb9aa634bc2a2854907620e0c1f884851bbe02a497f851925fa31c461842cb826e134c81b87ab186231b4016817510c20172088c0a9026e34bc6a98ddf0a8a151c2a48d432606032c08883b11eb60e0c24b83d9206d044605481371a5e354c6ef9303022230dc6a180cb23e634e4022802d0e6e1d6c003848500aa31dc24b8b5324ae04fc0728122822334e402280a91a5e354c6ef8d4301964c0c09b91f3090a31dc01782ca800f34bc6a98ddf23e602a42a2854920fe21bc00381111a96350c61b9303019612141f88c77070600bc1d88d39008a0b2e02a873716a61d6ca9a9255196104466978d5310de001c054907f1bbe47cc2a28549090a04446888d0f1856319428c80cb07e200bc1c183b11a1a011402a873709361d6c64392552a6a326a088cd2f1aa6377c24282cb10de001c33886690dd202a483f91f30222354c69784851bbe02a43658d3f18de30cc0659141132e1cdc90693248d97354c69784851bbe02a40cb86cb107e146497e8c3107e245049bb92fb264a31344c3c0e9262d20fe6a98d2f090a377c054899704ce032c626850326ee30c2165c6710cd21ba42ee85450baa151c0178d4118de0b2c365864d107d04466978d5310de001c33886690dd2377c2ee85450baa151c01f81110d96261c4cd8649286d04466198111189d265e6a980a91a5e1cdc02e875b0f564f5c6378c3324aa4504653486f90de07d40fb81f119fa3e7466e486f9a2607cc0f78d071f3a33a2003c9970152030c6978d531bbe47cc4378ca9090a001c63b4ca9815234bc0ba848518ed21be6a980a91a5e21bc6548175090a3192654cd2f1aa6377c43789970152030c01686710cd21ba483f91f321464e94686486f932e02a433886690dd241fc6978d531bbe47cc4378ca9090a31ba654c0a9018600b469785450a921b2c1338cc1090a40e40228c6a90df265c05480c3005a19c433486e920fe34bc6a98ddf23e605d48518ca90d9621bc8244ca9995234d2851c5450a920ec41c1850325ed265e054907f1a5e354c6ef91f30a8e4bfc981898325fa265c68881f7195234d47ad84b924ba3232654c1f7015205d4061802d008a490439b87470eb6489c92b4997815234bc6a98ddf2606260c97e817525fe030c016907f23e600ec28c8d0f03ee265c6388d33008a1cdc3ad85dd0bca48c464580491ec2108a638c0a91a5e151c7ad84b924ba322a4cbc0a902ea34bc6a98ddf25fe030c04d9325132e34cc20d90a2932f03a49cd49839a5e12146a9483f932e50dc4c1483d8416403a2cccc25260a30aa2c8cca902d231c201ec03d0a8a16642c58591107a01722ccc03d0a8a151c4be883f0b3201728c6c0492a2d40de1d58437206e134a2dcc5450a8e2c742dc86c90c6a10f2886c183202130a606480c31851427e09b81291919420e24d805499e301140218cf0a0ff04dc09a8d10a087078c7f08cd8989b032c6264d41805e00c46304b539a964ca469c4b4d8a8e2d346a094370b262d4a808c0ed20b509e6a4982789f3b1214165411187e24dda054c0a902223352757c20b1f3904466978eaf022219c42ee867d18ae03446ac81ab083604f42628f3d8e461452757cd530a4e356274bc5450a920ef48c64d099a123572088c48108f23a5c79e8eaf0a6a044279ec5e50baa037c96a4eaf88f2120474b85dd0bca17542a383fb1aa214ac26c8f5b083d354606b952e9a83151c97c8b4c99830ec48c64cbd8c924b9a640cd4111c51e1618e81608e87049c90c42798ce219fc17540af8a5a548a054c2791a5e02bc3a18cc50f0a15142a483b10706151c7ad80a90bba179421284b918fe32041f88cca99030f642f285d518460fec9d684850e8e534c62f4785998a101c66747439a5e15142ea85490f0a)) (q (ReplayFast.packedGroup 6 0x36dc718486182aa054c442483f8d2a44c2418c61104851ede6b48df102d637923d4c9010b32243a39fc06d00de161c2c9923b12f61cfc49347818d0e4aea3bcc01723b91dd627586970dc51cfe01c803b0c1251142b286950b791cae4a4905f11b51ba688784908d9709eca124607855e1b3a2dcc0370076136424645998d36181a2bdc29705e6538a239c33f08e5135e1a382950656528a239c2110c1e4c4a136c04b008e17b42f0826c837b0ec4a6b4107837a1e0408343a383f60b82165d04d033d09e623984830d05016613c83a300b2282c34b8a070d520b2c4fd8715086f405c30f87e71fda274a1d1c8330e621a848908a00859709e402c8a0b0d0a4b144fe42bd855e383a02cc623140a01644ff86850d421a5c34e8a01140e28242fc859325763d1c4fd42798d3a282202cc66500b2423c505405980b21a5c50340598d4a278c34286a10d3a280450494cb140a013e2c986170bf21aa47ff8837276a2e4c3f892aa8027324c474804f0026016499182790a660fbc2854279802600141b6867d0bce1754334834f06a609049828492809f013c13c82bd000909e60278013017200141b6867d0cd212440e8c14b0a6206aa027c01300b2013c2ea85e5000a0db405c81d10042029c1fa81430a0606aa0e8c1430cfe19a41d1811303a208bc1a882c8809f004c02c804f07460d4c0e8d3111892030467f404fa60a004c02c80b90bce00841a783531061004e02b86710cfe10dc02b8279192e03b4009805700b200849868cca8027015c64b8059006a02e41d18c43017e021465d822f03a232dc0278013009a2f641d982cb25d9013e2a2822f000a0db40e88cc3192e0e8c61e8a4b202a2a0c4e281551559004e0028057198a0d84669804f006632e40d680130f4a4d6213cc05900ae00141b685450a8e09e466384d7296e0e8c025804d188602fc65d822f03a2330c9bf897c89af001402b805904f2331c9ea80f1057b0db433482bc84f3015c06080cd188609e465d4437998e03040668c431976524c17543a3806a152c2a4916c80b330e40638d47074630e406280bb00b231221d1c09f00ae33521c6c14303550e2683b800482b3050c9a2409f86a623a202bc05701864c2c05e8c1b081e30d202bc09f0196179c33f8669006a08bc0ac8c4d0466338c0238087292634646798057071a32941918389231a0b3c6368d2505620c340c38a6c871b08bc67184b5263631b21c4c159013e09e462640578196056404f822f19c63134a498cf3035a021c3bc805701721cfa0acc0bd02b2315a165c16311d105660ac866927aa00141b68047096a0af633e849282b3011c01a80871fa2039404f81d1045e103c205867f013e524c02780050066179c2a2854719ee339c6568d371aae06b41b0854f0ada4d645ed87b50e560c940ac8b8a83a30f041d141a586c20e1a054c1d1022d027e06480cb291e30a467f8087261a340a02cc40f1a0900f60fa81f703e20b2c67e40059a5e001423c8d528023030c92a91d50719001e0748185265d00160548d2f0a8a15246a98ddf000a0ef41c1848507b20fc40038209007a00442dc8c6f02ea30ca01ecd2f1aa6377c00283bd0a8a02a40cb90410a924c3c74b85870079001e6978005077a354c6ef85450a8e001c90890ea807b28d48af8a3c800f34bc6a98ddf000a0ef40034011986205d463640078ce219a4a9b40058152151c2a58007000a078c4c1803d1a9600440fa81f103d6340467a822f0712027c0f0403d930600140f180071a5e354c6ef91f3015217742f385450baa151c2a58549007a07c402c83f107060ec40d281e105ae10dc2bd822f057a502a21bcc6119c6337c6418ce10a32039c0c58d48834b33b41178cd880b3001401e81eb1306001c6978d531bbe02a40d28cf30a3201620d2c0a91306001401e81f1000e078c0fa82cb0712015c16b81a4871333e4116940918c10b2e2f385d519b647a42bd41a58a8e152c0f0824b0152524c04f8c61184a337c6418c4703164e7c088cf6316a1027e116931d22fe238a02cc09f00b2015c6318c2719b232140ba857b055248a43b981a1031633ba04fc05900ae0b5c6318c2719b215ec1548175022100f64c1800500b2015c0038d2f1aa6377c054930318ee00f42bd82a9057a347c0bb809f186e044691481a4813f260c63b80a91aa6001c0028d2f1bbe4c0c01e857b057a347c0bb85450a920fc4117838319da0ec402d82d716a500f602b80a91a5e33648218ce9049607b416b8d291a0e32440c5949316a231543b48d650ea632c49cf9141186d00466a581f119c900166978d53090a001463780a92632001c04f803d1a5e354c6ef8d3f019647cc3d58ca7002245046194011800a02a46978d531bbe47cc98c8c6f1a7e032c003809f007a1eac653802f1a9634d49208775002200ec0ba925d034232340248f61189e0634693409f802202a46978d531bbe001469f80cb000e0bb48f985450a920ec41c184850a060f641f8931918de10dc619838902ea1efc430873a802300146978d531bbe47cc054854725fe044461980111eb612e42428c8d24ba4bf2008c00705da04441c48005186602a46978d531bbe34fc06591f3007a34d400883d91a5e354c6ef80a9090a4c6497e873702ea1d1404f8009262d00460548d2f1aa6377c69f80cb0a8a15241c1848500f2) (ReplayFast.packedGroup 6 0x150400a878f135a4a3c2fd47c58c2e53fa3c7c541000216e44a4868d216e25722fdcad70c2e53fc4ae4541800200dc01a8039007601b4037854112563d5428185fb130915060008015007200ec036806f0a82198c49285990ace1ca449785bd123a46a4a5a891a8ef31aa401b803b091a16e4265891b29e21b32331c0350076140c1fbc44107ed15060008037006a00e401d806d00de15342a085030bf712341fb90850a5216fc7648f328a831a242a080150d52028426584d90bf6204c956907b125117ee48d80150de23cdc3e2891d08c2401c80b8663022a249c14991c881431a2401b803b091a141448e892f235217e437f891b1052119c3fc8491296a14343328927100212fa000c06d00de02842a6800120f616fa000c0010bf6247c050878f0d1200543548037007648ec493858b202e20d487b87c3125e1b347cb869d0996417448d45fb8f1e02842fd87790b0e162c91d89568ef302842a6800100d201b4037907b0dd316fc22e80350076366478c83df1e5117ee035806f01421e3c2fd86e909ee132c34480150d521de436688131e6e1f847f6896a8fc3405c00a47798b0e162c8d9896a8dd31a2400a86e9217e46a441089391e6e3fb480b896a8dd3005401b803b07921aa44b9869d0922117c340846712724404889861b102650044b54495a02a0a7c7f681df0d8a12522fdc01501421e3c2fd86e920f61f822fdc5fb0c2e164c3bc47e188e62692374c01501421e3c34486a90a9a1c4c036806f216e3f0c572901720f616fc37447dd9fda1f9a3c7c0a100020054495878f135a1a3489088211e6e257485b901712923fb44cc478f800224ac00a82670d3a25741e4907b15ae185c21791011292119c83487e30fc20f4c79b90950cb63ffa050c039007602843c68984814300e401d80a10f1a259a050c039007602843c6c6a12261181e30388208efb10bc95940a18142000400a907b124a25fc30b85f70ef310bc31c88030c0f3cdca4340a1807200ec2c38567130a181c4bf858d0141181e01d80390ace261400089250c0e52bc4c54607a29a208479b8015202e028691d897a8003005485780391eaa00042c380a10c0e262c2c5873fa476267a303c015000202842c380391eaa1c4c01a803b2892181c8d4873f127a25fc8d9858d12f51cfe2c385930b161ba64a291b31641181e4ac859312a902862c390af00723d5401a803b130a26b43469449286e26648d98949258a2572000d07b0001005e8918814800301b403780391eaa16fc00a8037006a36647108001130a2b5c2f98617215e26b44ae886d02de3f7a000c03900da01bc7aa85bf006e388401a8d99215e005400089a512fe1a1c2fc86ff12b221ac410816f1fa9000601c8ecb006e388401a8d99215e3d5400a803b0002262c00b848d099647ba00bc0371c4200d46cc806b00d221d47998175268a3ada000c0150c2e1aa41ec824b0d0e17d400b92792416209c06281ed04ea1f0c3c7878d0d9e1df43a280010141005e34382b1055e470200ac03900da01bc00a801720f61ba449a8f550b7e1f744d890af00723d544c7868900da01bc2df89a9136226cc39f8037007238847659279104e1f0c30387788dd311cc37447dd802a005c4d886ab2476268a3bcc8ef0d4a00dc01d86cd0d9e132c17684910d0250ea374c01520f626a400b89b113661a1c39f806d00de258c1e490bf104e20843e18ff10dd21a842df923b134618543ee473f80d601a401c803b00da01bc2c385930ace2642374c015002e26c43438037007613e422f865b0dd11ca601c803b0d4217fc2b44017802a00ec01b9335129e005c83685030a0a21ec4b18935136617f485087db105643fc84540178d7600ec01b9335002a14544bb88af00d601a443d81ab033a005401d8037266a005c035812300724f0c17f8df911dd005600a8f7d114200547be892313361de4233888b11261334447866b149641cc453889d0e521a1c5cb90b90e7e4aea3bcc03700762ab449180151efa266c44984910d0a1a8434e8897114e17e437f88270f86523444584cd0d5a4ab43bc4aad9efa248c035806f291a13da4cdc06b006e00ec0378665133525be26686ad0da1237e83d897e8ef341cc44e47298be217e42fa944512fd005600b801502be3df43948779291a00dc01d806b0a2e01bc27b848d00d206ac37e80350072142c1ec8f5511be06744b7895d126e13346fa8d8102de39524b7c01700d6048c01a8037033a35b46bf81531c9e395472c81951b36106c72988fd89364d3246fc035007621b443288570d0e17e495d8593289221aa394c72923b2005c00a815e90bf0ccc36547298ef2248c7be82670d0e217c0358069035600d400b8015007201b403788fd02ba0544196872911be0a54108907b28e625bc2f8860b291a44244b385bf0246164c716818b1cb51ca639486731ef51ca635289231efa01ac01b8017007601bc24884f70d7e1ca49a093c28ef31de44918a4b12e5248e01b803b1ef6430c33286731246148c248477980d601a401b8035002e01bc28b81ab1efa292c43a89ad033a523427b8123129a13346fa8d811d4e38cc0b781951caa1de46dc4a4b9efa01ac01b803b00de1a747bd899b8ce61afc27b8490932f40742e79178930f17f486e4983831e38da4b2c6810925248e01b803b0cca19cc249486f9c9e))) (q (q (ReplayFast.packedGroup 6 0x23ac34285871f9a243c1a28607055644b23f0c06b204a1de61a2872b9f9a243a388d42506760c9c19988eb0dfb243c2dc8607135a1ac499a894c8ddb15ec4754663806e00e475e82b11c11181e14a9212803300642e8c03500721fea00cc06b067e18142e88019135917460358035007216e43fa890e8b731aa4193854100d6484c14a833b11d5150603580011ed223421fbc33f28490af615582bc849b0d14388406b8dfa000401b803b00d609344108f3707ee22eca42891b266a24ac17883451f9a23c21fbc3f70d1a09344108f370dfa17d42a085b91f9a174447c832d1181174612688211e6e1bf4a428ff1006e00eca859487111e23d22dcd485006e00ec42b9335290e21b22a0c24d10423cdc37e888b1ffd0fde01c8f55049a20847f8895510ca542c7e68900849b01ac37e85f5007249e489087050d0e1a3c193824d07ee3d54470886521022b9c48043f78076249435188d887bb1ffc93c424d807224ac7aa898480d700ec2dc806b1052453485f878d10be1a8c4c2406b80d201bc03586fd0c6a0f6422e803507ee10bc2dc8d9100763c4c1ee80391d8a351430b85410bea1bc400087d10ba218e431e85870a9e159c4c288c5049a0bc22dcc3f70dfa185c2a09485000200dc01d9335117a417c46d868f24f220847b8883e8a8310bc2fa883710661f44398863d0e0a09bc193942487ef01ac37e86170e2600dc01d83f70fe64cd449c94ff12a10fde37e83db8d0e181c93c40a1885e3c92035c035007602841fb80370076028424684cb00d641b437e8617007224ac343877923de161c2b38924814302842a0806b0dfa17d430b850310a2247448d8fdf0d62400c0aa832f11e21f8446c40a180d61a5c35083db0a0611ec49580a112490f6e34b868500d61bf401b8035007200ec24685b909960f6c14183270cc624ac5cc92da8cc71a848f7866312490f6e37e88211e6e521c37e86171f9e2522035c6fd00d60f6c342927887b701ac37e85f50c2e0f6ca7f92790d0e1a344ae801512a90f6e2a08037007642fc38286870d1e0c9c4a488db0ffa5182035c06b0d42182ca22406b80d60f6c2a086ed0e561bf430b94ff0af62372376c8211e6e521c37e43db90423cdc41487d10fe21bf42fa86170de20004352869711662384473859313ba0bc431d863907b609345a4406b90021bb442186a1079221fc4108f3710521f4437e85f50c2e1bc4000806b00d201b403790e510ca21b45a4859305e2093431d487f90423fc400093f710fe20847f893f71ee220c47e68884908720847b886fd0c2e00042a0880129fe22f441fc8311f9a23d2400c8211ee2000445f88311f9a23e2376c8211e6e1bf401b803b266a1bb422f8801290a24da400c8211fe2425237ec6fd107e239434780011192200485f88211ee220c47e68906907f1bf482f8ad70d0e1aa400088c90c3e20047de90be8ffb1a0437646fd8af6181440085fd0ffa210c41f86fd212e47d237ec03500721bf419387fa8dfb20fc421861f0ffa181440085fd0dfa4fb435486b1112600644a44893806e00d401c803b0fea223e99a890a907f1a34347883e90871ff442188009117000401b803b0d521ac446693351179210e00088b30d1e18142fe803500721fd41459097116e090c14a820d292d1ff630288010bfa000401a80390ffa0d14459832b24ee0a2c41082431fe23dc410688431ca222fa3fec001006a00e43fe87f5116d1ff6394888b0c0a1bc401a80390c3e223c1459097048608343fe83c911f120060008035007215ec40088931176236444e8345112d227639489250bf2000445d803500724f7444bc7f511e1224e01a803b2891223e01a80390fe9222e0008035007223141a287f5120121d63108c16900315ec49488e500723d544bf85f91001218610a93128e23083c388485f8d0e1a3c473483f8e522382418c3452339200600088c91f9a241c3f1c20f068a2e123f0c03700721a941988f668f1f3ffc39fcfb724f11b2e7b88f37068e47f22f8c6170c7511ce3008692802b00e401d883e8003000400a8037007611cc99a86cb129a1ac43f0883710661f4439885f10f1e25cc108907b134a185c2f987e30b0e162439f47e3806a00e431c863b085e09bc418892e8be31b2c00a803b000200dc99a894d0d621f8441b87d10ff21a5c01c898b0fc6159c2b485a10c2e161c2e985db0be2267c31d880110211f860008015202e1c544cf861720d62692365c86100021a5c3f085f50076000401b933510be1b2c3824861800200ec01b933510be424c365c3270d95217e00a88211e6e405c9328015128241eca4289929003073481147e38076262c81f89a48fc300e401d913111bd1e3e0008015006e00ec99a906d0dda140c28286732242257c4a6892f0792440430b861b134a267c2d287748f1b1a3485f45fb8c2e24322a0c0370076119c26c8490800341ec01c803b0f1a17ec00085410d960cec4aa8689002a257c4ac804f11b915062a0801510be1b2c48383270a0222722a0c0150a8217ec00083c9290e20cc7e183d310ea13f442f886080034a2c00045fb8a82000400a8037007617ec282895d135a21b43c7894908ce13642488685217e20847f893f711411e3e358846129fe445430b868d15ae1ca44c245fb8a82000400a85b912921e3c4c287290bf51e3e00085b91292) (ReplayFast.packedGroup 6 0x38e208bc12b022d17460a585d0862f1ac418b477b80621dea003c169000d214e09e81aa90a304f49a248438a962f8241fc68f1829074e0f281d28fd71a1c5ca44638d121faa0d2c39d034901b61eb806c8797118c1e5482d8d824f0a236c46d16ad11be151846e903f1a94895481b8d4a4a62164c6a505910b3e35282ce89cf119c27348018d4a43d22e6c3430b991ffe13e909c8ffb0d1c9fc47fb8d1e514a3fac68915d91fce354912c8fd71aa49fa47e1806643ea3e9c0010786082482247b983e6068a3d7d33b25c91ea635293428ef33ad4787818d1bb51c0619690b2861f1cc43cd829524ee171418746f58c6245f21fec001070211ac23483d101460ff2349c2eb05c603eca014003808e013421080030a2916260a88bf280bf3e7c13c40038ef2011c026872b0006017c44488910dea1a4c4558b6f0b111a4e34988a28deb224444486a90b124b0445545899f86405c38a889b0c261bd202fc58900be1ea442e405f8b12000c3bc8047009a1cac23384e700be1c043ed882b20161ea443c8853229a21c23d4c06300c2011c024819d0356418c6dd47018ef2000c02f8047009a1cac3808fd309fa0f2480589328e03011c03180610092053c38081ab1b751c76723818f1bb11c060238049030606146d2405f809a119c024870107921c3402f93c48e1b055c8d2901c8e0323cc342c15728ba46948ae86848b13000c3bc8047009a22544a989210b1225c431284230dea25b41e4889504da230c1a4871d10660f4c3d484fc8b13011c026858904da4f7a37ac6c3286516264a9804b118616247f3896c8b130d242fb83c90a861c7441b881f0dea25d438688fe8007119c27383cf218a013402384230c56184c39583f506da4f7c80987790006226444f889b11461fac4ee400388ce139c24b80030b12233c46394870e0227722c4c46709ce019c03285bb233620dc3f8858912fa27744ce4589a33620dc3e887f908ce139c02386af0b121ebc4c445898be616247eb863b04a2375a3d7c58d1e61000e03380650b76013402580470092256c4658b21130229441a4858b1e36375c7918ed51c8a206c1cf80c1039e04ac00147a982a6218a3cfc46709ba13fa3bcc8b112f2018c0308047009206ac831887d033a36ea395c5d30bb2108a2a4c6650cd61312273c04d0092137435c84c4850311041408421019e492a12cd4b12032110c30183cf0c4a15242a3800527260db4211944925ae09f464e4239800252c480c8209088618941e78e9d083e096406983b71f0a19a433e8671163a139c83884c2835b089c11c8728820f06b40834729883a105c2f74717849e079c00742cd8d4a0b32388c13f26764892376c41d279d1ba600085751fed1a161a3865b0cc246b438c45ed852e17b2331c001270117b636391b68ba33fbc27b438783060462003c0bd000d00363a987b9015a00341c345b98f5e4c342464599a37a14522bdc07500e616f22b2c001034e0a3a2a0c2e123160b9227fc697091d0fde35684cd25590af62c6942f23021b3431d94cf03ce0eac09c80cd00a9087635c86970fa506c670881751b1902d630882170146090a00cc16b003101be096811880db087405a809880d71e8480d87db105a13fc2e187048077183c01cc23f048a06c40e54037800201246294019805a030c9b540018af6000200ac5ed07f1000600a8001237a23547e68915041e00644d9803906560a5401b89a90bea21ec01d927680d317d4a3240398072005494088ee8073005436088ee806f17441998015006e188c394898e806f188c01c80370ba2005448a820f052a006400a89b30bf21a44193887b212200ee4108f71062a05544b14039802a000431188d4806f005431188ee80330cfc00c86c10e46174c2f193128033005400c90af1269006600a8b35136216644c78037003226a201bc3d925161664034806d00de18d42c986e8806b1a9493e401985160fda00ac015166a00d42bd88e7067e183c989821512160064194886c8033150400a8b35006a0cfc3079313042a242c1a28599130a006456b85f30bc60834a12826f0af6239c30f860710161a9c357879f22b6266201ac015006a0cd43078860806b00542bd8037006a09bc1fb40378d5200642a0890711ca181c194886a806b00542cc86a90af61504035833f006a1ea447086070652219201ac06d003201bc00a85990d9216fc35485410c3e00dc34485f30b26409431d9291068a201c46b87b1057a154a00ac57b00d623ac0358015135a1a1400c89a50a82187c01a803900761bb43f082f1131620dc30587d10aca161c31d863f0bee10ac7e6892f121e0fe42dc9426802b005401b80390e22198c70147118a820064376806b134a3f34487880b0dfb406c41d90ba8ddb01ac3bc4663855a0bfc331468580d6150401b803b04de509419383330df900560358541006e00ec00a826f0e21153e0b78e66802b01ac376806b0a820054107872a802b01ac00c89a50d0a00544c585f3006e00ec3f98717100617c42a78e1505620abc77e834d1de91c5e2a0861f00d60bfc7e6890f068a1c5c15586628fe701ac00c89a50d0a00544c585f30a82187c01b803900763814a12951905620ccc31d890f10060d1438b468580d626b40358019134a150434287e113151a1600c86a900d626942a080390076182c35185690aca)) (q (ReplayFast.packedGroup 6 0x30023d5c12f0f552b2634782828b370f0c80442d385a61a0c2f3859a958b2bb4564858d1589166e1348fe08b1f16542cd858f17fd21be4378a3a95db164c95c49658cda259243ec6c10a811dce080887c8e7753541684189810206247d391610ee5027601f8081005a1cec3a3809c955b012c0fd807c94a33a6c0c18e3a90af215c6e58ea9031238fa4d8c9b104cd26ce06589b28e931d7c3a493949497032c7724953809601f2437c86f12a606340c58d9e914322846da80bb1af528ee72e8dbf031e38e24d9c0bd1ba126c62c68bec9143030c05e8d608c830f0c27b463f8fa219042e0863e900b17d4343880486d722841b549ada1261a348ff40b38166038a4d4ce871d62060c72049a587da4a4a0cfc12f033d1c5e0948716934702fc0628d5e933f039c08d48638082218a4cece4b0312377238bc18b0e2d266e71089851c9501fe03f91609333036c22e49938e7a1e5c1df8490932303b445e498f8c0653b24c5c6951ec926260c18b4e930b13dc24b89839012478c91843b5876a12bc4bfc14109ed25ee24d894292f319ec33782e492ef1d8c5a849758082033486549738bd2175c37b850b08f2451a4b8c6f90a291d2e1d283610e9525ae9d489678eae0692397c0c70e5e1d349be496390ca23324afcd8102e6395215dc6a505761a0a4aececf03ce3b6a4adc2ad05623aea055c19f209e02aa4acc4c7114f0a7c453480d8f6e05e440649578d8613124aac17102e6359a3dbcd7d0f6d254e7138e4f031236b2437c86f0326061c0c88da090df21bc0c281831b450026128800892a305ac0b48d6a924b254449281831b4d254672c89251b79253e09691f8929b07bc0f98eb88a9f153c6c3494986ea00aa3dec58d25691c361e4870c87c317dc3e887bd07c2536c31c49458292037c3314941842224f62a2860b0bdd24e607891de926f04ac07382ad021524d61d59010926719b4340848a925f177c2f48422925701341db8eae919b23349ff455d835e097402583bd0aba088c1e88366925349b495e49278dde453a492c1851305248e89c8f4d147524860b48e1e923f0554543491da8522a3248dd2830a29245648a89c3293a2a0248ac91513fe054c5bb491582a2055c514490f9b263a3c0b78e1a81a70344069835c921b0f3c315842292170124483c04b05c1240602581ff00f923fe70f81691d6923e61448833202d1ee609a87b891eb11f494448f3889a111c03e48f182e6365a477c04101ce432a475ce671d0e18dc74a48e78bb6174ca3348e582aa3db240bc155102d05969b6936f02c92386571834914d90a263cd83d302aa4f9c27d85cf0511237e22a90d284b3170c32b84f8847308e412c949a91270ca430346539d7e3bbc1578e0a8a6b0d1c0ab91028a5f0d143fd44f38352069c449852f09e614d432948938352069c449852f08b24b3a189c20f068a0c4a46ed50b0fb620ac38d48db864e4d5a28fc51f10461c1246cc36d000915be14b82f90599126635687f70f86464c2b784990d991ec61e4842f11b1154e34487b10f86154c36781b705da0b2246cc153033a40b427e48d790d6423246ac72b0c9d1cfe39f948491a3444c41048cf857e1f2a38bc71726bd23362f687ca861f0cac187474ba70e0f7c3a548cb8a8a1a543414817a222197238dc7050e06170432a90028153197438c871b0fb6470a007c1f72a21002e14b82c88013079c00787510156002400580a88f43062c08e45a78d6e169c7cc465d8f422cd432e47a18cba20e485d91d122162b5a32ec839239620e48e8865d10563fa438c871b0caa170430f86ff1195197641c90bb1056197440b87190e3619542e0861f0dfe1e844678fed179d205e41c91ca8f432c9c8148b0e8cbb20e48e588390e3620e441585c10cba46fc38c465d90723fa45e5871910723fa45918ad30b9247443d0865d102e233469588f6919f187c2d290292a19232e4658c12919b3fa43f390bb173e41ac5cd48cb97a63fb459548c982724cfa380c1550e01231e2338290918b07e4a1848b39ec64df2322c3c108b90776362862b28663f9c1cb91b303ba07fc1488679111e0f5c88d842907820354048807d0126496474c86090c890a468d98fe703fe07741cb86c50c5650cc45984bf296604840a083d5052210a2461cf5b08451bce37994ea918311a41b548bf8bea479ca4242b78d1e0ada2b2c5f9117d097e2d4825e89cb138c35c869520950c262ff850d089641d47fd85ab0aca1394147430786120c1c44584510a7d16261968588866f13ac8bb42b7806200bc19582b68513198418a41c98c16085419b92eb03923d5c14448bf8d1a155245ec1910256045c9998f888003000460848bb80024632148c001052122de0008f608a5f000429745b1800216c2459c00129e9194e0008652916300048b9437780020dda457c001242d229e000943e91430004a0844518002114244ec00120a90a6e000829a82c700040b1489780023dca449c001259908860008220911f0004853427f800209fa445c00121d9221600090a890ff000481a428f80020a3a1eac00107a90f4600083d088d30004234487d80023f4243dc0011f1921b60008f8480570004015407d800201f2435c0011eed219637d816090c704b484146298c6218a40f04861a32a2f1a42fc69f1cd9217600083bf2041215e8238195031a) (ReplayFast.packedGroup 6 0x125c5ed43199e5e12a425280190c6a304c31a801907860c644cc84a909ba0f9460f8402933312ac24b8999081e0f3c2068c89185e32d466b8c95240e316218ccf2f003218d425284a90632304e37e835d0d4248da18cc4dd0632006465b8403895618d468f8c9d01410c66797863509ba006468384a5095612a418c83e59aaa314a18cccdf1a1d006600c8d51063212ac797431988063364201801908ce136c26e863513320f948d990bd18260c648cb81609827249463844038032136c61b863513320f3c2068d55185d006600c84df0806258c8568c3692c732dc4b1944e8807006425584df080642b466c4403803212ac66c84dd003212ac201887b89b618d406a91b308ba42f43dd8f32880718d400c84ab09ba0ed42018327247a1de41fa4019986e006426f90ac8313392c6ee818f1d29006661b84df09b613740c4801902c20c6c198835d1f16513c68790bd18261de406a90f310f6503a00cc18909ba34942408f151e623acc7238ee91b2a3a441d481f50031349626f84db183e32e468790bd18250626254840f1a4a2194629944f031134962078cb70311347e2ed8d069a3703dc8ef4403a15e1a742018c329a3348c4689c759133f1d8c4cf4d11a40e3772609c9c51826266a687c3bf0c6a2664619944f01aa0622683c5b5236207fc7f344038e1203542014ce99e1a391c0ca8dd897b733a46488bda99d30f6438e8d071b2a33a46ec49a9935234362558cd89a0f38744048e46915f22bc1724d039396340c4e64d0596ee1482681c167138d1a4e340869292e714c44b949ad8bf226b23d0c1290f410e1e094838687470bec1d14d01824e498a18cc0fd06311f5e28887d6933f049c4cf4cff828654aa67ec62523d918a60fc8628916f011c45b4cf7868e4f9267ac02f2269135e34784d6809f1a2c0274c73809242aa2c2c6150b092ffe6398bff19990c461a3831098af315c78546fd99de0582188c6fd06212286756934d1d5513262ef857e831322840c443e5a6ee0f94208840b19ca1322134c2690afe15020c4c1891d6533ce2f285dd084933be37d917499db20243b18771033d33a63b2874528a1339e34b86e4917b387477b8ee91c8e3c347488ec701d20abc45e4749818e1d22672c6710cde30ba671c3cf278d336679392451dd51e1e66c87872a353386319947d27bd337e350927099bb4c549bb83cf293d336e7e08fc90be133663c382430bc6107a669cbf526ed331e097810897ff05a465541c7838e2d22406cbff101a37dc0b68de8901b2ffc0bb880c97ff383475081691ce90fd64e689cf11f6272a13ccbff04f2175c2f483f4998b346c0b68caa844308841904cc387ae4eca660d2750c7932ee7cf82e484a336c41288e5e99733ad474981831c9132de7598d9502d63a42658c3c325ba16d2654c3c31f01329e60b8e9a994b19b41734b87838615a25a5cb8706522d2a651cb770f7532767488e4703063aca630c0c5018e3b920d8c1b11d49254683e895118c237ba4d1c5f50bee2852450c9a31141326e0bc81771ad506260c48e46924b24947494c919d2238740b78d94991b207c0b04c8baa4e3a92644c6111f2205821b3c1bd06ce108a642cb77190a3662643d19503c126764ce8eb6990b05d47104c839c76062c76f4c818c162e6263bc1751b0d0a96152802a8633022418c815c98e32b147984c6f81461dcc6174c6d82d205dc73d4c2f8c2208ac2f7456d8ada3bb260dcc1511d6306c0b48c2e934703244d14c6b808e49ac043877298d305bc0b88d8c98cb40bc6264c638c220912630c1751af131766cc8e211d6e004474a4c5b9c9638ec31b8e408adb3b342b68ee298af18dc78849558bc2174c06f80d712a9002605f800892ab25548a345cd88c217325edc0a10e3b1c747484bd99d663c140b68e9094a32f6c5ec8ea0814326f405089c29353305447581831352294431b8e4a98ab05b40b48e0e9893312472e8e3903223aa2629c48304f1313e6c38d990c6e3642626d19510f931266248e7f031638ba624c1872209311e033806309ed310e7028e210c6e385a0c4c1291b2a06246ec4c3d83e61dda61bcf251dd218dc7984c35aa323bb2619c3bf08b930c6817887c985f381431b8e2094a329447334c299d62385c0b48e86983f387475981691d21306e4758c1502d2385a60bce0502d2399a60acf831d35304e2c989ca982318543f345db879e4312004c12b001100562ed801497b72f6c6c5816b1ce92f6e0b68bda980305843db4bff8baa17941fa495588f2492a4a4c3d1129223023b9c67f0cfa1dca406c1711cad0a6e14d8f9a8c5306bc31447b7901a1edc4aa8d6f1bc5148657689b10bea14843824be1a5e630740b48c2096ef2ddc562427997c209e25f6c60b25b92f8615c8b5697b705e46ba4bd99b0605cc72b4bcb93d628f419589fe978f295c503832b13e52e7e4de842f13852e4611f8b9517212e6601181ca955b2ab41704b97844a08d42f74b958baa179c1224b91828e3e94916827897174f1c0534b858bb2452a520c5d328f11eee31a8a410f75089e113913696ef06744d8438387760e0a587c169161d2d5e0a390d68dab18441fd46d38da6195436a46e985421ba21bcc5f30d120de49564b498d42497a595c23b27551e1e2ec8786918323040154b23a7224e3a587c19f1f524952576cb912832))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24061de890097c304b40998de08c8f356c1f9464581c2191c3224bdb9cba36fc0c98ea8979711a489d802a940708545014b9f82aa39d2400c59310012d2e87082e496672f2c5a58bcb065a0cbc59948238b0e208a5c3c60b170d070617981c100152dde196824c96bf1aec9dc4b298d1e0a543cc4af19e56391c24d8f1c955b48747a44a4b8936155a51dc3451f2526c621f82fc93533acc0bb8e1c933b19949df499b8b2627b24ccd3eb16760cb45af497da28a27c4529832b140925de03a94e892e71aec2a040d5820e03524b1c6a5245d1dc64bb877092934cac1a3834913a524be8b286751ebd22de9f589f685fb0bf417d807c90f721ec45b8a8a92431a1c8dc48b786922c0a43dc3472a29208e3548fb90d9d20264ef8af116051fbe30b8f6c8dc719ac33986e28f77084c01545d98bb2178432747a19d26365c0b78e1e8e13028c4a44601a05e313478f82e0895b18043844107895a0d1c08347798bba175494e86488ecf103c43747579c863754747464d87860efc32643a9800a0ea41ce8d388eab0d0c3fd458f83ae0b822b4c047009a1082256ca87068a299223dd19516250ffe0ce83ff0a39096638282590e050ffe411915286e33f0c80b43698c065162083c34915fd03565ce8adb06862ca204acc2b184230746128107184d00f69ba897c8023004401e822d0a8a151c31a8327069a0d447da94810b1e025406a8d52812b001401985450a8e18d424b8ceb1a2a3354a408d4703e204d402b89b1085e0dc404a8d5881ab18d42a38fb51952132c21583bf0e7a494423e90af0a8a151c2a7836901a900f619f803c87eb142c65b43939bb2034e7238e91240e3aca050c393005500f601e8011069a0d4426d84df07ea08cc050804701a609fc879850b1d663c947868e91196e061c5cf40a1892e142c7598f0d1b2a37640c6937d01421d444b187670f42391a1fac01109be136c1fa804710fd0fd61e7801109ba119c1a8803d0c6a132c1fa8d1f236611ec25584a9094e215c49784231a06314c1ff8c1e88f700f41e780110ad210921fac3d900223d1c26e846709b60d4401e8635064e125c23c847b095a12ac25484a70dfa215c486872b11420fd465492dd16ee0e62256c3cf0c6a125c21084250ef245bc25784ad0ba632a496e86fd0dd32b141cc427988fa120c24082788807100c83e457f830e3c3a2b4c23329e50ffe11986fd08fe0ffa290c5f51f96455a249c5f520090e667258eb71a223a52044c5f526ba455a01ec4df00220efc01e834d01c22ab201ec011028201241df887e803319b4171401180224c8c00c80110ce20224a6c83bf08fa18d439e8d09000a15142a38669064e132c2b483991aba30e401e83a90afe14842498cd48aff324c92e8c78873317742f284ab073222dc21445698c6a004404494d9077e006439e8d090a8a151c19384cb09ba11f42a78be10a4252022a7c5450a8e18d43dd9480811318d400c801108f219a42ea854709ba32c2008c01908ce137404480110c6a0d3ca9791430af646c4361833f0a1611eca9789730d0601846a8814b215a11e44aa80150c121ba2127cf5d049e094c6e144a5a2521c121dac7950ea9063e7098d8f02de39fa058c54f1c0902b605680b10322064c6d440b19b66065471740ad9b9638fc0c78e7e811302c426e8011003218d4056847b08f20ed404486c30afd022600c80b1015a11ec04443b5a43e01cc11e82370ad246c2056c0ad076a0062056c01908f2119c23d80b10022137431a857f0d8633bc05683ff094a1844a1544a58bae17a41fc40ad8c6a004400c847909ba11ec2bf84df078602b2058c019076a18d400880b106ba48dc11b8f5481c70e5c48640b1894a006423c84df00220f0c23e863506ba490c23783971fce44cc025890107aa230405880e28aff16d43048cb0894b18d426e801100320ed4683847909be11ec1e18609015a32c2201c9211d250f9663b8e04815b3f9c222890081130224432923302bd004600884df215a02b206ac5211d6d02b6233801908f6137400883bf0c6a1cf42018c33017203548d984a5015a0f9437e84a90ef10f962bf87ef19460f92056c01908f2137c23e8ac5092e3adc0568c85095e266a252c479218e142a201c01909ba00442158635077e1cf423e847b08ce0f6485e850908f21294201457f89561de2201c327099646cc2bf840318ba267425886fc8aff34143dd44a5a17a0f6424b840f081646cc4508c8510f5100e2018eb68023006400883b5867e142a008cd0d0032004466c84a9094a354460a847b08fa1bf41da418982de23aa008c019189e336425384a9094a316c1ec84dd08f6136c26f90bd08f211f437e83ff188623ac2bf801102de30543dd89852a5e03440c44557901200343b44493869e1b921b8c0450e6e01743b687a506e102b66cc8f211e3237740d280810eae02b2201cd991c4253846ee437186c20dc41c543e59972103c51d43b59836310c1da80c914950ed662d8497135233b21c3c0ed0596046218cc0ed070d00666a98018812b129c69d40198c6a137400c831908ce35441da88652a5e450c2bd91b10d861a846298cef092648cc915855702ba025412143b58c6a137400c83192a5e15ec36183e509ba0c64a9780d1133254c46a88403076a10824ccc4a909560c640a58d51215a54bc06883e50807) (ReplayFast.packedGroup 6 0x1c7c92384a90e4515ee0b584b709bf450c2c843e7a05e1c7c39186650ce61afc1f388c3092112de046821302c2254221fc4691a85084e046822b03131f2c0b5838d0c0105ae04683f302c205ac0c4850b1921063e11f9495048906260b58515011a0584a418213088a254406880e30af606240c794bb01a90fce19f803b22860d7a109d48302d602340b0895110a654bc0d5806302c2063c4a88fef22860f3c28a846708da255c2de821307e6103c6618d4887e7062406a897911b1084e319840d0312035201cc951228618441228039042e084c4478d4282d714543e5816b00c201c40898029110908ae3088445283e1214a23416b811a14541f9833f02c20e341fa838d0a2a119c3e5849702c20f6430883cf290632dc23e89571ace12142439447081e101c976843f0ece22842628bed02d61a9c1cc924904550fce1af8a41047e2e148a18143035642b408980d10846009c25b81cb0912182c2f5824482030554559408d9ed204040b083f30dd20d3c26f83f30dd20d3c0808161183e02341f488bd011a1c7e38f9280917b339439146e9811a0d748a180d70b23214c63244df8a16307a1f9c35706b607f606b949082031f2c046810121c240bc01380f3232a07f436082ea820333fc1ae408d9ed2023406b81ab00c6214ca488cff0a2a05840808237117a028c2368d4884f30fc4233905d12ae199433392690a81040604680d70356018c429952f19fe14540b08d410a160fc42338389014611b482e8d670202199c1f9422b90de2992046c35b0a2a125c0b0833f0456023460f850b07e20f641e7835d04f2011c06793150836099445082d70b2231ba13cc161047a08ac13c8c1f0a160fbc61483d90a2a119c1f88ca7092e137c07194bb095612e416b8c811142093c60d8d391635164663d8169196909e680c8c5b1646142c011802117fe1644458408d86b60cfc28a87cb08ce02341ae84df26ee033c207841b082e339413c84c489bf08f411b849702c221bc1c994bb01aa00444ab839916921a8487343998b6a1ba21c9c497072621bc24b850b07de038c7aa85b507322b145768ad715b62b1c2fc8920811b119c3e5823d0c4a5264591864f00420234203811300ee137c5bc84c50cde25d2640d2431a8616d2591c28d2032029a049d23f047e160405b8c810125172e2e58ad6891303cc013923f047e12241628b228b972a8c2e58ad89adb35b443e4d6f8246009c07c92969adb01dc65d410188d200ac964866d0201172e5398a870b962ac26b5ca41170a108a4abc39712ad35a620d93c494cb2b6c5328a7311262a1a6b3c419278922160108d4885a7121c7cf82d305d50c9644283248da31aa494686d09acb4c8c30793d1011535868a28c769abf0d3c4a843ad83ea0eb201dc70b00753546964850a9a97352ca568e5c9a9705b40bc8d789a931b1c4574d47a7aa326a5a6d481225e2d32636cc6d02e2397264dc1b1193636140bd8dfc9a8b05b46f74d4387021a842484d419c3a3a440b88f04917b142c45e4d398a3238647464d338dee120c23e94fb1a6534de63d8cb502d2335a61dc24f1dbe3b3412a8dc48013391c76b8ef71dd200246ec416b996a05ac61d4d358dee4c8c68fc0d91a3d34a62338d289a3f347ca0b41b38366510a699c4a916ad0e2e1b0839d26960e2a261c4c3227d16c697685b09a5f1b1c2a04277807e094c13b4975845608f42f740a18ad2028421044c38cca19ac26143ad875a25d264ace9f192a39ca0eec54703b9262e2d0898a9a5730b465f4c9582d636224adc95b1bfe0aac70349358a3224d262acc9518a90fce10983f29a531f2c23e84c29a4f0eac02a43f9890a0fe2692c4871a29347e11283f287cf123c1f384909a2b050c86b40398c2200e2688c14326d12056313945a8f033e5c3c088150b86537a687c4cb1f553176354868b0f1d234662e846111a12b8e85e92af0bb52026404832f065a2b8a62ecc5d20050df634a85af06f9191e3088647048911561998f7487f7115430183fa86f3164c1bc4d0d9d4a36340b58e7a980b3654782817b1c392bb65768c048d9b1a1c36645cb8d0e1ab414a85cb22a534260e691e49a0f3d54a6681c307f934167db91d69a071aa48ed4ced8fb620ac8eb405f8d76473402f90cc8b9720847f888270dde172a1fec61107f9172e23085ca99b321fc1ae4ccb865a2cc2314c1550f32170c27e42cd8c520b323ccd09110423fc40aa84fd09f6173c3308798946b448451a4313868a0c4a658c68f130d32a614a8316994b1b140ef9188900b16344024ca3836e206a493c68f124d327635b8695250d325664a816d02e237ea64acded02ee396a62ace7918aa3a8a2c8c591199532266338cbe990b189c13e940498ef384475281691cf531c684c8e9a98bb1704382490b85fe242a62dd013261123fe47f8e928627476c7a68312935326a47824c4f88fa3c1260ac8eb182a05ac62742218442179c110867f06491b9633a86e491830f544604c5798ae3b7a0c4cc430312313a4c8cf0d1c8e3bdc77489911d213136010833b022530ce48588ae985702ec8fc4c2783d207cc7664c2585165262610cab514fe0cac53742218d2e08847a14c1d84060b8246cc611249223641fc45ad8dee2e14520932322f6024a2c0c941042216022d5c5ad0b5601f22bfc57f1d69304e35d8ca50dcd)) (q (ReplayFast.packedGroup 6 0x16d42bd86da85a70b4c00485e70baa4c1c1af42d3800e0b4c391859085a71c8c26d82e2801300241c482d302962e5406b934485c715142a385b501310b4e1ad80098012001c121c72309b6026639185dd0baa192c97340098e460e241e18b1d03fe001c2a385450b6a0fd49b39214800f001c2928d58800f002423e80070bba002429887230baa026498f864904860fcc97342438e464c7c29885dd0baa1924103c7230b624b9a04cc0070bba002429885d5084e1f9404c4007801211f400485d5000e1774391867f05a608bc98f82cf0c922d3400485dd0baa001c1698723263e19242918531040e19c42a38243296e09ec62242438e461c7c12142d38012001c29885d506be179c9804007801211f41998161000d090e4718d56800f002429185310a2e140c9bb8c79199e32b40038c5081331c8c2a285470b6a4b9a004c5e7114200243d3838901323d240b040998f9622ec33885e50bce19fc04c82f30ece524c17140098012228416986710cfe0b9412142d39142002416988bc85cb0d4c17248bd8cfe2e5491f83531f35228600485270f4e0e2445e827b262a33ca3d3c00905a70d3c1a882d2801314f40049501071109067e6816080af33540bc8c388013015c004838911d24c14123405780120e2425a87a7048222ec3e5808705521d9c1178c7305ae33546a68ceb19f6015c09b877a8ecf1f2c17982d2848323a40048389096a1c8c2ee85d504821924973854b99aa34840b68cb2848300241c488bd04820aa42a2854b045e1d9c00985e70f4e1c8c2a385b51ae2228245ec5e70baa4c1c16946778e46193e2ee85d519790026004838904860d3429e950111d1090e2f385d505a64c1412140098712140c00442d38e4617742a285d50a8e193c2da952480131c8c33885dd0cfa19dc2a285d50a8e08cc9bb864f0b6a536456b92e9057e0514467800905a522c60f988c8807b00141b685450a8e4c9c01e48afa64e290a442c885292633c2120d3050bce175497a80d904812286675877b19f51d9e84f8766910b011401f8c4a8f4f00141d283a71a7d1c8e6ac87230f4e19c42ee84dd1e79218610282c88f6f1f2c47447a789d61c8a3b3ccc9025a31fa391c6710cd2412a38fcc8918ce325c0b88c5e8e1f30b46958c2302e6325a22ec06700c21172384c00109b64662376ccc51999002e7d0800b05c21b14a2a46e982c248745db46a785e6002a326c26712d2162c4b64453a892142a1fcc13b0092179414783f908a6142a1fac5dd0baa0fd22bdc5dd0baa15ec325460180ce019458e45b199aa31e40ba8233187116462ee85d50c960d742bdd2a50c9d15264a6933e80df1da403743f589560fd226dc33b000111a6234848e87f3142c30883f8896f309c4ae448997b606340c38db288df121c86b4419948208fc5c28fbb03950fd6326897e87e733e46118cbf02f6317a04bc09702bd00067e6800087cf0b8497081e087330f3c21143938046006c010821711610bae0aa8a8884f331dc6368d451bf905a67548e1302d239fa071c99901c620220dac6510f4e193a0c4d1e125c905ae197832d14d9038e1a2887b065e2382059c64f0ca218842dd408d8eb624da01bc4ab1a5d0026039807725e100060b0800100120d4c1a68213000200241a68353040e0234059902f01b209ec117823505164c549548161101a142c7aa83f107de16d4071886f006e166425584b90789038e2da8c55158a3582059c7cb21c2009c0798188811b14540008009069a0d4c0b0827b045e089411a828b011a2034059804905ae12e423782d5036a4aa4384850a81670584406931510de4aa498a849702c20e4c28580d507de3d540718398811b1f2c870814508ce007443f86c709b60e3c2624009800202cc8a180dd10a63194046800101660d4400480dd0356018c429827b247e30147a9851502c2142c30883cf08da25e436386ed276622ba004c0b300020374429914318ca0022080c10115110026059800101ba54bc42983512286023400481610a2a08bc11a816b0e1e46d469a84190a9105ae6a08b4d04f2142a059c08d02c225441ac823300010236000808d01ba0e32046c00106b208cc3e5827b050a30c43e581610a2a119c65b847d12ae34ba01ccc9512be05e40b68d7280130a2c000c161011a00240008d5f0002002404681610f6e52442cc806102c21edc06880df228600ec0b08d6b180a129c01c850a8003002404687cb21c200a400e802108d603cc000834f02d601cc2cc86c705d60f9c37b869d1a6647842d880b287cf058411583f482d7002487080f3004e1f2c0b5818985f61664363886105d505ae0048001069e0c9c0c490e108d6008400e80290f96023428a83e70dee1a7469985b102d624ac9e2416b8a2a255c0b08c1502d635a443743e7801200041a790e1003a02340b08cb7090a142c30889b1288d000600490e101e600740a287cb011a0f9c8a18fef2922166436382eb00020fcc37b8d251e890fce870822b20ae12221f3c08d02c2084e6a58d0c83130024312828d21c20074612940707823aba0b5cb2115b62a1c47c8ab0801302340b083f30426142c648818900e201cc04683f30426142c0b581610f96044c01383e701a240bc38e8c8700110f9e0b08cb6831302341f982130a1605840c48c90842705ac109857b00ea12dc06f80d107ce) (ReplayFast.packedGroup 6 0x28b456b91ab14a5083639883d308f6453410644538a2e0af42298a2d03362842229c49308a50af65298a31057a295a25ec45314590efe5138a5b142e28cc85c8a58830314f42888180848f49e485f8a94830314f425e8181048215141738337090a09e4193850f06760c9c28682070b96091c30b9003077d15161208181090a0ccc13c450f95362b8455b8adf0d0e0ea44c344bd9f9a06040b0848502d112d60a9942316fd122630d858b256908361068a0e88f7284c51790a11445115e4fd832b13cd10ee35486871e7e4fda218c50d0a79109e7db90be87eb0d1c1a48b0083030604173c625280d0b9614b82e685c728bc1ed8a32841b285c8d48a0c83331a1c93c88270f8620a43e885f502ce1fac2c2941d2302010c0f3843107e906068bb818115ae06645f18a53177a0f2410684291831083656c81530d5213f43ed8839234e2c9c1068b9b202e1254607420d95b21aa48d38b27068e3fa49328c0e833345dc0c08ad7033228b4508819b0a7a143c85c8a2083372b5c52a91a9224a3f0c510845f202e14349588a48833345dc0c08ad70d0e06645d785fd03362f945588fcd16f60cb484888211ee2162423d419b8bfa2b5c34390bf10423cdc55886a9234e2c4c4909017068e2f7c24a8b7a833345dc0c08ad70d0e06640cd8a95041a14f4287916715450836197832d14e60b94543419b8a7a143c1714199a2ee060456b868703322a5456d90bf235220a44138aa30ff21f0c233850d25622b3c30d86c7256a161c2c594d5158d06668bb818102a62b5c28b8fcd02c23a0472e8e8d1d0e06640cd83a7041a134c3e787c1087508368d490b9177d06068bb8181084e10a45188a5714b62734a4388370c2e268c50a83c910660f4c27c865f0de6083427e81571fba2822213c42708a610a4519445387b628ba213c427139626f4143853d0a1e42e44df4427884e10a6288853c884f109c343927910423cdc2149487142d10a6213842902ae015c7e68a0a88530f24343913d24f1109e509805714b1090e3558242857b125c30b86a9290e20dc41a88330ff21f443e183d309f613f432b85c3079224c449692b1057a2ee21fcc7bd0fcd0fd609c8d2687e72a5c56f87c5154906060c0853d0a1a14f4288824705c73f341f9424795c2185c12341818a7a45dc171850d03010efe55983db156d060629e85110bea3f340b081810c2e0efc5598a7f065a4ed21f9c161077f0efc0b4418182c22fa455b8bb317021a1c196942924f23a1c740882b07be1dbc0c0810302d10efe9ff83be85c714f48bb82e300ae124c0a98a970a1a46a454742e38a7a45dc28882e2877f215c624833181e24772172d20106621ba497542e39f9a0ea41718999065a0b945b643a982a624721c4c15324990b961e484fd08ae1f6c41592790d0e1a8c60542e38bea455c4108ff109fa13ec1e486570f322db2169c00525a10b3e51882c9942a53fc5124287938226f44e68057139d091e55a8aa729fe2a62121c615291106ce0d981e0845b2cb41a18ba084571aa4a8442078d521ac4552416992a205a49bb8488838318ac4624165800a3d0a0b1c0050dba1c42070c32b165102ae052822a813f032438b40998ce61a4a04ac33b038101fe1998a0280af3f0c5b78ffe807b00fc3974013817a02aa004c3a110c5001e1a38922800b354c0028063000e018433e8671007a14c43918067248e4d145fd4007a64600140038009002500f600295210e461804026804b0092151c6a68c9326ea25ec69d40138e46180402680490ce219f42a2854717f6311c25e894b127e250c2c58d568013004c002801b00124c3401e4013800a1c8c2a2854710f221c4433886900261a1c89086ab0b16132c95b403d800e0014031806100ca019c39185e70cfe136c387831d02c9004ea9087230c02013402485450a8e216c438886710d2162c5a94009800e1c8c00286010cee136c004847d02c60d6a004c7230c02013402485450a8e5484820893b0c9a2d4a003c5dd000a011c2f2804d08521c8c0028601009a012c03385230a4a1de400394d9001200f46ae8d21045e015c47140098a4a1c8c00286010a46019c3bc800729b20134025822d0079001ea9087230c02013402485450a8e251c4c08995286e2d4a002cd590012001406e8851013d001600985d50cd239b40708009012a001c04c800508fa01fc11787230a9e4ba456b83f911d100160708099001202549828723000a0db42a2854f051622ba070c0090e46001c00985e70cfe000407082c9045e1e1438740e1812a4c140098247096a152a04ac2070012004c33f8243012a3e6c91f40958012081c1c480e10129090e003867d0cd20a2c4c94207800e00240098163013219da0b1c7230cfe00041f9822f059d004e00483510012001c39184db0132004c1a6847d045a01fe391800506da151497493271489004e03f8013066a058204ac3bf02c501fe00480070132081c119800506da114a009c099001208b4003872309b6081c13e9043048608cc8c18287080e0ea4442800500660e2442e8125028205340098773012a01fc39b4243800e1c8c26d864f0133151c2a280090e460a2c2da40098132001c2ea86690012090c73640098132002439185470a8a16d42bd918f0f6d026604c80090bce175498383568133001c39184db01320b4c39185450a8e))) (q (q (ReplayFast.packedGroup 6 0x1e6668580db07da192239ed30d0e7a18140024785926e08dc76e42e981ce0ba415793d28ef3082c43645cf82aa205c32e865b0cc21f6c9f385cf0b8e1e8a3b9c1a9034e01f23b3c7e702aa055c4e344f389e613ac17f80490096304a39bd4291701004e0c68253002504460ca811126c11cbe5fb84cd15ad1ca6164853a846b08d439446dba07643c414744bd897a23d235ad0710d2505a6293852302d1131e35288a722311166024909a86831b6c35a86b90a290b3630a880484371d9c1a0821b059a131c5d54341941a0b345d584590a0a2d843978bad08b22a3c1a3873717520b345d58341167a44e480d883b05e24a3c5d34341859a0d045d54767960e1d9c59e82cd1756116459a8ba90ee63ff45b047738e5e2eb4354889314191d9e1668bab067a1162397cb6508b10b363978bad0ece20b436091bb23120a5c17993ff05991d9e3b38ba70bea3f345b08b3d0e5e2eb454784590a2251948618b068ecf1d9c39786c117591d9e397907317591cbe506872f1f9a2d8239bc33708b11cbe547832d0a022e9229cc2c90a7111665068f6917562a3c5d2850b02a61cbc5b0816108b23a3c48d84da8e5f3da42858f2f141a1cbc941911f00011cbe7b4850b0a2a3cba36ad1a30cd220b2365cb35297e199e000923c8c7b0d1c19586cb061e20844198f508bef1ae434b846705dd174e1a18349141515fe4e991bd13c227642bf89df067e26dc386860d13a915fe4ec91bd13c2274c29a89b68aab363c0b98e7e8a8b0bcc00544ed849e3b7a261c6b11f9e1184796445b945a29544e48501140910061158a270d5a29621bac143027a130a140c3cf0882140c14086d4862f199c33c848e850310042e985df0bc6140c220941506f60dd418b850308820a0429b84d90a890c5e18b93150fae42bc7fa850d1f9a116a200d3150fae42bc18b8ff5079e506c286840108b72bdc57d8b03160a347457a43fb8a060f3c22d83fa862f0c5c185850308820f3c8578b1514d2234c5fa86d50146058494a93150fae2cbc28083271012350435280950902043c5e5445b8a060f3c301862520263fec95f80d9277613b40d388de862f0c5c185850302c23a440aa8157136d0c5e2818441079e0c5c3eb93150da90c5e58b8a611fea2c4434685f908b62c4c31283cf0a060fec98a941b0a1a2c24358898f06da0d1c1858719106e20cc3f887310aaa42440db8327062d116e30b8cf713b10c5e0b08317162e298440c89d8862f11644f08949136e275c0ab8317052a206c4e84459865a2e7a223c2170f750036060800c87530584749942914160ea45c043f38a460b221aac60507e50bae1ea950f00550b8e64285b1080a40c2164c50502d10af60a9891e848f054c17541819a8e09e20b4c18102d2149491e419ba8ae200a0b4c337048e05a40cd81810a4a140c5f38bb10856111c225844d17c60bf430b85f7290e3be45f8424782d2066c5f541698302112c0b4420d85160d52103c33302c105a6281816903360cdc1718a2c82d305a40cd8181040e0cdc226844708562acc5488ab10d0e17f430b824710521f4431e826f05fa0d72103c1810a4a09046ad8cb90cd223fa0b4c19b0302149455b8fcd02c2356c65c866902d1066e0c0844b0a06081c0cd8a5b0302149428b820d08ce0cdc4e6857f0579083652986170591066e2818fcd040e0604292820d0e5e066c22d84590d8e0bf47f9811f19b1066e233833703350836397844b066e0832397c161139e282c0ab8e92840f3f3410381810a4a0584749839382a605545454005800a0e4a321c0050c8511be002846e831300140c44729800a347a391c00512e91c7e0028d108e2f001468a4647800a191a388c00521ad017e002805e8577001415d470f800a2e5a37ec00512c51bce0028c528dbb001461746db800a1bf236bc00519dd1a4e00293788d070014a0b467f800a323233ec0051655089e00282268cef00145ab4671800a24a22aec0050ab919a600288cc8cbf00143d7464f800a1c420d6c005035917b600285ec8c9b00143944223800a088a325c0051f4519260028bba8c0300149b945ef800a4b2a2f3c0051fc9179600293a28bbb00147fc45d5800a4f3a2e5c00524d116c600293f08b23001440f408b800a022a2c2c005269d15ee00292328aeb00148db454f800a49b22a5c00525c9151e002926a8a8b00149374035800a00d229ec0050dad0b1600282c48a1f00148f544bd800a3e92205c0050ae910060028fc687e700147c843b5800a17ba177c0050d05081e281820685cf17d4a6742cf800a23da103c005066e3f340b081810a4a10ac223844b089a12f4173820708ce0bf43638ff3097e047c2058401081223cc0f182cf1a5234dc13c897512a10b3e00282a90bda345c6a78cd7196a316409c82ef017a0ed48fd420785ce081c16783f323522a3c53e8585065a05541898aa124ca297a25ec3a902c23a4a0ccc19915a90606281818088f7083c86044538bea1a1c1df443185da07343639060864b20a43fc87e908610a663528299064910c668488108853054c8b543bf865a1e62173c43b050e2b5a167cad723522a8a143c1530925060621484310301066e2298287097a066c0ab89f883030cdc0c083bf05ce083623d820d059d0a1e14389c88337015c0cd420d845611ec10688331ffd0b3e30b82ce88f7) (ReplayFast.packedGroup 6 0xf60388e9b007a38ec03b808d1cce064476f408d9dd63ba40388e9b007a38ec03b8097081e023204bc0711d3600f471d80af1c0a049c1308161012e3b8c6858ee5073e02c40688547082e4b4ca488d87083a455476d8c6105d2160475c40b180e23a6c01e8e3b011a01da057c0971dc601c474d803d1c7602bc242847d1dca3b84773821911f9025e03b80711d3600f471d841b011b37140ca8ede80ef01c474d803d1c76025c773812d0082098403b8e05028633fc1c690ad1b0e02e40688ee5005a37141d5808d1dba0d3c76d80b129de30ac73340b185520b0c2a4408d84c201c474d80771c0a33fc6c3808d02e6399ca9494ee811b09840388e9b00ee381467f8d87071a03446e28081028642b47728ee901d61d3c3a2855880ef01c474d82612286025c773803d1c7602c476e808d1b0e05ec4e1823f023a0ab476d94911efe02e40688dc50102044476681af00ee29049e691bb2655047608189b90e8624bc26689ca811b02c476e80711d36098401e8e3b03fa3b6c0738117011a1d92058c0711d3600f471d80e7069e3b6c08b876b0eca1e543ad93391d721e140388e9b069e361c08e8ee505aa01c474d803d1c76039c0588eda823b01c474d834f007a3b6c71d80e71dbe045c3b587690ea61d943ad8791012e3b9c09680eb1b8a488473392d304960d2c185816081d702049b1409780e23a6c01e8e3b04c2052c77480971db606ac06880d71b8a361c23e8e0501ce02c64598116812f09840388e9b1dd211f4702814b007a38ec7f781fd069e361c76e817b05fe2612038cee9016238ec04b80711dcd02c604b8ee701621802038c47d1c0a04746c380c301d601c40cf411d9a16151c7748dc50162399c04b8ee7032e342c8ef80ff01fa047c1af811d0db21b7c177411f8162399c1308eeb23be03fc1a0811d8162399c9ea8ee5012e3b9c13080711dd611e477083a526aa38ec0b0847d1c0a02f408e8497094e155c771411d8a2a09ac31785e7243d03ae0588e67012e3b9c774847d07ca0d9c77540b19a1603ac06180bd016103ae77480971dce11f47028071161d02c63d18d86812f047c058812f00e20984685809702c6361c06180eb138619a44e584cd1c7604740978071059503ae7028097064e02c4775807104c2270c4e584cd137e119c4c18e3b097605b4663925501d6399c0b086d713821a7427d8ced139905b60b18d87018602c409780712711058e0b180970162132c03882611a16270c4e585191dca3ba4986873d00420f049b28e2282c7025c05884cb00e2098468589c3139614642668ee51dd226fc0ea82370e7a41741e086a1186a271204bceeb035a025c13080710162270c28c8ee51dd6132c685816d137e087435c908d08ce058c20384c482db02c40388261138614647728e671dd6342c0b68e050cd238ec24d84071dc505b6775807124aa1d643a6840f23f6371204bc14f01623bac265807104c2342c4e1834102c2146422f80ff0dc60c6c4e08ee509f6025c2c386430fb218fc4e440b19dd6132c0cb826102da361c63880b102f23b7426d924f068105b67748eeb0996098468583671cce305c0b68edd09b6104c1c38ee488274c3439e802107824d9437543879a1619a471d8eeb00e2098449a849709361454771862f08261c8a1b3c26123be24e407f8e0502ee3b7426d83418d2e0d020cfc771033d0b6e24b838685ab37142078eea83ab09843cb86250f3102c66c38e9b07ca31c40bc8f871db900f6130803d1dca037c429403d84c2214c0ea8e0505aa0d3c76d81311dbe0904733842b005e098403a80d101ae37146c380b10326486c4e183d907be10bc2168ee1139200f46f98625129a157c1b342d58482399c76e8edf061a0d5c0ea8e0502e20c7c16a82db027a342c02c854f0c963baa20cc23f14822e142c042619dd209842918ee684c3106471d80490996098416444199dd2106477285251dd5106625b8ee70756152c6e284191d3601c4774851705920134771849b24ce416a25bc4b708fa3ba22a5c0470a9612da2acd387090a3b822a5c4191dd211f416444b788323a6c065812900e2145c70284b707ca06863b881a0896f12dc7738ee90a47148c77544b79c0a106474d80cb00e23ba468584cb0756151c1648dc5009a292c771447185821cea20ccee904c3149c775421987b20f7c9c58d86823f065c1ad407180e2320a03bc2a9083101c677587a71dce01c428c807680e31e9c7738071092e12e477181d51c0a00bc0d683a1008a04bc08f8054835b032c05e8ee5081e371208fc07109661ebc68581ad1db612dc0fb894d1dda1ea408f854a835b065c68582d71dbe3b340c681e51b8a3ae40d6835a83ab342c334412381d24cf2038c07100ef3b94207807680e31ebc09187a70432009403880779b8a063476f40719dce0eac28c80cb027e3b6c9ff8e05005e01c403b8079025e342c20b80b70c66106c77185b7008a075413082df0c9a11c40fb894d1dda1ea42ac86b50b7511c60658e05005e504c82483d926ee0f920eacee3008a16dc1258ee70756342c76684b70e723cec3c1863503aa15b44a0847084331ebc091807100923b7c0c3818d1cce3714047920521e6086401547af81ee399c0c38ede8f4f3b7c0c386019cce4d54775412f9a1604dc09a8129025e3b9c76d8e3b0c0238123d1c5471b89)) (q (ReplayFast.packedGroup 6 0x58e001866282bf000c757415d800653920aac00306ed034e00184508143000c44e409f80064d42044c003273901f6001889680cf000c80740658006223a031c00304fd0186001888a809b000c43f404b80060a3a024c00307a9011e00183d08057000c015401f800601f200ec00310d5006e2a988068007011c026804b0842007400d8515033e00740258003009a011c39592a92506136a001c01f0c5e000a00fc01b003a1452001c003003a012c0ea850a8007007402591bd00050076025817b00c601840328067003a034c9b8401d8036012c0bd8175009a011c44f888d0c2e1ac4448871529fe20dc44487f1105e140ca0a890d1fea0db444d889924fe1a3434888ab067a220a00dc04d0092006c00e850d0981007626c801b89ce012c0cf801d0036007c023808909b60282044c497036a3d4c044804b02f6067c00e801b115600140ae8887013e0cb413c847d2149022604486fb0bd90226025819f003a006c00f804700020282025cf690112058c288808902c614340bd81551102012c023824f03b905560b180890a1a05ec00d819f003a011c025826304de057c448808902c614a4292888d03ba05dc0f28155110d058e0bd816300c601940308067247a4dc430b80891122110444494ff02f222320eec17b00c60194030806726e222343588163115617d4215826a835b4acc9a4416382f605d444f408982f605d444f806100ce06b40b1842b02f6067c031804b008e01944559371110e17d430b832d049a02243ea888082c705ec0ba819f02c6144c44f88ab110e224444685f525c63ebc57341ad866606d40cf81ad030106d60318061035506b6031801d223e044a0c0c181135105de02680491d123a0c24d8e2882eb06b419b81ad02ee05d40da852b0a4e077410c888c83bb06b40bb81b50a4e011c0248ce8836b12740d64175803a006c023804902be02b40ba86c703b906b60318061035605de8318177064208540bbc177121605d6311817500c60184032806726e2221c4518687035a06d444041ad833e0d141078701112105d67e681b502ea2cd4469804d10ea268430e8623136a1abc45589b51222067c0d688ed0652436c4b04175836a067c025801d0036011c032806704da24444d788d30516057445581510c4605d44d0828d11da4a6c4c685bb0b160944732428d935e26d43548893033d09b68c7801b003e01948da93e9067e0a2c34f94a1261a00ea135c6171981098635493e2843301340248af083cb09b447385dc81a714442b4409f808e027c02480d283bb0a7c82941d5809a011c1cc41b58096011ca3d41ad8096012435d82f905c9067e420817b808e012483180ac82f3136422c4177808e01244374175809a012c31091f681fb03f4152815c82db1aa495182f082c7011c02685690b06117208fc11f16b62cfc0b18fb104cd058e7e68161167229d44f981510a2e04be0008e92823f2d1408f91bd16b9047e4f98fcd16720cb439a811e825b149c1f9411f94ea140459c8a752336405c577849516a901ce06880dd089e18940398075036a0e5c46a408b83e607dc31d406d811601b208ec0d1071903ae7e689fe80ff396473b817702f237ac6bb86690a8e2492002c00513862aac0758a81023a099c03f8453158101fe03f89c3023a136c7a9411da37a03ac48a8aab000a2b0c59a8493158103ae14f86fb00fe270c44a8599098e17dc000407f800a03ac53189c300fe2b047e68a81065a17d4126923d1585044626e832481d703ac19d827b06b6468c67f838d01a24f32075c07f158229c434789c31f9a2a0419680050bea2aac48a909110423fc47b8915d176901fe00288950d3a01fc561861701d60cd43068aab152653fc4ac8a9e81d7001403f8ac30c2e1bdc4e18a81067e2aac0b0891511ca2a7c2f68a71065239da03fc6cb1385001655e80050c462b0a002cabd01d600143028895051a112446b40058c0a0a2c81e8aab13862cd45608a9f0c4a520c002937b15262c8c55c807f0d1a2a04196916681d72af48858fcd1502270c560832d01d6099c8eb8ac081d7270c7e68a8115820cb413388290fe20444538929b10362ae40db85f927f609342c3858b01d6298a088c8211ee23cdc5608fcd150220c45319265202e2aea075d23b157502c634c856f22ca40f437940af9fda077204fc0af1b8e01246d48061003a006c07580a7013e04446e4811d1b7e04a40bb8d9d1bb2438409680b0823b04446e4809f015e371c0258353007a098c12782f31f9a22d419488b8822302bc6e3834f023e36fa04fc0af1b8e04446e4834f013e36fa088c06300ca0184075801b014e184400e801f064e0444089884b1b3a0ac46e0885f023902c615480af1b8e01346e7804b1b860b04058877b1b8104b61f789b2823f012c6e180eb015e371c11b8dc103ca01246d4801d26ca36740938061046600f400d80a707b201346e780c91bb24e343f08dcc81d703ac6df8d6300c6007408881131b3a05d4425809f1b920ac46e08dab0e16047643c832b1f9a213a04fc0af1b8e012c6e180491b520d346e5809f0079044605782f31b8d03ae6b180af1b8e00740758d9d21c20b0415f8353047d03ae0578dc700960d3c1a98dc9007a098c0bd824f108902c61ce83a11b9a12046e940af80920bb44834097875604e439c408d8c4a1e5a038c04321c5) (ReplayFast.packedGroup 6 0x4ec0778d2303d207dc0f78ed11e123b043d4865e87db348c33482791a36326a1f2c6c9055200021f0c3ab080e3c0209acdc91d4a3bc409a803d01020f760098efa87ab0e8477f83d1880e3c1a124c0ed0082060c0658248844b348c06580c9017a3c0476e8dc926ee18441128584876b011ca1c429d9de2348c0f481f303ee3b4476e829d1e110e76022805108363bfa1ccc0c701760dce7808365881e372214ed3210aba0a740878f9a858b0e841d38eff06ca3bf212ecf0905b21ea4691857b058a153c23593ae81ff097407f83531de109760ba8f0301ba1ea41008d23028603bc07880f5181a01f471e8e7b23c23bfc780825b09363724056896a81ff05d4781813905da0e9c0108029035e09741008d2303ba072c11782230a9a363407f8f0106e60f6432285331e090dce1b987ad0e8e51442028dc881ff363470887a91a460f7c1c38e7b01fe05847a091e0870f1d249104379987615fa1bbc3c1088a007a046c0db07da02343cb83170c91019e1048066857319d415c8710867f05dc6a8848e81d71be426d86d50001017e8de833f00be28e451f8377092628a2070c9c31f9a27fc07083790afd03864f5833f00be28e47e68f69166603ac56488290fa21fe407085c9042217d47be902b04ce0734a17862d146d03ae19f89eb1f9a3da4599805f147228fc564882124ca3cdc07540e19f9a27fc4f5833f00be28e42fa837701c10de64f5833f00be01a451c43779f9a2452075d017146d017e02f8623147d017e0758005068e017c13391d100be00141a3833f04ce1a1c354837710661cc494d8a3486ef0c2c7b4833f13d62ccc9f9405fa07a1b240028347067e0ddc50d86b10e3220cc18789eb067645dc278805e86ef461413343018b0e163418043678d2a53e21afc829106e0f7219fcf6914790c0691d8a4c846b103411a422b89621aeca8f401b803646f4513401b803628841af801b1442520c512801b1442086c19f857f04fa1814313822b297240c4a6281d703b64ddc19d81cb06010cfe1158a1d0d1a006c51089fb068a1814145833f14463eb47e28a1e867f27ec1a2822b143a1a342138d028457006c510822b0c3e186c2bf9441143d08ae2fe801b144227ec19f85870b52167c1158a1f06ce15fc3f194dd13cd0d9e2fe948b2972279c0e692770fbe15c219fc5ff067e419c2bf433f8fc60b744f3401b80360d9c50d89e713f60cfc2bf8377144a236c3038b3504550dde00d833f0afe27ec2fa845704990cfe19f837714450cfe30b86a91f9a27ec1bc801b13ce1a2c172834709ae1fcc51282ed067e4f221afc35f251e286c1b38a2122160e1c5124355879e18941aa43878d521a1c50c916305ca055c1c343798b0e163491d8a1e85cf17cc400401b86ee288c389840106760a5c94d8a1d0be60b9c2c9801a86ef0d9c19b8a1a85cf3da451285f50552185c389885510b2288c200859310360b9c31d81b7019a0de43fa83ab11610d9e1cc821b06ee0d9c41b87d124c2185c59a8a230b2628741838a18873342bc1bbca2505ca0ddc1c3cfcd13f50dde29a8a1886cf521c1afcb3514450c0613e821128ed0b1e17c811e85030f3c7ca83b4847315fc11c8af515ee1184163828115f213347b78a5c85030d7c57b8511160a08e457a82c705022bcc18090b916050c0694783010c2e2bfa180c23915ea0a04180435f8afe2974a818af6847308e48de8b0484730d7c581823915f24a3c1b3423986be2c0c1b3857f058e145c31286f70d92463c0008a5d047243f40398649071a05843d0436786ce0d7c9458b0286cf2bfc1b382c706ee20dca43437786be2c0c34e8467058e163457c84970fe21fe43e894a524c24d3457989dd0a12183457d8011219d0d9e57c82c715fe0d7c581849715fa161ca4388370fa249848578af286bf0d7c57f85f5058e1a1c23386ff1052209c41087f90f863cdca438b050a260d9c1488c1086cf1afc289829107f10d7e1af862316090d7e1638af70afe10ec52e4301a9fe2bca163cb0106022bfc59a8b0325062c1452e82c710423fc41af8af686032c0481e86bb05fe1a5c84686b5254e0c042a0435fa7ee15fa1a6c60f19ba16b21a5c21707ae0ed21a0c50d097d0cd60f887aa864b196c27c41f983f23072190d1af18490c6e36386fc8537138c14d427385e6462417086c727fd073e357834523b620dc3e887f90bea1f8c343858d048650bca0e816d0fe6073c13983a111910c261a39158860f0f2421783e085fb3da450a42f996be1aec37d8455027a45dc26e86970d250bae2d286b70ee90b967b489cd05ca208479b91bd139e405c4e38fcd13760bac932857e85d7187ca8242e585ca27241759273224226e47ab89c485d70b944e491bd139e26f485f865515ca2702172d121138a0b9483289ca85cb44844e291d729ba26e41958fcd137505ee27586b70b4e05ec5c142d58d0e1e0207ec20f01c1000e00180fc825b000c09642cb80061b6a164c00307e50b0e0018728854b000c683429f80061dca14dc0030a7105a600181688533000c223428f80060baa146c003059109fe001829884db000c4a2426b800610fa128c00308d1093e00188c08443000c1104219800616aa0f2c00305f90776001829a83ab000c47941b580060c220cfc003107905ee001830682f3000c1fe417780064e5a0bac0030fa5)))) (q (q (q (ReplayFast.packedGroup 6 0x34400a8f03002638f424d805b1c22049c0178d231cf631ac6c680bd01b20ef478488ef0172015206cc0bd00b638440098e3d0186039c093804102de4c5a061c1e300aa052400f40bd802638f402d8e11024e3bf41ef83868107005478180131c7a030c783849b1dfe02f420d8082817b005478180131c7a126c77f83e11e0d020e0098dc91c7a020c02d8e11002638f409380c31b9202f424b80151e0e036c06c8ef105d23b04781849b1dfe348c002812d1a8230149c5861104523e3c40e40db80b6004c64589a90592001206cc0151e06004c71e80c309363bfc78380bd00b63844093802f02920364002812d0a5a301478080d70ef23bec1a98f09007a18dc0fa827681b3004c0418e3c818702f406180151e06004c71e805b1c22049c26980cb933e1f22061c0151e06004c71e805b1c22039c09383ab074e0ebc1628f011dfa3c240c0826d02361d943ad80c321123402061d293134a0fac60240bd817a004c71e805b1c220054781849b1dfe3c1c0428b4e817307d41a98edc810b004c71e841b1b92020e0ca8efa802b004c71e805b1c22049c00a851701063a94022808503420054041805b135204b4783408581063a9400980d91c79020e00a852b1e0d005678380b9010602140a5952b1e0a058479a850b08f200547a44085802638f475280d901723c04041805b1a4602140d885471b92030c0b085150c5e08544124083802638f402d8e111cf6020c0658ea4810739ec02d8e110296020c042952b18d1020e00980831c7903660c58efa819709e44c440c9805e4c5c80680010ebe4e62061c0131c7a016c70880e7024e125c25381191dfe1da4006c39f001902f60098e3d00b6346470840b980b602e4a98818081733c1c20780132a66322c042c05b1c22004c5a78e3c8107064477d407d9e02103c783405b80b601f473d8083017203446e48c4f1e06004c4a78e3c81073c1402d81591e0d01f602d94ef01e21ba2038c5332159016e02d8c4f1e05016e02d8efd090a3c1202dc4cb1d4a3c1c05e8071002638f4094836d074e01f476e80d900b6020c7788145010a1de40b18eff214a126c1b0910d06de39ec1ec921e810b3c240f881eb1d8211c4768408380e207bc06d407d9d4a032402d81f300fa3bc202dc4cb00e2016c78380131c7a3a9409480411a464cb43b48083214a3c149ea8e7b0e7a03b40c183b3268e3bfa041c0131c7a00cc00480051dfe106c645407d83ea07b40f38ec11da20b0412e90e080e33c1423e8071214a3c0c78380131c7a01f424d84071dfd01f60428d8d00fa39ec0418ea5002638f40c180ed04260c643b2874102b60c2c00d40859b1a01f473d8ea5002638f40c18213018604a416d407d9e0a11f403890a5090a3bf47818d8d1e0e004c1988dc91916004c71e84072782101c9be89671dfd01c602d801300e20cc4645800480e3016c109805e80b73c1c1648f04808b030c1128d8c80273c1c6918013027a4cec0388ef10196021402d852b2a0e4d04708802901ca03e409892351dfe011403e8f01073e03bc0708d8d01ae214a077cef103d207cc0fb81ef00aa3b4476e8f091d8203fc77e40e1818e4c5a03ec4ab2a3e08ac29e8ce680b7016c03e83991b1902062078f0080fb004c0408f0480b73c0c691805b1b1a19a40658e7b1c2203a40388ef10272021403e8eff008a0e8498b81f303de3b7406dc22f1d8101f60658e7b01d2004c06b80711de204e4042813d08360f84028931703c607dc4368f0880b701c47788f030272032c0428e7b002604f402d8eff09720f849d893ff01ca38442038f01070e0f7c77e839d00aa4c5a02dc0711de23c0c09c83a1005a011402d900d0ebe032c73d8d23244219a4708405b819639ec041808500e23bc4009813d03e607dc02a8edd1e12016c03e8f00819703dc556816080e3348c327866d00e2021407b8161243a0c72042c0131a4619a47088e7b1a8231a4040c0d710a101c60388dc900263bec16b8ed104aa15fc1a9826280e3004c06888511e09016e3a58efc80273a940098359180639ec02d83ed05c9016e0c38efa80ab3bc40f7808080273a9405e83ed092e12ac25c8f031dfe04dc02283a101963844017801300b63634038805481030a7476040719e060e840228ea5026e145c8528f050102103c0388dc907b20fac9d68efd0e8e1eb49d34081a14a103c09a40719de238440178f030c8a3c24a3181f7239d016e0098ef10196384401784ab1e0612e477f83a1008a3a9409b8497017a0fb402d8517214a103c7828dc907de4f5473d80e9030a30f476e864528c6416202dcf0307423a9409b84970f99004e009805b1a3639ea02dc05b019638442558f0309723bfc1d0849707da048a02dc013019612ac78184b91dfe0e840228ea5026e02f41f690a5081e3c146e493d51cf6021402d83dd0079016e09f80db02c63c24708822f066a3b02009cd8d0956016c852813f0196384401784ab1e0612e477f83a11d4a04dc05e83ed081e3bec16b8dc91da20634040936100261d4476e807100fa3c2202dc3ed0956348c32786a51e0a0a34070405580b60152065c4bb09663a9405e8d23019603bc32784871e09032e69180311d820aec3e540bd819602f41b940ef9de212ac78184b91dfe0e840228ea5026e125c1f680ef00aa429477d8ea5026e1ddc0c6836481df) (ReplayFast.packedGroup 6 0x46f44fb91a90a0a27d2058c10101ee27c48de89f701fe279c19b811f021227b48908829104e1fe43e180b113de51c421890e8821303dc4f880ff036a279a07fc9e9237a27dc8d492c5023e1a3412f89ec81ef27a48de89f70c2e3cd44fa80ff10661cc493c91210d0e27b408f8ff509ca03da07fd1bd01fe27da080cf3513e903fe7ff91bd13ee1aa416340f981fe278c07c89f1237a27dc79a89f50202195435786b124f227bc4f3882105ca3fb479b919b0afd040607c89f1237a27dc07f89e31e6a27d44f4835f0fa2015c4f285f50c2e04043c740ff821203fc4fa4109a37a27dc4f4853505c904063468ae313d903fe07c89f101fe46f44fb861713d22cd408f9487106e1f44080830713364982080d0af13c903fe02f80ff13ca0b948de89f7066e047c35480f913e227a42809487064e20dc41a85070fe21f0c4fa868717ea0a941b689dd13d903fe07f93e913e903fe07c89f1237a27dc02b89e881f3355407c89f5215e03e44fa80ff0d3612b207fc9e913ca0f248de89f701f227d4239811f0d5203fc8e8865d224e20cc3ed814f0f36425419c866113c60c2417240ffa37a27dc07f857f068a3cd44f140ff8c0a16c4108903104fa3ecc2c28417082a4ddc168878681f346f44fb89e90c0a03e44f28fc316de405c38a89ef0c3e15fc2d88211206209f47d98585082e10549bb8787289a0b4207cc62508860f3ca25898f0e1e0db49ec858722be176c4f640f793ca53fc4f340b1a96a279c4f482eb023e42e41fd89e480fb3f344f14007a2ee02c407f807d0122188c17c82ff0d76181407c8fad047215fc07b84dd000e13d46b78972800f001458f8ae916322c2c30d8006816303fc35292a7016101f628b80910c0a3eb403e40b1852e02c4462890480fb41bc302809105fe03dc03e40ffa07a0b8a07cc2ff0122092c3028fad01ee41e4279807d92e604f435d8d6f035601f406b81b3003103de17f86bb0b66339a058c6bb016103d642b82e481e319b4372407b8df21b5201dd4bf0075005603d801481df19b415c40e58d123d3a036c5e500d903860a5837481b704b428540d986ae002c1ac4093970a024a065c6c11ad9027605f809c81931bcc5c840c5865a18a205ec6dd0d0502ee33d8226817313bc278801e81230bfc35d82ca8027232c2eb85608017004c00580dd06a6137a009c3510026002c06e835304de02e405d83a3133a25e417080c52a5e0e3417294f92342032c056825b266e02dc2bf862b07ae02442e98223127a0a2c06480bc81970d4c1a880b9074603140b040c99de60aac76140bb81720d441a9899d1eb2002c06e835301720d441c691a122860314009827b02c202ea062c21f1e820f9a061ca8d06562b82060c347069208e205cc0dd0016214a026c8f11d250056350837f271e159a005c015018a0d449ab804d0172002c13d8161000602ee07180ba811f05846a04015818a0d449ab804d066e02e4005827b06a60b942bf85d30182080414f839b051608bc118808f1a5a4b4c2ea81c10029030602680b904f615fc17285d3018a0d441a980c101850316005827b034e0d4c3e58113074626744bc82e101ea4782061c04d017209ec2bf82e50ba60d449ab8337001609bc423811f13ea21244f189f71a06083c30f88371d861e2c12b828b03a6073c4f840c192b6194a05ec9f1023e27dc81289ec809b09ec0d383530df22ff4360804d03f60e8c00c8670817739fc0b88e12809b1b0402640198cca006205cc3511e9502561fa822c811f0b942bf85d300263bcc6c78e131b9601445e3897d116e00b4156813101760bc430c89f5267e20dc2fa87d1011501365fe902f1ade319200ac2e50afe174c0098ef31da639fc6c78e1303d20ab400a400b86a60d44005804d0d4a09ec0d380dd0d4e09cc1008953118a06bc27486c50a8a19a49ff8679220e0e4409684be80cf0404123815116f901363528f9b0d022594298849080170d441a991a101ba069c0338353009a0ec4142835104f611dc352809504e6002c0f0818905be1322042c16b05c9020e35483451a0a476a02dc05b1aaa151a040c1290491015625a805480b7016c7484077857a531c5bd405b9e1a324465b8d551b2a05cc02d807705520afc3348351132101de0b9805b005a050c06887cb02260e34723802101ca0d441a78041032202dc03b8ef703e6031409581170ed240341cd858f053d01f635c908680ab0e4c55a404581a2050c975811300420a9c8e980b6802b03a40b787608007000c00980451d49004e001801500b6348c0098dc9018202ec05f8f011b1a3b74783852d046a023424640139a46151c0018d8d018e01f2001c0830a2e004c71e805b1c22039c09380550212042c1548f070002000c24b891a80ab004c71e805b1c22005478187590ec6000c24d8eff1e0e02145a84003802638f402d8e111a26004c71e805b1c22049c07380151e06020c28b80031e020eac783810902160aa400086c901961352001c003002600547818e3d07a23bfc24d8dc900b6384404085571916037c78380830a2e039c0938041011e015477e81a50f6a1ecc3ad87c90212042c1f284d4811f00bc8e786c90191020600a83d51e05000e0018f0680ab0ee40614003802a3c0c00183ab0101000e041801508363bfc2078f01214a015404792d302c23f6c00190de80ab)) (q (ReplayFast.packedGroup 6 0x3da4397424b9ed212d2124cf6927f9091e7b48998848b3da4610423b9ed221ea11ccf6912f908d67b48bc684633da4599422f9ed24faa116cf69284508ae7b488a8844b3da4452421f9ed221ca10ccf69154d08567b48a6884273da452b420d9ed22f4a103cf6915b9080e7b48bf684033da45b941fb9ed228c20fbcf69144907d67b48a0883e33da452641ef9ed2294a0f5cf6910ed07a67b48ab483c73da45bf41e19ed22d620eacf6915c1074e7b48a5a839f3da454541cb9ed22b4a0e2cf6915b107067b48ba2836b3da45e741b39ed22c9a0d8cf69183106be7b48b9a835b3da45f541a59ed22f8a0d0cf6914ed067e7b48b4683373da454c41919ed22d020c6cf6916d5062e7b48aca83133da452340c39ed2030c53c400d8936003207ac767155d036e7b4816101b604b40c5818901e9062e7b48215223e450c7f794ef0666465c005866d0d020cfc63141899ed2036c3088161042a219432641458676468c0a285e306760b041068185828633fc8c8946e828b0cec0e291a3030a050ca0381451849061e7b4850a830b0a2c85a406f94e60724563400d801a499c037418389521bca0c0c05b0e3905de3e584fe82e710cc2ca863882e3050435d869282df185c0cd863882d70cbc17241699fda299a0b1c0a105ca058c26d80011ed22b74001832d223e2a220b1c2e5247a3da456e8adf0c2e17d40b18a671f9a09ec9328a89157e2b44196811f0d5e4f2a0b1cadf1ed22b742fa8fcd16ee2a22050c0a1023e447c54480a1023e0cf456e82e5065a0cec00140a185ca46f456f82a901422aca0aec34702b7055c654415982a64344926414d85e603620a4c5030882530a032c02b00ca0daa035c7030e0a195c32c85c500d60c520a2c3c101be007a09dc2950d16203a09ac5f50359048e9ff91a281a705343708640819f177ca5340c1801600f204ec01f02be2182049c2f505ee007a027c54710dd005600a834f1ea5005617d814900160bb41a782f31f9a000c03e868b024625f400a81e5013e037c17281370182027200acfcd069e000c179800b05f6048c4be861700fa1a2c17688230d523f340278a09069e000c179800b05f6048c4be807d0d160bb400a8093148e182c5c983010afe0d1462b83b92191024e2c987f50562388200acfcd009e28241a7800305e6002c17d812312fa0bb487094ef004e00549ad84630b260c3474a404f9f9a0d3c00182f300160bec091897d00fa1a2c176809301a6079487080cf004e00540274123829204fc04f86250641034e3548fcd05e601f41a7800306560164345800b05da024c0f280cf01a60ee4977804f809e4d6a069c07d0656016462182b10fea4d6c1bf92ee819f185c411409d98ae161c3f940938bea01f434586a901ae0b9409b80c122e100ee06782f305ca06a41a7800b000634b47e6803b27fa024c33490e129de02b40108547083202da049c2f3069e01f47e6800305fe002c0d482fb00762f1c696803d03ca0e6c1768e130566034c20c813f1b1e29042bf897d012630ec30f82711b960b5c3688be10139034e172800b0a8e0584069403b85f60b94283834d0076487c06940cf869e002c0a48fcd00060bcc03e82ff05ca0bb42e9857f0ffe4d5c4be93fd178e04dc9328211068e1a2c067879d0fcd034e05682d7018b098c1bc40af83ea079c76c40a181424a2c08f8add22a620847f8868f018a3f3454440a1823e00040508add0d1e0cbc9628735202e2a940578ad081433cd40b080671d25008e0a4802281330004172406d8c6601b41474089854251d2043c52d2159008e120813b01ae07f417d814501a609b40cf87790046151c0439377079e048c0b48b8a8047008c09d80d701a61de4136834f00164f4491c8422804704ec06b80d30ef20bec136809f0016008c16881af0f5208ec2d18ce11fc5008e0a2834f1ed6002c011800304c6038c2768808804704ec06b80d3033e09b417d809f03fa02247bc92d90b5e04b42f081cb00462e2a044c13b03fa2ff481780d701a6067c05082fb011205142da923d0132156c0b4848a81a7051409d80a105f60d3c0fe800b01a60d3c06b81fd1ed604d2067c263019e09920a2c2fb069e1c2c0a24135800625f409a92f5186d04d64be8c4302e223aa069c0d700e2034c053802102263502050c13b03fa0d3c00581350ca252ac0508203297904d609d81fd0016035c1a7820b04da08640cf87790bb204d42939512828b04ec0fe80d7069e141c0a28b99014d04d606b8b8b026a008c0e594bc828b0d3c00586f70276141c6b280a682770d3c09d8002827f0d3c520949904da501a09dc34f063e04ec17d800b148200ec8dd80e30aa904ee0058137842209142eb8418826b50540ae412b825a1c22091c5e90bbe075420f411b823612347f7914302ee30141038c908237123408cc52b1e5d0426146853e82033fb44a440ff82ae475c07cc70701ef20847f8899681631ac4468407d80fa46f44fb89e90162279c230945d05c902c64f491bd13ee0b9405889e30a6a3da44fa40b1816246f44fb80f90bde27d428580f70cae196c3c7835513e103de2f789f5237a27dc4f49125059e047a058c0f90a0a03dc4f380b113c646f44f489f713ea52d44f786af0ffa0b9207bc0f901ee140c4f240f781f203dc08f89e9237a27dc59a89f501fe015c4f840f793d2) (ReplayFast.packedGroup 6 0x724546405d8bfa1292021cfaf00d5006e00d8101237a03a402e8a5514b2010c19d81190005010e02180e985165324074404380ba46f452a807d008646f402e81d300a201a4172404380ba46f4124807d03a6040452c86870afe499452780430599040619b80e9a37a017424b8515075101760288121092e0174028810f01d2040403e410f80a204c403e82e5068e056c0fd41018676048c93d402b8c22318c88e80a30056043c0ee405d82620404358805100ba15fc1a2861f1f7e20cc3cd91bd00fa181c8ce8327046a005c0f7828b01b200ec1ad413186760532080c05f00a20b940808131042614d451741318d62014402e857f068a187c7df88350f8604c403e863d0c0e005c0f74131a53604c40f78535145904c61fb81890a6a28aa080c6b100a201742bf83450c3e3efc4198101061e01f40a2881a82030b94358805100ba15fc1a2861f1f7e20cc3cd822d05ca083c5f990c1064e01f40a286a680bb014413d81010262499402e81f1297207345f7858706d20b940fd870d05f904c6028810104f603a455f807c82030484028405d83de0174109405988963212028c05100be0404275810100b253e2072d09321de0392080c101140a04c45058617140e1aa40fa85f50d0e0464961413180a204c2080c05100be2d940fa8a070d0e014402f8a0b07f627e42fe89fd216e3f0c490801b202e1f744a44087853224f2028c051237a282a028c051140e07d409a89f9229a208479b80510272281a028c08703ea04d44fc862500a227f44108fc307923fc480b87ed0fce40a400d405183ea04d44fc80870f1a01445004087940a04040438a0682030f6c0fa408783ea04043f386af13fa04d4572808682030404500861700b2445c35b85a113f246cc217801b0d62343c4844101820227f209ac1f513fa04d450283db140e040450086090702262c3f386a30d5e01f4347878e820307d4389868d22421e3c96288210d5e006c79b87e7020202a209ac9fd03ea05b4500868d22424b14410801b1e6e405c3f39029026905b69018135940e1aa409c81352906281209ac8330e6207d43438283064e005c09a829700f904e60fa868713fa4b14a7b8437003504d60fa80170bea01f47ab8801140104c65b2805e8233005c08c40cd8efa42fa00bc0cd0656005c3f3902f18ba08ba066c1f5052a005c0f8868b019a074c932857f28fe20cc3cd8a3b045a0b92066d26503ea07ec2bf8f4703ee1ab42e682e481971a841c08b8702f2122a00bc2a9064e15ac2c6801700ba08bc06682ed05560ab406586f904f604dc2a386f4819715ac154857f01961f2c0fa82e502c20d0c1168de6819b15ac00b805d045e1a2c87c9181039a204c815857f03ea07ec71a82e4802f1a2c2fa80cd002e4602065c87d01960b840fc81ff1c01033619382ed01b1010e2fa86ab0b1a185484881351052209c06687f90f261f0ca17942d0d9a460402181e7073e04e42ce82b7109901760f8813100ba3f340fa41318d161a2403e929b031104a648187cb1a8501762c681eb043e1aa430b86f102520b941a38cdb1f8247c43f9816f02da07cc41a83a1019a04e4464805d052a1e948c9849906c64e0a094c6a90b8a17cc0c4929b00fa0b941a38fc110661e6c11690c082430d1c172411980fa0c9c0a640e9861e20cc19591fd204e3d42070ca23154a08340708ad701d204645ea40e181c2532c13340e981c22d9413340e181c2048458640e1954a083407088211ee216245b88f3723362f5436094690d82145c000872481c308340748b71068603843fd811e81d308340749153023d03a6074820c824304843198aa5041a179c88f821b023e17f487f88211fe2407c5e24121954a2dc40908bd502621444094413182422f5437c820d065a099c0ce85cb043617f486184db0a3e20542178ad682532a945b8812121862f52090c819041904661438bc481d344840e48bc881c308341969121238e2f247ab821a81bf0f4c398825881bb0efc17240c982c62b5a057c32d05c9029e031835c813b2dec14a8b4281232d8c0438b69237a2db40c689f9087629ea043c087000e2d9a043d1bd16da063453d89f9050e2d8a03ad12122be20a49a68c0880a302449bd403d86763f345c081ad14660cb40014029805200840908c32806300c403a8143007a06a427b403d88fa00c406b848301ba1aec6aa80c88063074408c952e804b0afc011400d9a82307c648823301ae4ddc01e8237047a029c0288025023635547488e1d1bb23b1c34180e9017e07b4006803102960e0c23f83bb013e15342b181bf1dee1dfc09893d2806338747958cf507560e8479284091e39003615482af00463bda004c0df1e5e4ffc9bb8e470e3a00340438eb302524ddc6ec8233007a02fc28b809d0a523cac11b8ec7080e00c40f680091e3902767598233007a35549bb80510a2e3c9429f848109061bcc78a8033074a1ee477b82370d8a0b6492980af0345021e06b8143189a029a006d3771bb23a449ff871d1c8e2f6406b8143010e14ac053800b1e4a3cac0108217001a044c78e94c925d6276c0de8077126630dc1db809c81bf136428694c10a76037c90780e1014e009401081130d4a441c1dc8c8f003e0b74104833b13b509766488d550cd101fe657807e84b7008c01d4257a592061a071cf6901c501567b4805484ab))) (q (q (ReplayFast.packedGroup 6 0x1c0c4108ff11e8e2b6c05490171fa62b3c0a780431fda041a021c03b0d86119c148827f05ca0b4c0004033808200cc410804315b600b402280af150d0116016946b02d629ca019c02d224242fc0194043864e00b401a8ff11e6e3f4c054814f061a0c7c5434041807600d401686870d1e1a3456b8a73158e1374182801f22d2327454a8adb06e22c8201dcaa300820b94543802d006a0af4196803a808300b401a8aa3237a2b6c962868f0d1a01ba01dc04325c500e65df801f180d00d601a80391f9a2dea01ccbe5005a2ac440c8a2c806b28b4016803908ce00d45a1868f25062b5c5b286c722a6000455880eb1052209ca1a86bd0c261fe43e1875517be2dec95a943712322f7201cc02d178600ec516911f16f60cb40209283006a2d944168ad708be2f5c08a86ad099a00e441387c7094501065f2803b145a00b488f8b7b10322ac201dcfcd00762d0c5e1802d16f60cac020803910423dc40228b1310160d0c558404596ca2f5c0168b430d1e2b5c1958039104e1f0c7cb858712de0bb426686c10df218c4044923b17be03945ee86a10422102c024893c808300b45a18b7b065602745e1803b15ae1ab43478be527c60d1c558403b968600b49418be51f9a2dec31e8ab0807300b484991c717ba007c5d74033952a007c5634031805a2e3440c8ac6803f00c400f8ff5079e00cc7ab8f55217a081430486a1038600e403c85bd0c56179c11c801b02c2013403b803b0cfa0d2c113826b248e300201dc6790cf6011201ccf5503863fd485e820507021824320837704d6028ca23401f879e00cc7aa90bd040a0e04304911706fa070c00f84f11a8609ac33c846b042e028c14083b5048200e200fc01f06ee0294a2340339eae00c47aa90bd040a0e0430486a107b200ec02386c9015602e400f80cb028611d40199447046e24e40b28239003601dc7268e73087a39c2019c0471eaa42f410280ab0172032c23a86a1006605940b04033808e3d5485e8205015602e406583ef0076007c0868143024a057c0e18f570f960f3c01883810d4200e42f38239003601dc01982270cde1b9a01cc40908224ecc1274033807239bc7268e251cd2327c01983a70082088c5928e60808f42f47aa8205007616f431583cf1eae179c11c804d02c2011a026c66f044e000a023cf57217a3d54102803b0b7a18ac0188ff5079e1a8405585e7003e08e400d81470002032c03b8475008a02ec73b4045996a0bba01dcf57070242f47aa860900f20f04a2382370452044c7c580f3064608e40014037904e4542018cf570062125c7aa90bd07020f6401b84dd0b3615ac698838b188234f201bcf55006219ec3638467217a08141c086a109221f2c48183b7006e0434055801e806f1f2c3638b4a80631b1c1c086a10bda00c401b84bd266900de7aa85ed217a081435086c708ce0bbc1518843008e0e0401b849121b21f2c03c89030b7a0e542b98086806f1b1c7aa90bd0d42119c17782a3108618242cd8155042e3e3a018c46707021a8466f8677220d00b601680311e8e06c2018c1ef006e06942e78347038900b601681b3006206c430f81b5038a1ac41a48fbf10660f4c0f78389034900c60da8b652506080c12a81a508c200c40e2402d836a071401681b1026207840d2815d006f3f340d7402d8262430c7be8b65005900c67b781ee805b00040f740258062011408e8b65028603bc29980d103a20094016866906764b7c2378485004202dc02c82110c6609940e692c7006e032401d8e9300ee01543f580f4807707642be8577078a0a7a01bce9302a601dc125873711f6019a018c003005b0cc42a3804c802b07045c483ff16750046018803b029613740d58073007600c40a581ab01a242b402e8011095e1082008c05d0076005400580312286052c0d580d1006e030400880d7215a0b840168053019e1b1c0ed802900d900b617084971a5e1b0c9a9857925c232ec06a8f0b1c7e363c7098f11024e039c01683ac80bb00ec00a800b0062450c0a581ab01a2137457580d7215a004419384cb032e12ac25484a709b6017c17281ef015a017443280db1422060c4aa8cdf24b625dc1344037a91a42c48178036806300c400d86fb01261a5c047409380761742018c03b0b3200ec2e880310d2e1bec047c17116bd00c60b0803b029606ac06b80310f4100ee29585311e5d005600a853103520d3c5b2825b0076024c27080311f9a023a00ac2ff0ba2029c1a780150296464417d82f300463fbc0f2809f01a246cc06288c5047d029e1a7814b23220bcc0fe8136802b082c1e186e101a6119c05392430b7e40bc350834f00060bcc011807d0a1e08bc00a8234814f082c0a583c302ea027c09f4063a37a0752009c2f9039e45dc8de81d505fe036419384dd04321ac4009866d0cf60a4c07881710b0e0b8403192130429018e0e6917709ba086400381c5237a07540ef81cb10221fdc41a94848027004c09881a0802746f40ea917705fe036426e92c7281a03ec0a0920904321ac419386bb000e181c10a81df03ae04840c580131196029c031801f01a2033a090c54d179a339a08cc2e525b203aa087d24d03d103ae075872680c30154172401d821e136423386b906820e3c286801d00c20a6a087c6b917050076226801c820353fc0f440e98a0605ea035c83f22ae448453c832d159a) (ReplayFast.packedGroup 6 0x49943089315288d00ee2c38597287a53f41c284cb0942146c040851c8073003c00f8ab7002629e4347800515be00e455482d5216e161c54d90bd159a164c03b4039803e003c0158ad50132231a01bc01f001e29e454682950186461c00f800f14f200ac56a801301fa4994535402b9f9a00e4009800f003e2adc53c802b000e030c8a888211ee2209c3e188290ff22a3401b846115521b1c22f8adf00ce1a3c02e82e50b0e00045da85c9256900e6009800f003e2adc53c80c322a220847f88a8d15364fbc1724037801e007c015800715be1aac009854314f21bbc7e68a8d018604ec01b402b8026003c00f8ab70a8629e42fa927310423fc40158adf00721184359924d124e053c1108a8c8073007c0078aa914f200ac00f800f00261a3c2fa8ab715be0b941df82cf151900ae0028013003e003c53c927310521fe430a85f50d1e1aac0b3858d0486132c26680cd070a2aa454d807508ce1b1c0948acc803f18bc08c400f803e004c88f802b14fe00e419391a3008e2a2401d91252352019c22f8a7d0636177c2f582e51aaa003c0c3812b0c8d011e00f80390026447c003835f0fe2011c53e873f0d1a4a6c5414047803e0c9c35381b705e6447c14b8013043a161c9fd90d5150500e6009911f0162037c53e8833202e1f9ca5480490b0e2a0c6518c7c8057004c015803905ca23745308083049a01345594039815e004a015c013015e00ac0038039253e004c38d91d7156500e600f8ca5002600e4557402b803e329400985f500560b94573832d117e23745578111153900ae00f801302c6053434386a9064e17ea00fc01300563f3400f804714fe14bc9328a60809b17d40034047808e007c7e6801300561a3c12292a0808f2abc00fc02b1f9a004c34792c5008e1bfc4108f37202e007c0268a8901c22b442978168809b004c892845f00563f3400f805300261a3c02386ff10423cdc80b8ff11fa64b1417280f511ba00041488a7c80770134009401f80a6004c00f803991ba0b9200fc05300261a3c02386ff10423cdc80b92c514fa1f9ca5483971fce00e42c380490c2e015c2908a8305a200ec048826f135a0f1c05a913305fe0db400f806480a705ac0094049802601242d0804d87b6058a023c0130b82170c0b5803a805700ac0098fcd010900ae00982e51f9a29b446e8a6e8027018c00982070d52018438a807910661e6c0318013040e1aa4185804d008e00ac10a823b14760c4c23d8293064e0684173929b031500ae41983d303d20134800819b008e0c2c41a87c3106e1fe402c86c70026081c93281cb285e07348c481a10d164604176802a808f013418588330f360164363806300a6011c10a823b1476430414981a108ce15d433f8cb4808f20dc3fc804700c5014e41b87f900c6083c10a8047a4ca011c0e581cd1022161c029406180b2018c30f861b042a3fb40e5405980e6053c03180590c3e085480a806080f33f340e7405980b2066c03181010431016610c80630026081c354822b044a0f6403c818b0d121c5441b88350fa21f1c3e18059255a164c1fb85f309a2133c36794cf0be2022ca8e405983d208640098207237a00d40028515093e0e1402c407987b201cc10c80630026081c35491bd1fea42f41c081e90e2a001428a8587106a13343e387c30986401c36980ed022e1d943b693a71e2d01ce10c807310660f4c087407780ce0172039c0630026081c3548073039e405c38a81cb0c3e125410a407380c6004c10386a928da085480b92650395013618580608057073c031883305ca173c144823b064e0ca4108827b034211b4015403580ce00d4026400f830a003a037c0b3001d01b6a65800e800f001c00740678516003a02fcc85001d012e025800e80bb0da4007405999fa003a029d4d1001d0136a73800e8093517c0074047a972003a022c623001d010e2d8800e8083480c0074039a052003a01ac625001d00ce302800e8063180c007402d8886003a014c6350b7d007e3638028801f010c00f8031008220847f88033006a29541c48bd1001e054c8008149177d003e01a8031003e010c02088211fe200b40198a5502a620ac3b78733104e1e4c41487f11356269c5fc819d206640041e584fd09f605f40bf851d0756031c21c8039079a195c330846502661efc668875d0e5a003c08581b90569010e0218fd900860114018802d05f22b5c8eb88211fe200d49268f4714410116018802d00860be456b91d710423fc45b286c1006600d40a984fb08be16443334043a37a00d40198031003e01045ce88211fe23dc44cb4031a37a00b4018832d003e2952018cfcd064e007c5ce807b0471007e0198035005a007c021842927ee1f6c415915322422cdc94d8030808700d40168033003e10ec17c8ad6803f00b400f8a11006a00cc3898fc32336405c2bf8a49008a125422d401f803e290c019802d008601142bf90f7233501161938033006a3d040288161003608e41a38157194217b2021c7131f9a116a019c03316ca2b6c0198035005a010c7fa8149158e3474551404395b600d40168a9500660cdc56b8687235242fc5518829104e119c26c850d296a1b1c3fc87c3097e0b0c5678385071e186ca168489053e161c0e38ac6808300b484991c7007100ee8a880df104220cc7f883250e2900ce01680350066037c419803b0082)) (q (ReplayFast.packedGroup 5 0x338c480801904a1001e0078001025a016a000c015001e0004003800f0046000400886eb1fde450c00b836718e9005e00886b71e7100560018013801e004c016806d000e0002009d1bd064e003c0028013003e00ac03f8015046204b4528880d0dda151c00d4015833a1ec464c8e4f002e172c0714013803a08c4002800f0056005400f800b00460c9c3d880170c2246f4124812f0fde1a14100869708ce1374542803100264cd412b818e80631ae43cf8cab0e3d007600e802d801e007c749402b8056332c0cf402b865e0ca40f1401f800a05440a98055065e2cc200ec00f064e04b40028d410f96060200dc7cb10dd005e048832d0652064200ad1bd001e001400a843b050e4fdc3ed882b22a6006a00ac005001e054c123801702c2005407c9156802b17d4123815312262e2448b8b3b15921ec40ce868f105220ac04880150a3e05643f8876f099610cc21a8b7502fa119c08181051a862e3c09786c9266a473c1b681bb0ac9005e0078161000a054c09780171676003c123800502a62e24658809100621a3c0ce869700822e3c2fc909302b220a44158b750fe21dbc26e817f013600b4a23836d06f615442c3805d150a0c0c0254017801e091c002801701fe006e003811e802f001c002800f048e000407f868f052a058400281532292261c6578e8f012a2f0402183e300bd003e002805100fa0a540078007003a005c347832b003618f407f8a58803728bc00d8a32802f005c00ec00f0089006e1a38260802f07ec00280510d0a074a009c0ab0719003e03e8051003600140078013065618f45648069104215fc7f88f71132e1c845194013800a01440b0822d1d25003e028807d000a003c001832b002e07ec10992830d0a0922007c05100fa006c1938513000a003ca1481d314661c1c07b8ac8801f0a5431e822d062100160078b650009003e00782e50026007c0158a9b00d620847f8801d1552428455b401d8026007c0158a9b115a001428b8497003a52d40cc80a080570014281802b06da2fd2015c2e50056004c00f800500d620a43f88ff5159a1a344ee927f15be03a456a402b806a001200fc005003e003c1ed8012803f0cdc050400f80da001600f800f000a447c546801300562b342fc868d01ba00f2015d29b000b003c00f802b15aa2adc0098a790d1e00e401b8aa9000a42dc5669117153500de0098039000e007c0078a7924e620847b882cf151a50a401b4005800a004c01c8007003e003c53c8ab724e620ac39988211fe2209c3e388290fa200ac56a862b0bea1a5c17f868f115a2aa428a8461216e1fb49268a9b078e171c0b9803b0c72457c215836d084a) (ReplayFast.packedGroup 4 0x7e68003029a0002001c33b066600060b08001000e000c00780050016151c004400b800e356a004c9250f9623fa003c0030002003c003812d001a00240058cd30212120460f4009825a14a42208009062d003600185470017003c003812d0002001400d8c1e800f000c00a8001001e001c3e58005009e136c002866f0cf225c426e84c5083630fa003c015001e136c0018001183e08f40c383e907e2029499a89710a2a18bc05e40038002003c002800308061f2c65c4003802a00040078cb70002003c4a8812d001e136c23e91768003001c0018001001e008c0098005001a39ac73b8daf007e002c0088e7d1cc63a2c0ca825303e602fc71582750f9604f43c48deb00e200bc04b8e84801b001c00080051e1e064c6ed40078002001c6ad8546800f002c0018001001e1e846ad80248007003c02d8013000e004400140078032005c00080070a6e003c12e800d014616e200cc0ad0009005e00287cb0159001e00c80070002003c00280170f961d5a00bc48f02361a8400b808d121d005e7f791430016005c019806e80330004002866b0cf219cc38b913f0ce21d5a00bc029186d001e007802301b2004400280ad001e008c92781768003003c000850d00da0014005852d000e02b495e8021004e04b43e58c37034e06a42958023001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28603 : (runProg 6 (evenMask 217) (s28603,get4 s28603 0) p28603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h95 h96 h103 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R Z4820 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2004 103),Z5855,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2781 117),Z7093,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4056 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R Z4972 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),Z6176,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2944 121),(R (R Z7376 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,Z4398,Z436,Z436⟩,⟨(R u91 Z1429 91),Z5232,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2321 u47 47),Z6474,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3180 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4680,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u106 Z1755 106),(R Z5565 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,Z6788,Z2661,Z2661⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z4872 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2025 103),Z5966,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2833 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4110 u79 79),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5024 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2211 u47 47),(R Z6260 u95 95),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7449 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4488,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1497 u95 95),Z5303,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6566 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z780,Z4704,Z780,Z780⟩,⟨(R u4 Z1827 4),Z5585,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z6902,Z2694,Z2694⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3976 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1124 86),(R Z4889 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2058 103),Z6040,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2885 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4226,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R Z5040 u79 79),Z1328,Z1328⟩,⟨Z2237,(R Z6314 u95 95),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4602,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1544 86),Z5361,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6662 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3359⟩,⟨⟨(R u86 Z895 86),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1863 68),Z5706,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4023 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,(R (R Z4929 u79 79) u109 109),Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7333,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4290,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5056 u79 79),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2273,Z6374,Z2273,Z2273⟩,⟨Z3098,(R (R Z7666 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4644 u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u1 Z1663 1),Z5523,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6719,Z2607,Z2607⟩,Z3418⟩,⟨⟨Z966,(R Z4783 u78 78),Z966,Z966⟩,⟨(R Z1945 u46 46),(R Z5832 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),(R Z7044 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z4824 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2009 103),Z5860,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2785 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4076 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4976 u79 79),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2182 106),Z6206,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2948 57),(R Z7388 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4408,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1439 96),(R Z5277 u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2391 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3205 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨(R Z1788 u39 39),Z5571,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,Z6843,Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1108 86),(R (R Z4876 u78 78) u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2029 103),Z5982,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2843 117),(R Z7184 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R Z4115 u79 79),Z281,Z281⟩,⟨Z1288,(R Z5028 u79 79),Z1288,Z1288⟩,⟨Z2221,(R Z6278 u46 46),Z2221,Z2221⟩,⟨(R u57 Z3000 57),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4498,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1506,Z5309,Z1506,Z1506⟩,⟨Z2485,(R Z6594 u95 95),Z2485,Z2485⟩,⟨(R Z3263 u95 95),(R (R Z7842 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u96 Z804 96),Z4718,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),Z5677,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,(R (R Z6916 u64 64) u128 128),Z2703,Z2703⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1128 86),(R Z4894 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2062 103),Z6054,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2906 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4238,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1336,(R Z5044 u79 79),Z1336,Z1336⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨Z3052,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),Z4610,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1573,Z5400,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6678 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3376⟩,⟨⟨(R u86 Z908 86),(R (R Z4747 u78 78) u79 79),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1879 53),Z5804,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4032 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1179 u95 95),(R Z4935 u79 79),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6134 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2932 121),Z7343,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5201,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u106 Z2279 106),Z6394,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3102,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z653,Z4652,Z653,Z653⟩,⟨(R u65 Z1700 65),Z5529,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6738,Z2611,Z2611⟩,Z3427⟩,⟨⟨(R u4 Z978 4),(R (R Z4791 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1959,(R Z5836 u109 109),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R Z7064 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4845 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2013 103),Z5865,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7136 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4092 u79 79) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R (R Z4994 u79 79) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2186 106),Z6226,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4416,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1470,(R Z5286 u109 109),Z1470,Z1470⟩,⟨(R u103 Z2435 103),Z6514,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3209,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z717,Z4692,Z717,Z717⟩,⟨Z1799,Z5577,Z1799,Z1799⟩,⟨Z2675,(R (R Z6873 u64 64) u128 128),Z2675,Z2675⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1115 86),(R (R Z4881 u78 78) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2046,Z6006,Z2046,Z2046⟩,⟨(R u117 Z2847 117),(R Z7193 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u103 Z311 103),(R Z4120 u79 79),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1305,(R (R Z5032 u79 79) u109 109),Z1305,Z1305⟩,⟨Z2225,Z6286,Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4507,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1527 96),(R Z5332 u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2493,(R (R Z6628 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3331,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z4726,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5685 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,Z6930,Z2709,Z2709⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4002 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R Z4898 u78 78),Z1135,Z1135⟩,⟨Z2067,(R Z6090 u47 47),Z2067,Z2067⟩,⟨(R Z2910 u128 128),Z7299,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4246,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1340,(R Z5048 u79 79),Z1340,Z1340⟩,⟨Z2252,(R Z6340 u47 47),Z2252,Z2252⟩,⟨(R Z3075 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z602,(R Z4622 u109 109),Z602,Z602⟩,⟨(R u96 Z1646 96),Z5405,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2581,(R (R Z6690 u46 46) u47 47),Z2581,Z2581⟩,Z3385⟩,⟨⟨(R Z938 u27 27),(R Z4768 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1903 117),Z5813,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4040 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1189,(R Z4945 u79 79),Z1189,Z1189⟩,⟨(R u106 Z2164 106),(R Z6154 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2936 121),Z7356,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4374,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5206,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2284 106),Z6422,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7696 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z658,Z4660,Z658,Z658⟩,⟨Z1735,Z5556,Z1735,Z1735⟩,⟨Z2635,Z6769,Z2635,Z2635⟩,Z3469⟩,⟨⟨(R u4 Z986 4),(R Z4795 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z5843,Z1968,Z1968⟩,⟨Z2753,Z7072,Z2753,Z2753⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2020 103),Z5871,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2810 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R Z4100 u79 79),Z225,Z225⟩,⟨(R u121 Z1268 121),(R Z5000 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z6236,Z2191,Z2191⟩,⟨(R u121 Z2976 121),(R Z7408 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z515,Z4420,Z515,Z515⟩,⟨Z1479,Z5293,Z1479,Z1479⟩,⟨Z2472,Z6546,Z2472,Z2472⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7817 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z759,Z4698,Z759,Z759⟩,⟨Z1815,Z5581,Z1815,Z1815⟩,⟨Z2681,(R (R Z6883 u64 64) u128 128),Z2681,Z2681⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4885 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2053 u39 39),(R (R Z6026 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2880 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨Z1320,(R Z5036 u79 79),Z1320,Z1320⟩,⟨Z2233,Z6298,Z2233,Z2233⟩,⟨(R u121 Z3028 121),(R (R Z7511 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4594,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 Z1535 86),Z5337,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2502,Z6646,Z2502,Z2502⟩,Z3352⟩,⟨⟨Z866,(R (R Z4735 u78 78) u79 79),Z866,Z866⟩,⟨(R u68 Z1857 68),Z5700,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z6941,Z2715,Z2715⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4015 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1158,(R Z4902 u78 78),Z1158,Z1158⟩,⟨Z2073,(R (R Z6100 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u57 Z2918 57),(R Z7304 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1376 91),(R Z5052 u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2269 106),Z6350,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3088,(R (R Z7632 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z619,(R Z4634 u109 109),Z619,Z619⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5413,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2599,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2599,Z2599⟩,Z3412⟩,⟨⟨Z950,(R (R Z4776 u78 78) u109 109),Z950,Z950⟩,⟨Z1924,(R Z5820 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4044 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4951 u79 79),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2173 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2940 121),Z7360,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4390 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1424 91),Z5228,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6442,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z666,Z4672,Z666,Z666⟩,⟨(R u106 Z1746 106),(R Z5561 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,(R (R Z6778 u64 64) u128 128),Z2649,Z2649⟩,Z3488⟩,⟨⟨(R u68 Z999 68),(R Z4814 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,Z5849,Z1973,Z1973⟩,⟨(R u53 Z2758 53),(R Z7079 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R Z4821 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2005 103),Z5857,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2782 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4060 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R Z4973 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2178 106),Z6178,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2945 121),(R Z7379 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,Z4400,Z440,Z440⟩,⟨(R u91 Z1430 91),Z5233,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2385 106),(R Z6478 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z706,Z4681,Z706,Z706⟩,⟨Z1761,Z5567,Z1761,Z1761⟩,⟨Z2662,(R Z6789 u46 46),Z2662,Z2662⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1103 86),(R Z4873 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2026 103),Z5970,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2834 117),Z7173,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4112 u79 79),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5025 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u47 47),Z6266,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),Z7451,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4489,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1498,Z5305,Z1498,Z1498⟩,⟨Z2481,(R (R Z6568 u64 64) u128 128),Z2481,Z2481⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7838 u46 46),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z783 u32 32),Z4706,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1828 4),Z5586,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2695,(R Z6908 u95 95),Z2695,Z2695⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1125 86),(R Z4890 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2059 103),Z6042,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2891,(R (R Z7287 u46 46) u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z345 4),Z4228,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1331,(R Z5041 u79 79),Z1331,Z1331⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4604,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1567,(R Z5393 u109 109),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3372⟩,⟨⟨(R u86 Z897 86),(R (R Z4744 u78 78) u79 79),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1864 68),(R Z5792 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4024 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1176 u95 95),(R Z4930 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2100 57),Z6118,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2929 57),(R Z7340 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,Z4291,Z384,Z384⟩,⟨(R (R u91 Z1389 91) u95 95),Z5194,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2274,Z6378,Z2274,Z2274⟩,⟨(R Z3099 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4646 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u1 Z1674 1),(R Z5524 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,(R (R Z6730 u64 64) u128 128),Z2608,Z2608⟩,Z3422⟩,⟨⟨Z970,(R Z4785 u78 78),Z970,Z970⟩,⟨Z1952,(R Z5833 u109 109),Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z7053,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R Z4825 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2010 103),Z5861,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7128 u95 95),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4086 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4977 u79 79),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2183 106),Z6210,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2950 57),(R Z7389 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4410,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1447,Z5278,Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6492 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3206 u128 128),(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z711,Z4686,Z711,Z711⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨Z2668,(R Z6844 u46 46),Z2668,Z2668⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1110 86),(R (R Z4877 u78 78) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7185 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z302,(R Z4116 u79 79),Z302,Z302⟩,⟨Z1299,(R (R Z5029 u79 79) u109 109),Z1299,Z1299⟩,⟨Z2222,(R Z6280 u46 46),Z2222,Z2222⟩,⟨(R u57 Z3001 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4502,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,Z5310,Z1507,Z1507⟩,⟨Z2487,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2487,Z2487⟩,⟨Z3319,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4719,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),Z5678,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z6917,Z2704,Z2704⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z4895 u78 78),Z1129,Z1129⟩,⟨(R u103 Z2064 103),Z6074,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2907 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4240,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1337,(R Z5045 u79 79),Z1337,Z1337⟩,⟨Z2242,(R Z6334 u46 46),Z2242,Z2242⟩,⟨Z3072,(R (R Z7566 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4612,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5401,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3380⟩,⟨⟨Z914,(R (R Z4748 u78 78) u79 79),Z914,Z914⟩,⟨(R u53 Z1888 53),Z5809,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4034 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1180 u95 95),(R Z4936 u79 79),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6142,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2933 121),(R Z7350 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4306,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5202,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u106 Z2280 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3103 u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z654,Z4654,Z654,Z654⟩,⟨Z1706,Z5530,Z1706,Z1706⟩,⟨Z2613,(R (R Z6747 u64 64) u128 128),Z2613,Z2613⟩,Z3428⟩,⟨⟨(R u4 Z980 4),(R Z4792 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,(R Z5837 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2750 117),(R Z7065 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4846 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2014 103),Z5866,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2806,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R Z4094 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z4995 u79 79),Z1235,Z1235⟩,⟨(R u106 Z2187 106),(R (R Z6230 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2973 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4417,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,(R Z5288 u109 109),Z1471,Z1471⟩,⟨(R u103 Z2444 103),Z6526,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3211,(R (R Z7807 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z719,Z4694,Z719,Z719⟩,⟨(R u103 Z1802 103),Z5578,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2677,(R (R Z6878 u46 46) u47 47),Z2677,Z2677⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1116 86),(R (R Z4882 u78 78) u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2047,Z6010,Z2047,Z2047⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7197,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4190,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1307,(R (R Z5033 u79 79) u109 109),Z1307,Z1307⟩,⟨Z2228,(R (R Z6290 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4508,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5333,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2495,Z6630,Z2495,Z2495⟩,⟨Z3337,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R Z5686 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2710,(R (R Z6931 u64 64) u128 128),Z2710,Z2710⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4004 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1137,(R Z4899 u78 78),Z1137,Z1137⟩,⟨Z2068,(R Z6092 u47 47),Z2068,Z2068⟩,⟨(R Z2911 u128 128),Z7300,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4248,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1369 91),(R Z5049 u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2264 u42 42),Z6342,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3077 u64 64),(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z603,(R Z4624 u109 109),Z603,Z603⟩,⟨(R u96 Z1649 96),Z5408,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2582,Z2582⟩,Z3386⟩,⟨⟨(R Z941 u27 27),(R Z4770 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1907 117),Z5814,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4041 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1192,(R Z4948 u79 79),Z1192,Z1192⟩,⟨(R u106 Z2166 106),(R Z6156 u46 46),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2937 121),Z7357,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5223,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2285,Z6426,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z660,Z4666,Z660,Z660⟩,⟨(R Z1738 u42 42),Z5557,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2645,Z6774,Z2645,Z2645⟩,Z3470⟩,⟨⟨(R u4 Z987 4),(R Z4796 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,Z5844,Z1970,Z1970⟩,⟨(R u53 Z2754 53),Z7074,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z4869 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2021 103),Z5954,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2817 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R Z4104 u79 79),Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z5001 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4478,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1481,Z5294,Z1481,Z1481⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6556 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7828 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z760,Z4699,Z760,Z760⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨Z2683,Z6886,Z2683,Z2683⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1121 86),(R Z4886 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2055 u39 39),(R (R Z6028 u64 64) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2881 u64 64),(R (R Z7237 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4206,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1322,(R Z5037 u79 79),Z1322,Z1322⟩,⟨Z2234,Z6302,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7513 u95 95),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4596,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5339,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2503 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3353⟩,⟨⟨Z879,(R (R Z4737 u78 78) u79 79),Z879,Z879⟩,⟨(R u68 Z1859 68),Z5702,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,(R Z6942 u46 46),Z2716,Z2716⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4016 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1161,(R Z4903 u78 78),Z1161,Z1161⟩,⟨Z2076,Z6102,Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z7305,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4278,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1377 91),(R Z5053 u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2270 106),Z6354,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3092,(R (R Z7642 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z620,(R Z4636 u109 109),Z620,Z620⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5415,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2601,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2601,Z2601⟩,Z3413⟩,⟨⟨(R u91 Z954 91),(R Z4778 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1925,(R Z5823 u109 109),Z1925,Z1925⟩,⟨(R u117 Z2741 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4046 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4967 u79 79),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2174 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2941 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4392 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5229,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6446 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,Z4674,Z669,Z669⟩,⟨(R u106 Z1749 106),(R Z5562 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2658,Z6781,Z2658,Z2658⟩,Z3489⟩,⟨⟨(R u68 Z1002 68),(R Z4817 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,Z5850,Z1974,Z1974⟩,⟨(R u53 Z2759 53),Z7080,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R Z4822 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2007 103),Z5858,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7117 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4066 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4974 u79 79),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2180 106),Z6182,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,(R Z7385 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z452,Z4402,Z452,Z452⟩,⟨(R u96 Z1433 96),Z5234,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2386 106),(R Z6482 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z707,Z4682,Z707,Z707⟩,⟨Z1765,Z5569,Z1765,Z1765⟩,⟨Z2665,(R (R Z6792 u64 64) u128 128),Z2665,Z2665⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1105 86),(R Z4874 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2027 103),Z5974,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7178,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4113 u79 79),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1279 121),(R Z5026 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6270,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7452 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z546,Z4490,Z546,Z546⟩,⟨(R Z1499 u95 95),Z5307,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2482,(R Z6578 u95 95),Z2482,Z2482⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4714,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),(R Z5672 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,(R Z6913 u46 46),Z2697,Z2697⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1126 86),(R Z4891 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2060 103),Z6044,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2897,(R Z7288 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z346 4),Z4230,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1334,(R Z5042 u79 79),Z1334,Z1334⟩,⟨Z2239,Z6322,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7556 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4606,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R Z5394 u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3373⟩,⟨⟨(R u86 Z901 86),(R (R Z4745 u78 78) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1865,(R Z5793 u109 109),Z1865,Z1865⟩,⟨(R u53 Z2725 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4026 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1177 u95 95),(R Z4933 u79 79),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2102 57),Z6126,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),Z7341,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨(R (R u91 Z1390 91) u95 95),Z5196,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2275,Z6382,Z2275,Z2275⟩,⟨(R Z3100 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4649,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6732,Z2609,Z2609⟩,Z3424⟩,⟨⟨(R u4 Z973 4),(R Z4787 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R Z5834 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z7058,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z4840 u78 78),Z1023,Z1023⟩,⟨(R u103 Z2011 103),Z5863,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2787 117),(R Z7133 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4088 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1224 86),(R Z4978 u79 79),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2184 106),Z6214,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2951 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4412,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1450,Z5282,Z1450,Z1450⟩,⟨(R u103 Z2432 103),Z6506,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3207 u128 128),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z713,Z4688,Z713,Z713⟩,⟨(R Z1790 u39 39),Z5573,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2671,(R (R Z6847 u64 64) u128 128),Z2671,Z2671⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z4879 u78 78) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2041,Z5990,Z2041,Z2041⟩,⟨(R u117 Z2845 117),Z7186,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z303 u39 39),(R Z4117 u79 79),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1300,(R (R Z5030 u79 79) u109 109),Z1300,Z1300⟩,⟨Z2223,(R Z6282 u47 47),Z2223,Z2223⟩,⟨(R u57 Z3002 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4505,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1510,Z5311,Z1510,Z1510⟩,⟨Z2489,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2489,Z2489⟩,⟨Z3321,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5679,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,(R Z6923 u95 95),Z2705,Z2705⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3993 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1131,(R Z4896 u78 78),Z1131,Z1131⟩,⟨(R u103 Z2065 103),Z6078,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2908,Z7297,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),Z4242,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,(R Z5046 u79 79),Z1338,Z1338⟩,⟨Z2248,(R Z6336 u46 46),Z2248,Z2248⟩,⟨(R Z3073 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4614,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1643 96),Z5403,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2560,(R (R Z6686 u64 64) u128 128),Z2560,Z2560⟩,Z3382⟩,⟨⟨Z917,(R (R Z4749 u78 78) u79 79),Z917,Z917⟩,⟨(R u53 Z1891 53),Z5811,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4038 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),(R Z4938 u79 79),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2123 121),Z6146,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z7353 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5203,Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z6402,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3104 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z655,Z4656,Z655,Z655⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2623,Z6749,Z2623,Z2623⟩,Z3443⟩,⟨⟨(R u4 Z982 4),(R Z4793 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1963,Z5838,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z7066,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4847 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2016 103),Z5869,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2807 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4096 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z4998 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2188 106),(R (R Z6232 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2974 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,Z4418,Z493,Z493⟩,⟨Z1472,(R Z5290 u109 109),Z1472,Z1472⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6530 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨Z1805,Z5579,Z1805,Z1805⟩,⟨Z2678,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2678,Z2678⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4883 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2050,(R Z6018 u47 47),Z2050,Z2050⟩,⟨Z2859,(R Z7198 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z323 103),Z4192,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1310,(R (R Z5034 u79 79) u109 109),Z1310,Z1310⟩,⟨Z2230,(R (R Z6292 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z3026 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4510,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1530 96),Z5335,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2498,Z6634,Z2498,Z2498⟩,Z3341⟩,⟨⟨Z859,Z4732,Z859,Z859⟩,⟨(R u68 Z1853 68),Z5690,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,Z6934,Z2713,Z2713⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4013 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1146,(R Z4900 u78 78),Z1146,Z1146⟩,⟨Z2070,Z6094,Z2070,Z2070⟩,⟨(R u57 Z2914 57),Z7302,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4250,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1370 91),(R Z5050 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2266 u42 42),(R (R Z6346 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3078 u64 64),(R Z7628 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z609,(R Z4626 u109 109),Z609,Z609⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5409,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2585,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2585,Z2585⟩,Z3388⟩,⟨⟨(R Z942 u27 27),(R Z4772 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5815,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2738 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4042 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4949 u79 79),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2169 106),(R Z6158 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2938 121),(R Z7358 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4386,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1422 91),Z5226,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2287,Z6430,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7711 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨(R u106 Z1743 106),Z5558,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2646,(R Z6775 u46 46),Z2646,Z2646⟩,Z3471⟩,⟨⟨(R u4 Z989 4),(R Z4797 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,Z5847,Z1971,Z1971⟩,⟨(R u53 Z2755 53),Z7077,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z4870 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2023 103),Z5958,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2819 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4106 u79 79),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1271 121),(R (R Z5021 u79 79) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z6254,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7441 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4482 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1495 u95 95),Z5295,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6558 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z762,Z4700,Z762,Z762⟩,⟨(R u4 Z1822 4),Z5583,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,(R (R Z6900 u64 64) u128 128),Z2690,Z2690⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,⟨(R u86 Z1122 86),(R Z4887 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2056,Z6034,Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R (R Z7256 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4218,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,(R Z5038 u79 79),Z1325,Z1325⟩,⟨Z2235,Z6306,Z2235,Z2235⟩,⟨(R u121 Z3036 121),(R (R Z7521 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4598,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1539 96),Z5354,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2505 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3355⟩,⟨⟨(R Z885 u22 22),(R (R Z4739 u78 78) u79 79),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1860 68),Z5703,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,(R Z6943 u47 47),Z2717,Z2717⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4020 u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1162,(R Z4923 u79 79),Z1162,Z1162⟩,⟨Z2082,Z6106,Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4282 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1381 91),(R Z5054 u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2271 106),Z6358,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3093,(R (R Z7651 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4638 u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5416,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2602,(R (R Z6710 u64 64) u128 128),Z2602,Z2602⟩,Z3415⟩,⟨⟨(R u91 Z958 91),(R Z4781 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,(R Z5824 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2742 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4048 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1212 86),(R Z4970 u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2175 106),Z6172,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2942 121),(R (R Z7367 u47 47) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4394,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5230,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6450,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3158,(R (R Z7747 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z675 u46 46),Z4676,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1750,(R Z5563 u109 109),Z1750,Z1750⟩,⟨Z2659,Z6783,Z2659,Z2659⟩,Z3491⟩,⟨⟨(R u68 Z1004 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z5851,Z1975,Z1975⟩,⟨(R u53 Z2761 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z4823 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2008 103),Z5859,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2784 117),(R Z7119 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4068 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1221 86),(R Z4975 u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2181 106),Z6190,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2947 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,Z4406,Z461,Z461⟩,⟨(R u96 Z1438 96),Z5249,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2388,Z6486,Z2388,Z2388⟩,⟨(R Z3183 u46 46),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z708,Z4683,Z708,Z708⟩,⟨(R Z1787 u39 39),Z5570,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,(R (R Z6828 u64 64) u128 128),Z2666,Z2666⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1107 86),(R Z4875 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2028 103),Z5978,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2836 117),(R Z7179 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4114 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5027 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6274,Z2220,Z2220⟩,⟨Z2999,(R Z7456 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),Z4494,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨Z2484,(R Z6582 u95 95),Z2484,Z2484⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4717,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),Z5676,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2700,(R Z6914 u47 47),Z2700,Z2700⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3985 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1127 86),(R Z4892 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u103 Z2061 103),Z6046,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2904,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),Z4232,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,(R Z5043 u79 79),Z1335,Z1335⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4608,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1569,(R Z5395 u109 109),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3375⟩,⟨⟨(R u86 Z903 86),(R (R Z4746 u78 78) u79 79),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4028 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R Z4934 u79 79),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6130,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2931 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4302,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),(R Z5200 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2278,(R Z6390 u47 47),Z2278,Z2278⟩,⟨(R Z3101 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4650,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1692 65),Z5528,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6733,Z2610,Z2610⟩,Z3425⟩,⟨⟨(R u4 Z976 4),(R Z4790 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1955,(R Z5835 u109 109),Z1955,Z1955⟩,⟨(R u117 Z2748 117),(R Z7059 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z4841 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2012 103),Z5864,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7135,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4090 u79 79) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R Z4993 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2185 106),(R Z6222 u47 47),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2953 57),(R (R Z7392 u46 46) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4414,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1469,Z5283,Z1469,Z1469⟩,⟨Z2433,Z6510,Z2433,Z2433⟩,⟨(R Z3208 u128 128),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z716,Z4690,Z716,Z716⟩,⟨(R u103 Z1796 103),Z5576,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2672,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2672,Z2672⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z4880 u78 78) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2044,Z6002,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7187 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4118 u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1302,(R (R Z5031 u79 79) u109 109),Z1302,Z1302⟩,⟨Z2224,(R Z6284 u47 47),Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7477,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4506,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1519,Z5312,Z1519,Z1519⟩,⟨Z2491,(R (R Z6626 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3327,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z5683 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,(R Z6929 u47 47),Z2706,Z2706⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3996 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1134,(R Z4897 u78 78),Z1134,Z1134⟩,⟨(R u103 Z2066 103),Z6082,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2909 u128 128),(R Z7298 u95 95),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4244,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,(R Z5047 u79 79),Z1339,Z1339⟩,⟨Z2250,(R Z6338 u47 47),Z2250,Z2250⟩,⟨(R Z3074 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z599,Z4618,Z599,Z599⟩,⟨(R u96 Z1644 96),Z5404,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2576,(R (R Z6688 u64 64) u128 128),Z2576,Z2576⟩,Z3384⟩,⟨⟨Z924,(R (R Z4750 u78 78) u79 79),Z924,Z924⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5812,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2735 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4039 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R (R Z4944 u79 79) u109 109),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6150,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7354,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4310,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5205,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2282 106),(R Z6414 u95 95),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7688 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z657,Z4658,Z657,Z657⟩,⟨(R Z1734 u42 42),Z5554,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,Z3456⟩,⟨⟨(R u4 Z984 4),(R Z4794 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,Z5840,Z1965,Z1965⟩,⟨(R u117 Z2752 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4848 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2018 103),Z5870,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2808 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4098 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4999 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7399,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4419,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1473,(R Z5291 u109 109),Z1473,Z1473⟩,⟨Z2454,(R (R Z6532 u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3233 u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,Z4697,Z758,Z758⟩,⟨(R u103 Z1808 103),Z5580,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2679,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2679,Z2679⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1119 86),(R Z4884 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2052 u39 39),Z6022,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2878,(R Z7199 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R Z328 u79 79),Z4198,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1313,(R (R Z5035 u79 79) u109 109),Z1313,Z1313⟩,⟨Z2232,Z6294,Z2232,Z2232⟩,⟨(R u121 Z3027 121),(R (R Z7488 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4590 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 Z1531 86),Z5336,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2501 u128 128),(R Z6642 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3351⟩,⟨⟨Z864,(R (R Z4734 u78 78) u79 79),Z864,Z864⟩,⟨(R u68 Z1854 68),Z5698,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,(R Z6937 u95 95),Z2714,Z2714⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4014 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,(R Z4901 u78 78),Z1151,Z1151⟩,⟨Z2071,(R (R Z6098 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u57 Z2917 57),(R Z7303 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1375 91),(R Z5051 u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2268 u42 42),(R (R Z6348 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z615,(R Z4630 u109 109),Z615,Z615⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5412,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2598,(R Z6702 u47 47),Z2598,Z2598⟩,Z3390⟩,⟨⟨(R u91 Z948 91),(R Z4775 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5819 u109 109),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7032 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4043 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R Z4950 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2171 106),Z6162,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2939 121),(R Z7359 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1423 91),(R Z5227 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2293,(R Z6438 u47 47),Z2293,Z2293⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z664,Z4670,Z664,Z664⟩,⟨Z1744,(R Z5559 u109 109),Z1744,Z1744⟩,⟨Z2648,(R Z6776 u47 47),Z2648,Z2648⟩,Z3472⟩,⟨⟨(R u4 Z990 4),(R Z4798 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,Z5848,Z1972,Z1972⟩,⟨(R u53 Z2756 53),(R Z7078 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z4871 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2024 103),Z5962,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2821 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,(R Z4108 u79 79),Z250,Z250⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5022 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2210 u47 47),Z6256,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2979 121),Z7448,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4486,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1496 u95 95),Z5297,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6562,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3254,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R Z779 u32 32),Z4702,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1825 4),Z5584,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,Z6901,Z2693,Z2693⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3954,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1123 86),(R Z4888 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2057 103),Z6036,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2884 u64 64),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4222 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,(R Z5039 u79 79),Z1326,Z1326⟩,⟨Z2236,Z6310,Z2236,Z2236⟩,⟨(R u121 Z3037 121),(R Z7522 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4600,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5360,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2506 u128 128),Z6654,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3357⟩,⟨⟨(R Z890 u22 22),(R (R Z4742 u78 78) u79 79),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1862 68),Z5704,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,(R (R Z6945 u64 64) u128 128),Z2718,Z2718⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4022 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1165,(R Z4928 u79 79),Z1165,Z1165⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7330,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4286,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1387 91),(R Z5055 u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),(R Z6366 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3094,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4642 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5417,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2605,Z6716,Z2605,Z2605⟩,Z3417⟩,⟨⟨(R u91 Z961 91),(R Z4782 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,(R Z5828 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2743 117),Z7038,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3756⟩⟩,⟨⟨⟨Z175,(R Z4054 u79 79),Z175,Z175⟩,⟨(R u96 Z1213 96),(R (R Z4971 u79 79) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2176 106),Z6174,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2943 121),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5231,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2320 u46 46),Z6470,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7753 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4678,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u106 Z1752 106),(R Z5564 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,Z6785,Z2660,Z2660⟩,Z3493⟩,⟨⟨(R u68 Z1006 68),(R Z4819 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z5854,Z1976,Z1976⟩,⟨(R u117 Z2780 117),(R Z7086 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28603 ok28603)
