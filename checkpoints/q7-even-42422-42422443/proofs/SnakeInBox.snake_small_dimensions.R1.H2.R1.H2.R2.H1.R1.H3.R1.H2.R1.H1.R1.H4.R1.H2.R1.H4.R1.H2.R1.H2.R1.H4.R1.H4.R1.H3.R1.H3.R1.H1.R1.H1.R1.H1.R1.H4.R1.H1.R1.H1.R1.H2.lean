import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 7010609525898806263864) (lf 90117)) (node (lf 8560118009301034123428) (lf 102266258800686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1135032458745266276) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1044912086343876620) (lf 2023669) (lf 2023669))) (node (node (lf 1006739467) (lf 1116987274514333740) (lf 108857960136774) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1117018059967332404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068102) (lf 1022425977131155478) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9187586568371679461560) (lf 6789140490831622602772) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29139004497941) (lf 17046741118) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091634) (lf 8855364999165921312826) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 107598678076771388835266596) (lf 1130506872374657072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 140747555340310) (lf 3244303) (lf 3244303))) (node (node (lf 87971266216078) (lf 13690830876) (lf 87971266216078) (lf 87971266216078)) (node (lf 98530627489893313900199942) (lf 8855365009061525962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 17181925456) (lf 8389533805) (lf 8389533805)) (node (lf 3178821) (lf 1044923081460269088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 3187075) (lf 8560181064089500958776) (lf 1204359)) (node (lf 26941055131685) (lf 9371864819434403758126) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 1022424876948422668) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 747675609643401230) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 1105972) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 16107044918) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384921) (lf 124807858569286) (lf 14564384921) (lf 14564384921)) (node (lf 114852565098911132447113276) (lf 846758099175309332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214797335) (lf 1026933973664432206) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 117661435084876) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243913) (lf 1022435875017654328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178785) (lf 1044931880908816432) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 1080977167783411740) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1117004865827815500) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 5903624713299868942348) (lf 16980484301) (lf 16980484301)) (node (lf 3457359) (lf 891802891542118436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1351813) (lf 119855693643783) (lf 882808887232200764) (lf 1351813)) (node (lf 103915728511117) (lf 9298276001523035996206) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794259) (lf 1022424877082640398) (lf 1794259) (lf 1794259)) (node (lf 8121147479) (lf 882783597659455502) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 119855827861558) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 1117010363385823286) (lf 12550824083) (lf 12550824083)) (node (lf 137453652033690) (lf 1022435873407041568) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304358887615) (lf 1153049057888632852) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416458905) (lf 125353251881060) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 119861129461846) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449384) (lf 103360737542204) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457325) (lf 17181130844) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 1135043453861691420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107521035) (lf 9150611994532729618510) (lf 6107521035) (lf 6107521035)) (node (lf 16175194287) (lf 84671791333388) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 855775194840023078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187975) (lf 131950321729564) (lf 104459779309630) (lf 1187975)) (node (lf 34637904994343) (lf 16643981364) (lf 34637904994343) (lf 34637904994343)) (node (lf 1098997070428668052) (lf 1022421578950361108) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466033208) (lf 828747003764080660) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 792721505079378060) (lf 14362402902) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 93696104730989123407855654) (lf 113262180548666) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17181638816) (lf 1022413883576811558) (lf 17181638816) (lf 17181638816)) (node (lf 3416479) (lf 6936804516513626652694) (lf 3416479) (lf 3416479))) (node (node (lf 33537050976269) (lf 11543085084) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161600707) (lf 138553766936676) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 124807723860036) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424567) (lf 8560118000500578123808) (lf 3424567) (lf 3424567))) (node (node (lf 3288670245) (lf 131952938975276) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 9298239994716249522262) (lf 51132727140421) (lf 51132727140421)) (node (lf 9445818464107210014896) (lf 7010555458514021908492) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3408231) (lf 846773493143404592) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155655) (lf 3391859) (lf 846777891324133432) (lf 155655)) (node (lf 3959808043) (lf 9371783754641110941742) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 9372063007504822370404) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007219) (lf 140746884349964) (lf 2007219) (lf 2007219))) (node (node (lf 13624254603) (lf 11678031918) (lf 127550328897616) (lf 13624254603)) (node (lf 1450033) (lf 1117024657037197364) (lf 1450033) (lf 1450033)) (node (lf 1108004270018969750) (lf 124804636852246) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040507) (lf 7010510426915794632724) (lf 1040507) (lf 1040507))) (node (node (lf 10182836931263069331460) (lf 927853682484691020) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105016045559987) (lf 8412679170193105797178) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003074085041039229092) (lf 96763667775536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 1153049058022850582) (lf 3195157) (lf 3195157))) (node (node (lf 104463940632718) (lf 15301640220) (lf 104463940632718) (lf 104463940632718)) (node (lf 118211393151171) (lf 8043744298613848326220) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 140754334449752) (lf 7315693645) (lf 7315693645)) (node (lf 3293509) (lf 6789194542823244169252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1044936275599687736) (lf 1597579)) (node (lf 33538124849165) (lf 9150512897748741242926) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1044959917515800588) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 792711605917188110) (lf 8389566565) (lf 8389566565))) (node (node (lf 918828891648401540) (lf 119855827861556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961229026328744) (lf 927853678659469366) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777817) (lf 15234973790) (lf 1777817) (lf 1777817)) (node (lf 1153060609606975676) (lf 855765298430066708) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825410069) (lf 1144027563506122757) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 131955086458956) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227497) (lf 124806918553656) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326241) (lf 101165405274168) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 117654589980700) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 8412679181188222074958) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 7231790286609372577804) (lf 7584211047) (lf 7584211047)) (node (lf 3260753) (lf 140748494962724) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 8925904924) (lf 1153030368875036732) (lf 319495)) (node (lf 130304812884133) (lf 442420) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 78071500242958) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 136348368306230) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 119853613269046) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605901) (lf 140752723378208) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 6789122477532624715798) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698111123) (lf 1135032459349426276) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 136353804124246) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052578913616040) (lf 138001326522428) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457327) (lf 747685504442744864) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 918828887084269612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1144027563506319438) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788145326) (lf 6789122472035066576908) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3490139) (lf 140748629180454) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 783720902088310828) (lf 1153049060707205182) (lf 1187973)) (node (lf 25841409253391) (lf 981896874993221684) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232775721043) (lf 124804502618132) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303956300009) (lf 1044919785878257684) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10134659219) (lf 15301910628) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 12483084346) (lf 66524279136309) (lf 66524279136309)) (node (lf 827491) (lf 1022424878693253158) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 7969822184643240591382) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020239958036) (lf 3624304668) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 97926681079912863791333380) (lf 16912449638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 124807857963078) (lf 1941675) (lf 1941675)) (node (lf 3227961) (lf 8560136014899087638560) (lf 3227961) (lf 3227961))) (node (node (lf 7046832169) (lf 9298077842039919706156) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 9372081014206750490710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011597586608) (lf 1153018271025725452) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3539303) (lf 855780691592855600) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 855785090444673080) (lf 286739)) (node (lf 11611234467) (lf 119858445107246) (lf 11611234467) (lf 11611234467)) (node (lf 113813078204559) (lf 1144050653250650214) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 5903633721598635327502) (lf 2023603) (lf 2023603))) (node (node (lf 13624369291) (lf 981880385204600878) (lf 127550328914012) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1080966172666970166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549287205854838808) (lf 124805576867876) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2089211) (lf 7010555462912068419604) (lf 2089211) (lf 2089211))) (node (node (lf 47832447000599) (lf 1026932874287022156) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399583387) (lf 8855419042361449857082) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731273252903) (lf 140752723509296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 87971265740832) (lf 3326229) (lf 3326229))) (node (node (lf 158331889221656) (lf 16912449564) (lf 158331889221656) (lf 158331889221656)) (node (lf 963883583378350214) (lf 981896875798642764) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315497005) (lf 17181925468) (lf 7315497005) (lf 7315497005)) (node (lf 3227975) (lf 828752496758816804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 1153040264211398712) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 8855401021365870575662) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540220432) (lf 1022399588314824718) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712114405) (lf 828740402130911246) (lf 16712114405) (lf 16712114405))) (node (node (lf 9961593089371192508422) (lf 1089590) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1080977167783411766) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 8560172037099036901396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5973155865) (lf 1026938371710943318) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810909) (lf 117661569302606) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751488355205487591464) (lf 855787289937690684) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 103364428529724) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1144034160575987740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 8412697195586731589710) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 8559955859918876213260) (lf 8523735143) (lf 8523735143)) (node (lf 3424599) (lf 8560081975002093977638) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 1089564) (lf 1153040264479834172) (lf 1368199)) (node (lf 8707655931444491223180) (lf 963872580610506804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 124804905730068) (lf 14564352197) (lf 14564352197)) (node (lf 17114800375) (lf 140747018567694) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 1080989262411497526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909938767) (lf 1022420480512458788) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067249) (lf 6789140491931134230550) (lf 17249067249) (lf 17249067249))) (node (node (lf 120409073868947) (lf 131948912361479) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 14630568026) (lf 17114325179) (lf 17114325179)) (node (lf 893003) (lf 1022424880303865918) (lf 893003) (lf 893003)) (node (lf 3309873) (lf 792721500716531744) (lf 3309873) (lf 3309873))) (node (node (lf 92370185240710) (lf 1135001672419295276) (lf 92370185240710) (lf 92370185240710)) (node (lf 14698504387) (lf 9372081009808703979598) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 720652912501719052) (lf 62129454063665) (lf 62129454063665)) (node (lf 3514795) (lf 7010591507102250238000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 11543814188) (lf 107758448410692) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 1117005965339246644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 140754333892628) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641107641) (lf 6936696429023057936404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (node (lf 12416516248) (lf 139650460008506) (lf 12416516248) (lf 12416516248)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 7969840199041750106134) (lf 3293449) (lf 3293449))) (node (node (lf 12819112091) (lf 125351036878876) (lf 12819112091) (lf 12819112091)) (node (lf 15369543875) (lf 139654083887216) (lf 15369543875) (lf 15369543875)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059)) (node (lf 3391803) (lf 882793493264105504) (lf 3391803) (lf 3391803))) (node (node (lf 12416524455) (lf 918829986595897390) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 1117012562409209946) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 828739303424589836) (lf 958515) (lf 958515)) (node (lf 3359083) (lf 891809488611885104) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 882806688208945208) (lf 1138821)) (node (lf 12550791339) (lf 136351119769646) (lf 12550791339) (lf 12550791339)) (node (lf 1071970524325265550) (lf 124804905664524) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 720654011073822734) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 1144009971790233646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524526761) (lf 14362001462) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777879) (lf 103364428587068) (lf 1777879) (lf 1777879)) (node (lf 14020088513050675347548) (lf 828743700665794580) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429659287) (lf 1117004866834595916) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 9298276008120105762874) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 1022421581366280248) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 846773497304154160) (lf 3277079) (lf 3277079))) (node (node (lf 1319065) (lf 963883575726948380) (lf 1319065) (lf 1319065)) (node (lf 5436416071) (lf 8855464088253328293964) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 5903597691702104670220) (lf 16175177901) (lf 16175177901)) (node (lf 3375437) (lf 846766895268331556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 303109) (lf 3441023) (lf 140749837156408) (lf 303109)) (node (lf 103915460059277) (lf 9371927869829187059758) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 1022413881966198798) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 1153024868229808142) (lf 2007269) (lf 2007269))) (node (node (lf 13892706443) (lf 113258757996598) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 981902372551442486) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844770185290) (lf 1022421579755667488) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 14093884496544365527102) (lf 81370169442324) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 1026940570734198874) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198956) (lf 131955220676686) (lf 138551150198956) (lf 138551150198956)) (node (lf 132506789388457) (lf 891816086956720188) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260711) (lf 140750642954308) (lf 3260711) (lf 3260711))) (node (node (lf 125905692598437) (lf 1135032458745249820) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 9298140911126400680014) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 720660612170121228) (lf 8523735087) (lf 8523735087)) (node (lf 3211609) (lf 7231952430489609371686) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598033) (lf 113258757996572) (lf 1044938474623057980) (lf 598033)) (node (lf 1433647) (lf 14630469684) (lf 1433647) (lf 1433647)) (node (lf 16443449493) (lf 1022413882368851988) (lf 16443449493) (lf 16443449493)) (node (lf 2039929) (lf 6789077440436839301140) (lf 2039929) (lf 2039929))) (node (node (lf 11879456911) (lf 13825515598) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 1135043453861691446) (lf 34638441930775) (lf 34638441930775)) (node (lf 1576329145188270158) (lf 124805576261668) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 1157564759124410608) (lf 6936768487716607623190) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 51129505521685) (lf 1135039056419192944) (lf 51129505521685) (lf 51129505521685)) (node (lf 4765294659) (lf 139652607492186) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355)) (node (lf 3473717) (lf 7010591498306157215776) (lf 3473717) (lf 3473717))) (node (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 9298140915524447191126) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 6936714439023520940044) (lf 141303419363505) (lf 141303419363505)) (node (lf 3457381) (lf 7231970450385677025328) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646745) (lf 1026915281966759980) (lf 1153049061109858372) (lf 1646745)) (node (lf 105015240155279) (lf 1117012562409111604) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 1022418280549646358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 720657310548230164) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 16912449541) (lf 14161240211) (lf 14161240211)) (node (lf 136351858360472) (lf 9150503897146556252218) (lf 136351858360472) (lf 136351858360472)) (node (lf 57731139018789) (lf 828759095103651888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 8560145016600784257046) (lf 3260685) (lf 3260685))) (node (node (lf 10403111055) (lf 136347495350300) (lf 10403111055) (lf 10403111055)) (node (lf 1630279) (lf 7896134317226884448332) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 15234465872) (lf 1663147) (lf 1663147)) (node (lf 3522875) (lf 1044923081460154400) (lf 3522875) (lf 3522875))) (node (node (lf 15637749925) (lf 963865983540707374) (lf 15637749925) (lf 15637749925)) (node (lf 1062962225558880396) (lf 9298276025712291807322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 1153024868095590412) (lf 811091) (lf 811091)) (node (lf 3539307) (lf 96763332231216) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 7305757431078695960632) (lf 155653)) (node (lf 1400875) (lf 7600896323561772761134) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 1144039658134224996) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056437) (lf 140746884251660) (lf 2056437) (lf 2056437))) (node (node (lf 9597722763) (lf 1135001673023848492) (lf 140750776664134) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 131948912361524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 972895731106496662) (lf 124804636737558) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854497302006923448) (lf 7231862348601457147924) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 83417800140907063963435012) (lf 17046683655) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751533025091626) (lf 9150512904345811009594) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 134705812644005) (lf 1022424879364341808) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260687) (lf 1044917583902113814) (lf 3260687) (lf 3260687))) (node (node (lf 104464343318678) (lf 13825064988) (lf 104464343318678) (lf 104464343318678)) (node (lf 98531217785703672605851654) (lf 9150512914241415659596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 124809066020952) (lf 7584194637) (lf 7584194637)) (node (lf 3195205) (lf 6789149506826970382372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1153030368606601272) (lf 1335431)) (node (lf 33538393350181) (lf 7896134300734210031662) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 124803965648908) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389599349) (lf 1153012773601722382) (lf 8389599349) (lf 8389599349))) (node (node (lf 774698310208405636) (lf 112159112134708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 16643981366) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043033) (lf 15234973776) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719037) (lf 846758099980615700) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410071) (lf 1026933973798649934) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504349) (lf 119860458373196) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243881) (lf 101161714286648) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211553) (lf 140749300777008) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 1117005965339246620) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1144026463994691660) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 6051198665889813790732) (lf 16980484269) (lf 16980484269)) (node (lf 3178833) (lf 8560181053094384680996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1613957) (lf 94566925828124) (lf 7969885255928744820796) (lf 1613957)) (node (lf 130304812916909) (lf 9372062977818008420398) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 78071970005006) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 882783598598979598) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 125353251864630) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 1135024762163740726) (lf 31339638579237) (lf 31339638579237)) (node (lf 137453651968154) (lf 124805307924512) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153061709118619886) (lf 828747003898298390) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14563942553) (lf 1080989263820882020) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 1080992018976014504) (lf 124807186972732) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522861) (lf 140753058873448) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 9371972923417646891086) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 84671791349772) (lf 17114718415) (lf 17114718415)) (node (lf 3391835) (lf 1153025969352065062) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 136348368306204) (lf 1153040264614051902) (lf 1253511)) (node (lf 26941189316623) (lf 16912449588) (lf 26941189316623) (lf 26941189316623)) (node (lf 134154513055892) (lf 1022424877485293588) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643491687329514818043960) (lf 846761402273595412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 117660227125306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2097312) (lf 846767996055027750) (lf 2097312) (lf 2097312)) (node (lf 3482023) (lf 7010591492808599076886) (lf 3482023) (lf 3482023))) (node (node (lf 51129237020685) (lf 1080958476085461020) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161633475) (lf 139653278580836) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 1044959921273897028) (lf 1958125) (lf 1958125)) (node (lf 3522871) (lf 1153022670414479392) (lf 3522871) (lf 3522871))) (node (node (lf 3825541157) (lf 136350985551916) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 9372026971011221946454) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 792710505600253964) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3424615) (lf 846773493277622320) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 8560136028093227171896) (lf 155659)) (node (lf 3959775267) (lf 112161863598126) (lf 3959775267) (lf 3959775267)) (node (lf 52232104501263) (lf 1135039055815114854) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 1153049057351761932) (lf 2056439) (lf 2056439))) (node (node (lf 10403045515) (lf 11677319175) (lf 17180622928) (lf 10403045515)) (node (lf 62125695688749) (lf 1135039055815114804) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108003719927611542) (lf 1044959918186889238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 8560036929110215540756) (lf 1007707) (lf 1007707))) (node (node (lf 10268876947) (lf 963882479369502796) (lf 10268876947) (lf 10268876947)) (node (lf 105016045559963) (lf 8855401027962940342330) (lf 105016045559963) (lf 105016045559963)) (node (lf 8707908163813707907236) (lf 124806381666352) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 792721505682587680) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 835612) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8855401037858544992332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 15234482268) (lf 7315693613) (lf 7315693613)) (node (lf 3342661) (lf 6936768495413189017636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3441021) (lf 140749837041720) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 9298086850338686091310) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540220488) (lf 140752723214348) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8389566517) (lf 1153018271159943182) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 125353251864628) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328720) (lf 981896874993221686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711884953) (lf 127558583795816) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606910140) (lf 8560145015501272629268) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893717) (lf 1144027563506122759) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 136353133035596) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642313) (lf 1044959920468590648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 101165405290552) (lf 3178789) (lf 3178789))) (node (node (lf 55528894308389) (lf 1144031961552699420) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 963883576800755790) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 666609716033650700) (lf 8523751535) (lf 8523751535)) (node (lf 3293521) (lf 6789194543922755797030) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 3489890311) (lf 1044938474622943292) (lf 581639)) (node (lf 130304812884109) (lf 117653515976756) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 140752723230734) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1044913185855504398) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 138547391594550) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1080983764853276726) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398229021) (lf 140754333990944) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249067261) (lf 720658409120333846) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627467) (lf 1144039658604183652) (lf 12550627467) (lf 12550627467)) (node (lf 1432213954964701238) (lf 138552827412566) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 909421) (lf 1044938474623098940) (lf 909421) (lf 909421)) (node (lf 3211569) (lf 6936768493214165762080) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120682653817520134) (lf 927836086473228332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 9298239990318203011150) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 6936696424625011425292) (lf 1974385) (lf 1974385)) (node (lf 3539291) (lf 140748629196838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 94566925893676) (lf 891820483728162884) (lf 1253509)) (node (lf 34637770711055) (lf 981897974504865844) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587207) (lf 124804502634516) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 140747824332820) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 835589) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 131953878499386) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 828744801116946454) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020239958028) (lf 102258474123292) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953940559313576148996) (lf 17046683750) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115)) (node (lf 3277113) (lf 1153024869437767712) (lf 3277113) (lf 3277113))) (node (node (lf 7046897705) (lf 9298276000423524368428) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 8855464095949909688410) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974965) (lf 7010591487311040937996) (lf 974965) (lf 974965)) (node (lf 3178857) (lf 855780692398161968) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 855785090578890808) (lf 548883)) (node (lf 12550774955) (lf 125356003328046) (lf 12550774955) (lf 12550774955)) (node (lf 131405532684431) (lf 9372081032898448162936) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 7305586271203111387150) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 17180639324) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1116994970222805046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900403601495359512) (lf 124805711085606) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056411) (lf 792714904586289172) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 112159246565452) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276699) (lf 9298140900131284402234) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798918) (lf 846777891659677752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 87971265757216) (lf 3162391) (lf 3162391))) (node (node (lf 158331889221648) (lf 17046683676) (lf 158331889221648) (lf 158331889221648)) (node (lf 963883583311200390) (lf 8855419052257054507084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 127558583386206) (lf 16175177957) (lf 16175177957)) (node (lf 3260743) (lf 828752497698340900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3359103) (lf 101161378742328) (lf 1089541)) (node (lf 103915728511147) (lf 9150548926545760272430) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716465226540187664) (lf 124804905680910) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040053) (lf 828740403070435342) (lf 2040053) (lf 2040053))) (node (node (lf 9961593105863934074886) (lf 1105974) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3691421747) (lf 1117005965339246646) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189267) (lf 1022418281220735008) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544902529118) (lf 8560181044298291658772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 1080981567239487574) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 119860592590926) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751488355205353373736) (lf 1022421581634715708) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 103364428546108) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 125351171489820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 981897975310270542) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 5903633720499123699724) (lf 7449927759) (lf 7449927759)) (node (lf 3473751) (lf 1153018272770555942) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1630343) (lf 1105948) (lf 103360401997884) (lf 1630343)) (node (lf 8707709976289488486540) (lf 13690830900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352149) (lf 1022405086275698708) (lf 14564352149) (lf 14564352149)) (node (lf 16712130775) (lf 140747018584078) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 13690830853) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 138546787434550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825364451415) (lf 1022421580024102948) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249050873) (lf 6936714444521079078934) (lf 17249050873) (lf 17249050873))) (node (node (lf 981886983751221386) (lf 136348368306278) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325167) (lf 131956025983066) (lf 17114325167) (lf 17114325167)) (node (lf 892971) (lf 124807321092158) (lf 892971) (lf 892971)) (node (lf 3375413) (lf 792721501521838112) (lf 3375413) (lf 3375413))) (node (node (lf 95668787273862) (lf 102266124582956) (lf 95668787273862) (lf 95668787273862)) (node (lf 14698504331) (lf 8412697199984778100822) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 8560009903114404757516) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375461) (lf 828759094633889840) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384593) (lf 918828890909671468) (lf 1044942872669454404) (lf 1384593)) (node (lf 97318524510351) (lf 1135020364117164084) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 124804905746454) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 7305631310497920057364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 16107044871) (lf 12013723795) (lf 12013723795)) (node (lf 16644513960) (lf 7600977394952135344186) (lf 16644513960) (lf 16644513960)) (node (lf 1859779) (lf 124805710577702) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 846759199626461206) (lf 3326217) (lf 3326217))) (node (node (lf 10805764239) (lf 6845530140) (lf 10805764239) (lf 10805764239)) (node (lf 15369576645) (lf 138555109113976) (lf 15369576645) (lf 15369576645)) (node (lf 1859787) (lf 140752723689542) (lf 1859787) (lf 1859787)) (node (lf 3440955) (lf 8560172043696106668064) (lf 3440955) (lf 3440955))) (node (node (lf 15637749927) (lf 981880382318608430) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1135026961187127386) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 1153022669072302092) (lf 974947) (lf 974947)) (node (lf 3391851) (lf 1153030368069730352) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 891813886658396216) (lf 1204357)) (node (lf 12550758563) (lf 138550143057966) (lf 12550758563) (lf 12550758563)) (node (lf 130855776895118) (lf 1022405085738827788) (lf 130855776895118) (lf 130855776895118)) (node (lf 1859763) (lf 8560009904213916385294) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 8925921332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524526737) (lf 14630469686) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711885015) (lf 124807187480636) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 828743701471100948) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642899) (lf 1135019265209892940) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 9372062984415078187066) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454243941) (lf 1022424879901212728) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326231) (lf 855780696558911536) (lf 3326231) (lf 3326231))) (node (node (lf 1319057) (lf 981897974504865820) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 9150611993433217990732) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 639588118269378572) (lf 16980484325) (lf 16980484325)) (node (lf 3457357) (lf 1153024869706203172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 3473791) (lf 1153049060304551992) (lf 565253)) (node (lf 103915728511141) (lf 1080959575597563950) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 1022418280012775438) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 855762000700489742) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 117656670355510) (lf 13892968591) (lf 13892968591)) (node (lf 3959840803) (lf 1026938369496236086) (lf 3959840803) (lf 3959840803)) (node (lf 12765696388745191374922) (lf 1022424878290599968) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 115457101795695841518534718) (lf 1044916484390486036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780629) (lf 1080983766262743130) (lf 10805780629) (lf 10805780629)) (node (lf 16912982202) (lf 136353267253326) (lf 16912982202) (lf 16912982202)) (node (lf 136905372803273) (lf 103360737443900) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309863) (lf 17181130832) (lf 3309863) (lf 3309863))) (node (node (lf 774711505958748292) (lf 131948912361500) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107537483) (lf 9371927887421373104206) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 792718206208180236) (lf 7449731119) (lf 7449731119)) (node (lf 3227993) (lf 8560118003799113007142) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598041) (lf 117656670355484) (lf 140750105591868) (lf 598041)) (node (lf 26941189349415) (lf 15301640244) (lf 26941189349415) (lf 26941189349415)) (node (lf 134154915823812) (lf 1022418280415428628) (lf 134154915823812) (lf 134154915823812)) (node (lf 66527500640313) (lf 8559964871516177481748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715085) (lf 14362001413) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 1144050653250650166) (lf 31339772698647) (lf 31339772698647)) (node (lf 17248755873) (lf 124805576359972) (lf 17248755873) (lf 17248755873)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477261) (lf 1135043454465704056) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 15301656676) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 124807723745348) (lf 811083) (lf 811083)) (node (lf 3506485) (lf 828750297735561248) (lf 3506485) (lf 3506485))) (node (node (lf 3288670247) (lf 119858310889516) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 9371927891819419615318) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419347121) (lf 738667310071709708) (lf 141303419347121) (lf 141303419347121)) (node (lf 3506533) (lf 7305757426680649449520) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646761) (lf 94566926303276) (lf 108857825820742) (lf 1646761)) (node (lf 105015105904783) (lf 1135026961187029044) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038389123694614) (lf 846759199962005526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360920) (lf 8560009907512451268628) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7748434236364146507923) (lf 16912523388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858360472) (lf 9371864826031473524794) (lf 136351858360472) (lf 136351858360472)) (node (lf 107598678076773038304280644) (lf 1022418282294476848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 1153025968278323222) (lf 3326221) (lf 3326221))) (node (node (lf 12819062935) (lf 12482723868) (lf 12819062935) (lf 12819062935)) (node (lf 56630151028807) (lf 8043708269816829296716) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023323630321834) (lf 15234482256) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3162431) (lf 87967239208992) (lf 3162431) (lf 3162431))) (node (node (lf 12416589993) (lf 981880382318624814) (lf 12416589993) (lf 12416589993)) (node (lf 129756131049612) (lf 9372063002007264231514) (lf 129756131049612) (lf 129756131049612)) (node (lf 811059) (lf 882782498953134092) (lf 811059) (lf 811059)) (node (lf 3285391) (lf 1044931877553274928) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 846777890384609336) (lf 548869)) (node (lf 3154485291) (lf 8855274920576303972398) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 9372026978707803340900) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 76972122931212) (lf 2007267) (lf 2007267))) (node (node (lf 10403029131) (lf 95666437521454) (lf 140750776680518) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 136347495743540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068054) (lf 1022435872735952918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854496202495295672) (lf 738671708118220820) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10182728842672787832836) (lf 17046757502) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104750433446281258) (lf 9298086856935755857978) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 128108474179749) (lf 1022425978875985968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326223) (lf 140747555438614) (lf 3326223) (lf 3326223))) (node (node (lf 104464343318670) (lf 14362001436) (lf 104464343318670) (lf 104464343318670)) (node (lf 98531217821732469624815622) (lf 9298086866831360507980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 124809066037336) (lf 7584194605) (lf 7584194605)) (node (lf 3227973) (lf 7010510435711887654948) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3375485) (lf 101161244426296) (lf 1204363)) (node (lf 26941055082509) (lf 8043708253324154880046) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434513) (lf 1022435872064864268) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 6936768483318561112078) (lf 8121131109) (lf 8121131109))) (node (node (lf 918813498284261508) (lf 113258757996596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833297) (lf 16912449590) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777865) (lf 124809066528856) (lf 1777865) (lf 1777865)) (node (lf 141304224653501) (lf 8560136008302017871892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893719) (lf 1080977169192976462) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 125358016593996) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 124806918537272) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244321) (lf 846777895350665272) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1144027563506122780) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 9298276018015710412876) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 6789068428839538032652) (lf 15906480301) (lf 15906480301)) (node (lf 3211601) (lf 1044925280483409956) (lf 3211601) (lf 3211601)))) (node (node (node (lf 122887) (lf 95666437472284) (lf 891816086486958140) (lf 122887)) (node (lf 130304007577741) (lf 9372080992216517935150) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 124804099866638) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 891790797719519246) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 8926314550) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834789) (lf 1144031961552699446) (lf 33538661834789) (lf 33538661834789)) (node (lf 1126020317460381850) (lf 124805307940896) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118619838) (lf 1044919786012475414) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14564139161) (lf 1080989262411497479) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 14362132566) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117020815994978472) (lf 103360737558588) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359023) (lf 8560027928508030550048) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 8855220876281263800364) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1080977167783608398) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 140747824267276) (lf 17114718383) (lf 17114718383)) (node (lf 3440987) (lf 891803991053746214) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 136348502523932) (lf 1044939574134669374) (lf 1384583)) (node (lf 61026184060967) (lf 17046683700) (lf 61026184060967) (lf 61026184060967)) (node (lf 134154915709076) (lf 1022425976996937748) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543862660726840) (lf 84672328204308) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 119859250413626) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17181638816) (lf 1022420480646676518) (lf 17181638816) (lf 17181638816)) (node (lf 3514795) (lf 7305739397988488773654) (lf 3514795) (lf 3514795))) (node (node (lf 51131384569877) (lf 11677319196) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 16107044966) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 140752723673156) (lf 1941731) (lf 1941731)) (node (lf 3178809) (lf 846764696245076000) (lf 3178809) (lf 3178809))) (node (node (lf 7046766629) (lf 138550008840236) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 9298276023513268551766) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153054011731837104) (lf 792710506405560332) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3457383) (lf 8560136023695180660784) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3473779) (lf 1153024871048380472) (lf 286731)) (node (lf 3959775243) (lf 113261375242286) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 1144046255204073574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 11476787339) (lf 918829990421299246) (lf 17180639312) (lf 11476787339)) (node (lf 62125695688745) (lf 1144046255204073524) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 140754333909014) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 6789194534027151147028) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 981896877879017548) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648939) (lf 9150548933142830039098) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003056068993060733092) (lf 124806381682736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 828750302701617184) (lf 3277077) (lf 3277077))) (node (node (lf 1297054836503805968) (lf 16107044892) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 927851487757353094) (lf 9150548943038434689100) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389501005) (lf 127558583386204) (lf 8389501005) (lf 8389501005)) (node (lf 3162439) (lf 7231916400593078714404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3473789) (lf 972878680756518968) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 9371873826633658515502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396576851988690042896) (lf 140754333827084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 7010591488410552565774) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863553039) (lf 136348368306228) (lf 43433863553039) (lf 43433863553039)) (node (lf 1080961229026295952) (lf 1144026463994478646) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711885001) (lf 1022407286104293408) (lf 16711885001) (lf 16711885001)) (node (lf 1139548161054703804) (lf 882786896194338836) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825475609) (lf 1144027564110495822) (lf 3825475609) (lf 3825475609)) (node (lf 33538661785629) (lf 138552156323916) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642281) (lf 140752723574840) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 140749837647928) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 119853613269020) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 9150548944137946316878) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 666609716838957068) (lf 7584211023) (lf 7584211023)) (node (lf 3342673) (lf 6936768496512700645414) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1171591) (lf 9060122652) (lf 140750105477180) (lf 1171591)) (node (lf 6936768500368374268044) (lf 12482723892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 140754333843470) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 140747018469390) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 139647037456438) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 1135026961187029046) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 1022418281489170468) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358969585) (lf 720658409925640214) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14698111115) (lf 1144039658738401380) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 139652339056726) (lf 12819325103) (lf 12819325103)) (node (lf 893027) (lf 140750105632828) (lf 893027) (lf 893027)) (node (lf 3244337) (lf 7010555469509138186272) (lf 3244337) (lf 3244337))) (node (node (lf 783718705347707014) (lf 981879282806980652) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698537163) (lf 9298276019115222040654) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 720652911562194956) (lf 62129856716849) (lf 62129856716849)) (node (lf 3211615) (lf 1153049059096592422) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1384581) (lf 94566925910060) (lf 891820484667686980) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 113256543404084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 1044959918052671508) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 6493974571253223391252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 1089638) (lf 12013707411) (lf 12013707411)) (node (lf 94300641405253634983526424) (lf 136351925076026) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 811075) (lf 91266109538342) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 1153022669743390742) (lf 3227913) (lf 3227913))) (node (node (lf 10805797015) (lf 426012) (lf 10805797015) (lf 10805797015)) (node (lf 11953940561512800755716) (lf 136355548954736) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056431) (lf 124807858061382) (lf 2056431) (lf 2056431)) (node (lf 3309881) (lf 855771895499833376) (lf 3309881) (lf 3309881))) (node (node (lf 11342766245) (lf 95661135921198) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 9150612001129799385178) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958563) (lf 7231952416195958210572) (lf 958563) (lf 958563)) (node (lf 3309929) (lf 1153025970023153712) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 1153025970560024632) (lf 548899)) (node (lf 11611234443) (lf 11677777966) (lf 11611234443) (lf 11611234443)) (node (lf 130855776895174) (lf 124807724097604) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056403) (lf 6493974567954688507918) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 1080959577006932014) (lf 140753058463836) (lf 42333143965709)) (node (lf 11216124826914795094032) (lf 13690830902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601495359512) (lf 124806382174256) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 8560081965106489327636) (lf 2056379) (lf 2056379))) (node (node (lf 10256777027746147745798) (lf 1080976069681348684) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 9371927876426256826426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798886) (lf 1022420481854636088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 1044923084815794208) (lf 3211543) (lf 3211543))) (node (node (lf 158331889188880) (lf 927853678659469340) (lf 158331889188880) (lf 158331889188880)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 17181925470) (lf 16980517101) (lf 16980517101)) (node (lf 3293511) (lf 8560118002699601379364) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106501) (lf 3383707) (lf 140749837140024) (lf 106501)) (node (lf 97318390292621) (lf 9298122879135705120814) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226405969936) (lf 1022405085873045518) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549861) (lf 1153022669206519822) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745239183) (lf 112159112134710) (lf 11745239183) (lf 11745239183)) (node (lf 3959857203) (lf 1135020364117164086) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 846764697520144416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529086) (lf 1044916484390387732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 1117010364258517078) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021037) (lf 125358150811726) (lf 139100906021037) (lf 139100906021037)) (node (lf 136905372803301) (lf 882808887701962812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 140750106083388) (lf 3162407) (lf 3162407))) (node (node (lf 95119098552483) (lf 1080989262411497500) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638143177) (lf 8855419053356566134862) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 6124994649384040972300) (lf 7449927727) (lf 7449927727)) (node (lf 3490135) (lf 6936804525309719674918) (lf 3490135) (lf 3490135)))) (node (node (node (lf 204817) (lf 112159112134684) (lf 1044938474623041596) (lf 204817)) (node (lf 8707709974640019669132) (lf 13825065012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443449541) (lf 1022407285298987028) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 1153049057485979662) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 13691297868) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 1135039055815114806) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825364451407) (lf 1022424878559035428) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050865) (lf 7231871356900223533078) (lf 17249050865) (lf 17249050865))) (node (node (lf 18143888187405) (lf 138547391594598) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 136354072559706) (lf 139650796044462) (lf 139650796044462)) (node (lf 909411) (lf 124807321190462) (lf 909411) (lf 909411)) (node (lf 3391797) (lf 8560081971703559094304) (lf 3391797) (lf 3391797))) (node (node (lf 95668720124038) (lf 112161729380396) (lf 95668720124038) (lf 95668720124038)) (node (lf 8043708269824413548682) (lf 8855419057754612645974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992432) (lf 6493992581253686394892) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3391845) (lf 828759094768107568) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646737) (lf 963864887183458348) (lf 140750642348100) (lf 1646737)) (node (lf 105015240155303) (lf 1135024762163740724) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232641372183) (lf 1022405086409916438) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185273) (lf 720657309608706068) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 16643981317) (lf 14161207443) (lf 14161207443)) (node (lf 16644513944) (lf 7896125300132025040954) (lf 16644513944) (lf 16644513944)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 1153024868766679062) (lf 3195149) (lf 3195149))) (node (node (lf 12819112087) (lf 442396) (lf 12819112087) (lf 12819112087)) (node (lf 15369609413) (lf 139654620758136) (lf 15369609413) (lf 15369609413)) (node (lf 1859755) (lf 140754334302278) (lf 1859755) (lf 1859755)) (node (lf 3473723) (lf 891800692518862880) (lf 3473723) (lf 3473723))) (node (node (lf 11879653541) (lf 1026916379263402030) (lf 11879653541) (lf 11879653541)) (node (lf 129756131049668) (lf 1144034160576086106) (lf 129756131049668) (lf 129756131049668)) (node (lf 974931) (lf 846753701934104588) (lf 974931) (lf 974931)) (node (lf 3441003) (lf 96763332132912) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 7969885253729721565240) (lf 1335429)) (node (lf 12550758539) (lf 139649654702126) (lf 12550758539) (lf 12550758539)) (node (lf 130855776862350) (lf 1022418279878557708) (lf 130855776862350) (lf 130855776862350)) (node (lf 1728691) (lf 7305658328797149446158) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136398098436) (lf 425989) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030849709) (lf 15301640246) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384969) (lf 124807321698366) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675216444) (lf 8560117993903508357140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 9372080998813587701818) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755045) (lf 1022425979412856888) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391773) (lf 96767358763056) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 1026933971449659420) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 9298185946023162839116) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 5534689831825006821388) (lf 15906676941) (lf 15906676941)) (node (lf 3490125) (lf 1153025969217847332) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155205) (lf 3506559) (lf 855787289602146364) (lf 1155205)) (node (lf 97318390243469) (lf 1135002771931316270) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 846754801915494414) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 1153025967741452302) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842263877932630150) (lf 117656804573238) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 117654589980726) (lf 3959840787) (lf 3959840787)) (node (lf 12765696389844703002698) (lf 1022425977802244128) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358953199) (lf 140747421220884) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416393365) (lf 1117012563281772634) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198956) (lf 138552290541646) (lf 138551150198956) (lf 138551150198956)) (node (lf 136905372803241) (lf 124807186874428) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375405) (lf 10335535196) (lf 3375405) (lf 3375405))) (node (node (lf 8412490009117514285188) (lf 136347495743516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 1026933971584057422) (lf 6107553867) (lf 6107553867)) (node (lf 17114734831) (lf 828747003227209740) (lf 17114734831) (lf 17114734831)) (node (lf 3277145) (lf 1153022670817132582) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 119855693643804) (lf 1153049060572987452) (lf 79791760605869320014184452)) (node (lf 34637904994347) (lf 835636) (lf 34637904994347) (lf 34637904994347)) (node (lf 118761350267028) (lf 846758100450377748) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496543863466164312) (lf 720660612706992148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 14362386518) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 1144052852273938486) (lf 34638307680279) (lf 34638307680279)) (node (lf 2097368) (lf 124805576376356) (lf 2097368) (lf 2097368)) (node (lf 3195139) (lf 8560081966206000955414) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521677) (lf 1135043454599921784) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 1022435875822960708) (lf 811051) (lf 811051)) (node (lf 3522869) (lf 828750298540867616) (lf 3522869) (lf 3522869))) (node (node (lf 3825541159) (lf 125355869110316) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 1080981565830119510) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 1153011673955860492) (lf 141303419314353) (lf 141303419314353)) (node (lf 3539301) (lf 846773492338098224) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7379454317793767374980) (lf 1080958477495304236) (lf 1044943972181082182) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 125351171489844) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415303) (lf 1022420479572934678) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360888) (lf 1153009475469443092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7896134307331279798330) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 846773493613166640) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 8560181045397803286550) (lf 3162383) (lf 3162383))) (node (node (lf 12819062927) (lf 927843783054671900) (lf 12819062927) (lf 12819062927)) (node (lf 56630687899719) (lf 8412643151291691417676) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 127558583386192) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 1044923081460252704) (lf 3350935) (lf 3350935))) (node (node (lf 15637815465) (lf 1116988373153005614) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 9372081016405773746266) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 8560172032700990390284) (lf 679987) (lf 679987)) (node (lf 3375473) (lf 140749300269104) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 846777891189915704) (lf 90119)) (node (lf 3959791659) (lf 9150422825756193669166) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 9298276031209849946212) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 1044912086343974924) (lf 2007251) (lf 2007251))) (node (node (lf 11476770955) (lf 11677319173) (lf 1153049061244076102) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 138546787434548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 124804636835862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 8560027921910960783380) (lf 1024123) (lf 1024123))) (node (node (lf 10182836929063844724740) (lf 927853682350473292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957909034) (lf 9371873833230728282170) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074085041039229124) (lf 124806381568048) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 1044917583902130198) (lf 3178773) (lf 3178773))) (node (node (lf 104464343285902) (lf 14630469660) (lf 104464343285902) (lf 104464343285902)) (node (lf 118211393167559) (lf 9371873843126332932172) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 1044959922616074328) (lf 8389501029) (lf 8389501029)) (node (lf 3260741) (lf 1153012775078117412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3391869) (lf 101161378644024) (lf 1335435)) (node (lf 33538393350157) (lf 927837187595681838) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418185) (lf 124803965747212) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131061) (lf 792711605111881742) (lf 8121131061) (lf 8121131061))) (node (node (lf 918828891447050372) (lf 117656670355508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 797232803100295312) (lf 17046683702) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 2040025) (lf 15234973788) (lf 2040025) (lf 2040025)) (node (lf 1153060609606975724) (lf 1153024868632461332) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214797333) (lf 1117005966212005966) (lf 2214797333) (lf 2214797333)) (node (lf 33539064438813) (lf 13691043916) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454227529) (lf 101161714303032) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277089) (lf 972878684917268536) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 981902372551442460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 8043744299713359953998) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 6936642381429482881036) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 140748494864420) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 95666571690012) (lf 891816086621175868) (lf 188423)) (node (lf 103915460010125) (lf 102258474139700) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 124804099964942) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 1153030365788028942) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 9060532278) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1026940568519524406) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126020317460381850) (lf 1044959918857977888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118554302) (lf 6493974572352735019030) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12550627475) (lf 1117018060839911524) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 131955757547606) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117024664621220008) (lf 124807186989116) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3408175) (lf 6494001599448057430048) (lf 3408175) (lf 3408175))) (node (node (lf 88858040197222780681601030) (lf 11543150636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 1117005965339443278) (lf 14698520779) (lf 14698520779)) (node (lf 16040714415) (lf 6493974566855176880140) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 140748629082150) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 138547391594524) (lf 140750239809598) (lf 1646727)) (node (lf 34637904994319) (lf 927853678659469364) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 124804502519828) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 84672328220692) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5570207763) (lf 15301640197) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 125356808634426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17181638816) (lf 1022421580158320678) (lf 17181638816) (lf 17181638816)) (node (lf 3383707) (lf 828744800177422358) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569869) (lf 927837185984806940) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953832472922519257092) (lf 16643981414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941707) (lf 140754334285892) (lf 1941707) (lf 1941707)) (node (lf 3211577) (lf 846764697050382368) (lf 3211577) (lf 3211577))) (node (node (lf 3825606697) (lf 139649520484396) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 9372062999808240975958) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731804336) (lf 792710506539778060) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3506535) (lf 1153024870511509552) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 855785089639366712) (lf 548875)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 1135043453861691494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 8559955861018387841038) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 963865986695086126) (lf 140753058463824) (lf 11476885643)) (node (lf 62125695688721) (lf 12482723894) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526426882073) (lf 124805308432416) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072827) (lf 6936768486617095995412) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 1026932874152804428) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 9371909862027747311674) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 846764701211131936) (lf 3293461) (lf 3293461))) (node (node (lf 1297054836503805968) (lf 16643981340) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 963880284776317062) (lf 8412697194487219961932) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389500973) (lf 17181728860) (lf 8389500973) (lf 8389500973)) (node (lf 3211591) (lf 1153018272636338212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3506557) (lf 972878680890736696) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 8043744282121173909550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901283135817486237712) (lf 1022398488803180558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980582645) (lf 7305739393590442262542) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961448974183116652550) (lf 138547391594548) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961228892078224) (lf 981897974504865846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711884953) (lf 1022408385615937568) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 882786896999645204) (lf 2089087) (lf 2089087))) (node (node (lf 5972959257) (lf 981902375437156438) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810925) (lf 139651667968076) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807751456828358694338600) (lf 140754334187576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 855787293628678204) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 1117012562409111580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 9298122896727891165262) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 666609716973174796) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 792724800056721446) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 229381) (lf 972880879913992252) (lf 1237127)) (node (lf 8707709976289488486564) (lf 927843783054671924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 1022399588717477908) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1044913185855602702) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 12483338298) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 1144034160575987766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718491165) (lf 846766896543399972) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249067257) (lf 8560009908611962896406) (lf 17249067257) (lf 17249067257))) (node (node (lf 14698373275) (lf 131950321729638) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 125358956118106) (lf 140200551866543) (lf 140200551866543)) (node (lf 1007725) (lf 140754334220348) (lf 1007725) (lf 1007725)) (node (lf 3260721) (lf 7231916398394055458848) (lf 3260721) (lf 3260721))) (node (node (lf 783718705347707014) (lf 11543167020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 9372062995410194464846) (lf 13893197963) (lf 13893197963)) (node (lf 62129722695761) (lf 720652912367501324) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 6936804530807277813808) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 11543085061) (lf 8560181070686570725444) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 1080977167783411764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775721031) (lf 140752723279892) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956283625) (lf 6789122476433113088020) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 16107044869) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 138550948364346) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 124805710479398) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 7305757412386998288406) (lf 3260681) (lf 3260681))) (node (node (lf 10805797007) (lf 113254932578332) (lf 10805797007) (lf 10805797007)) (node (lf 13758931139) (lf 138554572243056) (lf 13758931139) (lf 13758931139)) (node (lf 1958091) (lf 124807858077766) (lf 1958091) (lf 1958091)) (node (lf 3359035) (lf 8560145022098342395936) (lf 3359035) (lf 3359035))) (node (node (lf 11879653543) (lf 11677368366) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 1080983764853375066) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 828739302619283468) (lf 958547) (lf 958547)) (node (lf 3342697) (lf 1153029268558086192) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 882806687403638840) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 131953073193006) (lf 11745452195) (lf 11745452195)) (node (lf 113813011087502) (lf 1022398488668962828) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056371) (lf 6789122473134578204686) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 1116988374025961518) (lf 140753058463838) (lf 42334217805837)) (node (lf 11216124826914660876304) (lf 13825065014) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549304248486395928) (lf 124806919045176) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2072701) (lf 1153018271562596372) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 1117004866700378188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029082) (lf 9371972912422530613306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563297027211302) (lf 1130506872911527992) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 828759098794639408) (lf 3227927) (lf 3227927))) (node (node (lf 1297054836503805968) (lf 1117004865827602460) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4899528773) (lf 1026932872072429644) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 140753059471464) (lf 16175177933) (lf 16175177933)) (node (lf 3342663) (lf 1153022670682914852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 3408255) (lf 1044936275599802424) (lf 172037)) (node (lf 103915460059301) (lf 9298140893534214635566) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1022408384407977998) (lf 1728595) (lf 1728595)) (node (lf 2072821) (lf 8560136005003482988558) (lf 2072821) (lf 2072821))) (node (node (lf 13892722831) (lf 113258623778870) (lf 13892722831) (lf 13892722831)) (node (lf 3557187603) (lf 1144027563506122806) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844770185298) (lf 1022420480244023328) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14093884496544902398014) (lf 140747421122580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 12416393367) (lf 12416393367)) (node (lf 12685099180) (lf 13825261646) (lf 12685099180) (lf 12685099180)) (node (lf 132506789388489) (lf 1022424880169648188) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 104463940157502) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 1117018059967332380) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150566958536455831630) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 8559964867118130970636) (lf 8523735119) (lf 8523735119)) (node (lf 3178841) (lf 7010591501604692099110) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335889) (lf 113258623778844) (lf 140750105575484) (lf 335889)) (node (lf 8707709976289488437388) (lf 14362001460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564237461) (lf 1022408384810631188) (lf 14564237461) (lf 14564237461)) (node (lf 139654621749462) (lf 5903633724897170210836) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10805715087) (lf 13825064965) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 1144046255204073526) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364418639) (lf 1022425978070679588) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249018097) (lf 7305658333195195957270) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537319477269) (lf 139647037456486) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 138553095848026) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 124807321206846) (lf 909387) (lf 909387)) (node (lf 3424565) (lf 1153018272367902752) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 113261241024556) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 6789140486433576091660) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424613) (lf 8560118009296671146032) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384601) (lf 981879285692973100) (lf 140750642446404) (lf 1384601)) (node (lf 97318524477583) (lf 119853613269044) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 1022407285433204758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956054201) (lf 720657310414012436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 16644087928) (lf 12013756563) (lf 12013756563)) (node (lf 136351858360472) (lf 8855355991966666555450) (lf 136351858360472) (lf 136351858360472)) (node (lf 1876069) (lf 140754334040102) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 855766397941694486) (lf 3244301) (lf 3244301))) (node (node (lf 12819112079) (lf 117653515976732) (lf 12819112079) (lf 12819112079)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 124809065988176) (lf 2056395) (lf 2056395)) (node (lf 3506491) (lf 8560181050895361425440) (lf 3506491) (lf 3506491))) (node (node (lf 12416524453) (lf 11677384750) (lf 12416524453) (lf 12416524453)) (node (lf 112713499443340) (lf 9298239996915272777818) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 8560136003903971360780) (lf 974899) (lf 974899)) (node (lf 3457387) (lf 140749300170800) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 891813887597920312) (lf 1138823)) (node (lf 1417261) (lf 7600977388355065577518) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 846753702403866636) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056518695862450) (lf 747675608838094862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835723) (lf 1089588) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 835638) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711885015) (lf 124807724351556) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050138345532) (lf 1153022669609173012) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677910037) (lf 981897977524863054) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 113263388508236) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 124806918438968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 96767358779440) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 113256543404060) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1080976068271980620) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 693635715870916620) (lf 15906676909) (lf 15906676909)) (node (lf 3440975) (lf 882795692287361060) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1220741) (lf 3539327) (lf 1153025970828460092) (lf 1220741)) (node (lf 130304007577765) (lf 9298239972726016966702) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761491) (lf 1022421578547707918) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 7305793436785970806798) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 119855693643830) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1080981565829988406) (lf 12550824099) (lf 12550824099)) (node (lf 137453652033738) (lf 124805307826208) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304358953151) (lf 1044916484390502420) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877013) (lf 1117012563415990362) (lf 14563877013) (lf 14563877013)) (node (lf 16912982188) (lf 139651802185806) (lf 16912982188) (lf 16912982188)) (node (lf 1117024664621449416) (lf 972880880249536572) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391789) (lf 127553684439132) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 1117024657037197340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107521091) (lf 8855464089352839921742) (lf 6107521091) (lf 6107521091)) (node (lf 16175194319) (lf 846761401736724492) (lf 16175194319) (lf 16175194319)) (node (lf 3342681) (lf 8560136018197622521894) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1106053) (lf 125353251864604) (lf 1153030369009254462) (lf 1106053)) (node (lf 26941189349391) (lf 16107044916) (lf 26941189349391) (lf 26941189349391)) (node (lf 134154915823764) (lf 1022420479438716948) (lf 134154915823764) (lf 134154915823764)) (node (lf 13872496543863466164280) (lf 792718206745051156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 1769632) (lf 140752723410980) (lf 1769632) (lf 1769632)) (node (lf 3260675) (lf 1153018271696814102) (lf 3260675) (lf 3260675))) (node (node (lf 51131384602653) (lf 1144050653720461432) (lf 51131384602653) (lf 51131384602653)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 124807723843652) (lf 614443) (lf 614443)) (node (lf 3408183) (lf 828750298675085344) (lf 3408183) (lf 3408183))) (node (node (lf 7046766631) (lf 11543560236) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688525) (lf 1135024762163871830) (lf 51132458688525) (lf 51132458688525)) (node (lf 1153054011731837160) (lf 6936768482219049484300) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3359079) (lf 7969840213335401267248) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1138699) (lf 1080958476085460999) (lf 140750776565830) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1080989262411497524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 1022424877619511318) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 6493992585651732906004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004465171) (lf 17046683653) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665770) (lf 8043708259921224646714) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598382910851810972958756) (lf 1022420481317765168) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 1044917583902015510) (lf 3211535) (lf 3211535))) (node (node (lf 12819030159) (lf 1026922976333217820) (lf 12819030159) (lf 12819030159)) (node (lf 56630687948871) (lf 927853680270098508) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 17181728848) (lf 7584194661) (lf 7584194661)) (node (lf 3547567) (lf 140748226527264) (lf 3547567) (lf 3547567))) (node (node (lf 15637881001) (lf 1135002771930923054) (lf 15637881001) (lf 15637881001)) (node (lf 129756131000460) (lf 1117018059967348836) (lf 129756131000460) (lf 129756131000460)) (node (lf 111830139851395718072385586) (lf 1153029266142167052) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3408241) (lf 140749300285488) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p27019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c940cb51d781ca04528eac81b0ec1474e31691d19036202e40585fea39f0b3c3aac8290ea9473640987baa3971c848e4c8210df9471e4098724a353471c8d48bd8a38f134c26b8bb8a37f46fc57751c5a32e1dd23d9c64b08ee1ecc28946f590461bd28e1c1432383037c03e51bf868a2a926a7c56d1a9e14d42ef51bd8ada364629d85de9a9f36446a791bd0d2a2b9a8decb61065626228ddc4d309aa2ea28d7c72d0dd5469e859875e9b2315b46c885e4a223017488887bc9b231a548d391af1b0215dc61683fb1b2146e602e8435236b46d437651b78f7646d640987a6a3670a9403e4d91964a0f946c846ef80ba1bbc3fd87bd092d46c62b685de929b0134143472f90261cba4a5c94b129a01f28d7c6130ada1a5430185350bc2142411d8338a35b051403e47c98c8e134c21c84b70f921f443bb883d0606156435d51ab893e12128d4c4d5175d469e120833ca34b0a748d1c5c105051de61818779097946862238361071511960f081ae88bb11743038464a33f0b0415f83c48ef31de43bf87caa2cf1a341a29166a23b1a4c88e519d8d1e44723d8c81b0f61466e22084bea1bb1a3426590dca3331dfc3bc5197900a1f92891c56122461dd2890c68d068a448235ac8330ede17de34486b50bee0bfa8cad0cd1049464e144827e9ae70dfc6b9512589d644928c8c6450b621aca8c7c37f0a250dbe30482bf08b60dbc018518d83f60bea8a3c3c307e942761d9807c898b0f1c22084c4a1371a5484d831b213a0afc1609146a3171c9c8c4d11100b9426e34a85790436087484d47698e4a204c3b4518783f2151a3b6c7cf0ed911e621c8478a2e312648b8434f8d2a0d3c36351858b2e177a8c1c5ab0d651fde3fb8560a30316f4361517f8b8209fa8bec6550d8545ee2268030904f1a54260861d06391b863708826a2f310842eb51338d160eec2c691328dcf1b9c412869aa2ef1a5410c834f0b8a1b24308831ca2eb02ec20d517386ea0fd28b8c43f090945be304861d08bd45b634a8219069e171418a86110d911f0641a87c08d731a2435c516b8b7a1b1a8b4c5bf21f5459e32486b6a2cb1a1c41988370dce1b8441287c3097212dc2a885ef0d31122631b845e8887110c222803085571a541a886c885530aac03982a8890712243078482a2c716e4344864906921ad28b0c3cf079600c28afc6890d3210248aec6890c8a16c435a515b89d6145a8acc3c32269455e0f981ed0a1144b62b981f303da44b28aac4f5039d1fc637387f10ac11fce2b0826d0fe620a43a351538d4245462b08825106a1fc2372c6e50f91453e254807ca29b163426484d50d12452c34c88250dce1f0441990bea29713541de85b70d1217ac2f786b3219212d28a4c8290f85451e1e9914682a302440a8914787a200c21e2c3c9078a00c2864d0c90f850d8e048836301f200c28a2c3350b46093a8a1c51b0a2945068948838a27f13cc27a8030a27b191c26b86b28f3720143cd46ab8b421aaa89dc58508420ee404b83eca273209c41487fea26f42843fe47458b0a449c2ea8745106a1ff289ac5a521f544ce41b86e10f8620cc373882509921a642f784b4a26316ac897c6890d6944b62b386390a1144ae27886350b3614223b8c0bb04320d3414146e389e2167c87d4409a22e20ca138c4eb0ee21dd437086e30e8e1f843fb82710a2e10242b0512990361f8a893c205051609b2892c37f0a2d1ece3f288050f65448e40287f6a187430c35d512185720bfa88fc20905720c1a359c6890d65447631b86a6a23712d41f687c1106a1e6288cc7c1222f20d44125115900a1d22889c03d01de0432888c7fb0ddd443e1ad838ca21b01040f6819f037d09d602881ef04ea0732051c03d0482028a885c70910461c8a884c4470981441e064818c81df03bc076861ea20b00fc09e807ca20701441078211039d44060f781ed049d3dc67b88f73073e3de287fccbd073232fa7b8c3a707463dc287ec3ab07e943ee34a82130af543e60a283b521f100060068001044606ba87cc05103e201f287bc0eb027a043287ac053075e01f2879c24721d543c6075810ca1df43ac05285a5049d43b633a85dd05f201e42a350eb807a028a396c8230e59439602890e4a1d307b4028819f03a1439e13a90e2a1cb074400e807ca1c701440f781d28f1b20843c650e18d0e437c25c83010f8217c437388250d41437e343876f0eee1b9c37288250f9212dc25c85ef0aa21a8286ec3050bfa12ea86dc0dd0149436686b86a1104a1b9c3b7880705fe15742ff50d78a9a154c2ff82ff1016206c3b950d5894e1382869c44121771a4c85d50d18b8e107a867c149029a00c2866c8350edd432e34482b90c920c1c85a86b4a1931b8441b50c7867a40fa862c689068e16e410486b9218742d418150af89d218b42c590aea18313c428350bf8d1216dc1de86b30bea12d285ec693088e42ee1e684be85eb1a4c17a50b989e20dd428750b78c56163c197869aa16b20dc859c8290ee142c615a82fea15f06b428050ad8766151a855c6890f821f0c37386e1104a20dc34c854b0d6542a637e88210f450bd61e68447098d0bce17a807705e5429e311858d0d35429615c8304a1470afc0e850a1906a20ca84fc6370d594276262861d0635426e262844d089e00c284cc35f072515060388077055d14fe29f807b0a81) (q (ReplayFast.packedGroup 6 0x450a3e1c8290f8612f217fc68d05fd0c1e346830686031a3418043058d1a0c1234cc6870d311a8634386a08d3f1a1c34f50a78d0e429a35dc6890d7512e634584b8897b1a2c25e44b58d1612d225bc68b096d12ee34584ba89fb13a427e44ff89d213fa280c4e90a013ae62cc8eb8839b165c0e6519b80a646828c0c20f234945ae348916aa2fb1a448c0434f8b8a0d3a8abc69122f9028e06e80a2a13f1a3c84f515589e2455a887c053221d451610991448ee3171c3b846ab8d1e1aaa89ec5b7227944263499108a1ef00fc87b50f1807e43c20e7c051039d074602881d083ab01440ea438f80a60e3a1c9c05307250e36029838c8717014c1c5439180a60e4284cc05321311b1634886c48d8f1a4436346c38d221b0a364c6910d91074e02881d2837b01040de50a380a2428a261c6930985130634984c0863b1a5418e44c78d26131a25fc693097d42de349919a8d531a3c35440a7807a029a052c03d0149069e27a81a6821b00fc08640bd809a02f208ec04f023902a601e80a88a1313c4284450d89e214320ddc041037506fe02081be838301040e0437780860dda18ac69506290c5e34a831686331a5418c431b8d2a0c6a7e1c687216d142e278850a8a1f13c428746ad8d1e1ab2353c68f0d4d2c4e3438b12898b1a4c26240238082008a283c5930a0d36062cc8d809f3b01448aa4ddd844e088c6ee46db8db6005a2bbc3990aed112e1c784f306c2187a224c575043a086c30f8449089600c27c3c5b10a2919ee302860d0cf53e16026805105012c4e345868d16253e0e2c581ad04553ae6152911697bf19143238bde9c7b38f41318fc2989b194c319849b0cfd22f62dc85b114791a163198c4c8d071a0c3008684895b12b445e4e8982aa3702251c4a3090d39ce33d867d028a0bc2257c4af09c936be2df8d958786106a6c8cb6906fe2d2a419c83302b205746d748339d72055470247e59cea38342028e728047019401181be8ec316fc6c846e78d0e1b9a3a4c4eb0b6a19340e285148d6b1a1c35a426f807e010c13747418c52161c34dc6870d35017e02f889e86733654731405f80be360447d80430a0e01044748871065e06b419c874100d601b402f80430a0e23a46c08871035a0bc44588069008201bc7ce8f9705ae43947c34741869a017a28bc8050e8112567cd8ea705964032137c4a708b9073601e804307fd017e44f88fb0086141c035803f00be0074020806d039a0bc424a8f850ec223a444488b111da0d240e28e890a2e22c444488ed038a0d24324805f00da00740e6817704dd145e01e8041063e0cbc438821304a909be2c384e911da22243158041236216e4343803d0082084c128828910a23e0c350882d104a201441a87490fca20cc13785170d760de420588d9236b16fc20e4f858d5e01ac03682f100be00740e6803f00820d5444488cf116223b41a381c51d111d86035806d05e2017c00e81cd007e01044748889116223b41a481c50ec23a267db8e8905963e123b0c8b1111223b40e282b30b0e017c036801d039a18ac0208761236321c40d68f868ec30d2432485b90d0e00f4020821304a20954144831f061621447c186a1105a20ac402881b0e921d8413782e70156043c0c0469d8d0e1a72858c2092161125624a89010ca246028d7c2330af5445e2df85e4a22b10e426984b68d6b1a6c88b86b48f4320143d04fb989a61aca7c1c03d0086133c1ff88d49b2b3c3c3b7c1551b7d1b9e373876e9b130ff446a47d98d1a08241a182fe8eb30b3c3ec88050eb10ce619c8f9a9b0300f4020829d041e09426bad1150ee9202e40d84371015359e8ed805c9a9f01748ed809c9a5f16fc2ef4ccb853a0cfa646c03f007a010c6d884f91b511f8e02080431f063eec27c8fb88c2b127c33d450789e2141a301c7e310361e7a283c6310a6a141a24ac495007e010c30a8603189931c640287d8989b129c23040b1808a02c2460c5b10a251bb640986ed00b91eee3d6818f0efa1ca22bbc4330adb46d402e4495892a180c30591bd236214f42b685e51a9e15dc67b85cb19961eec33c88c1117930b602e91af035d23363eb881b10552306697812d1b02034406e80d9185a3134040804501621bf637e88210e4206523ddcd810c06182c67b8ccb01a219646c483a5025e10cc3d388130f76125a24ac6030c1646f48d8853d0ada17946a7857719ee172c32c84011b02332c0688d950cfe36241d2812f092a0e444608d7501b2012c03e9105026e31c44668c8c892b36046c483a5080218543058467092a1eec40987a7086a359c460848701b2436e09b807c9acf0f5c1c6910f0052359c1f190db185936566c091c1094601f406c8c4d080e36528e0cd8108020e446ba84031b2933de8e187b30cfd23360728473092a0454463c7b70e27208438948bd895e01f245cd1970f8d1ece0a091c08aef15b428c84e90aee013402984190f6619e445c88c11179202641488090bfd23066c08d75080a313245ec615009e014c3058487123a36242398d749173013c64647b38aee01342b680530832013c34986910c16180c33f87b3191a22e416d8d2e9173014467b47b3891a233446088c7117216c426a849f117a10e41bf87b2a3bb47744e98325138d4776194832f14991d3602e86ed10261d3414a51c7a38e1c5a384c8230e11476e37a86eaa3b3) (ReplayFast.packedGroup 6 0x1eec21652db857e086c18d52bf872e0d6408292bf06cd4b662cf8508a5af1c4c08952d5806a033436f447d88fa0e3a968c0c9006a011c07286e90e124b42951c1ff028a4a8a969c5690af20fea968c15502094b3e1ac8366883b01c40524417882e10723a8c6eb0ea20a4a0e4c1c90e554b361b3877d0df5498603b9260a597044c00881c6a593170c6ca52c78c02183c22f52c58b8a0d4c36352c38ac615bc1fd52c18b4a493a95fc77d0e214af633c8546a5770e7437652b98ace15e412752b788a2115430f52b5a32e1fd20e4c73503914ace07b861ea563039408252af820a49a440652ad834206fa955c503037d4aa60f681cea54f14142a452a588fe0472951c67905ed4a869318104a53f0214052529d810202c404d86ff8dea1bfa2fbd0a1219a17da94dc68d25321fdc3ba883b0bed4a662f985fb252f44bc94ad0b505fd4a4e1e684c6a52307d40df509d80864272947c0bb06a94a3626990c2a5171f5c32f522189a64882944c6f310293a0e06280c31ea1385606880c71c2910c601b803b00723a0a215c42b00b210c2943c3a51af91eae3e787aa99e335ac67885111b0d49fe039927ea50b04dc17c52838c8a45748a08806a503184430e8484a4ff01c417c527d80f20be2852c3ab214949ee3eb8838a4f306740d75277847a06f293ac32712d949ce939832106462582939c9d3065a25ea938c27901b20a9a937c33112c149b61098318a4d7036c05452698e121c52933c5b90d754996311869ca4c71be4386526180e20ab292fc3bb07dd49762c6869ea4b715c418e5259835a18b427e52578566474292ac55f060d203e192880e8d7316e435c52538c7e4742928c20f0505493e107857aa49b07d4156524b877a16ec2075161a2c215ea924c32b246d1126224831aa4631b1436386112461490e315858f2485491e32886c4947716e451d52038c56480a8f2c58d23c949168a08748a4870cbc350524189d619348e85165a2ca1ada858c5bb2161087610e8318a47f0cc4315869ca47b1bcc412518ba316063291dc57904a548e615c8300a46f437c180523583e2074a919c5190a1148c62b88314a45f110490c522d887e117a915c14105f148a638486e8a44f0ad41825225840e0c0a911c2130629488631e86232155487e2c386290d31487610e8442a437021c8755219878e12fa88ed0b70ace4472855d0ab096a15442ab869908121aca90bc77f0f4d485663884faa427123432e52118882116a907c4090d3548361ad838aa4171a6c8ca8300a41310fc22d520783e6073a902d1490969480e19886a0a4030d9c3be805ca3ff208c32e91fd8f5e20528fdc809106d47e610c82868ff31b943fc51df8b36477a8fbc6e1102d43b61dc90eca3eb07fc2a151f38c4a147432f51f184260c6a8f7c1fb05e147b623b87b10f8947ae3a886eaa3d3086418a51e781de04328f2d1190d41478e1ba845aa3c318e486051df8c6a43028edc375087e126431c845aa3af0f0c8b9c59d22e547062b386a6a37b0f0c20a51b18ca21b0a8d2c5c50d8d46862c68698a31f167431c83752181454e2cd919ca24f188c88fc58d099243bc88c8698a237465418151158b86455a889c5a10d4d43be21c84c9077612d2876c68704120cac8a950dd877a12d214bc6eb0ea20a5a86cc447097d435e2c386a0a19707f42a350bf8b861b0a3cfc79f0f6211da858c2050fed105e2b78416a14b0d6c1c7436f85820dba138c5bb04e115de02585769a9f00d46a747798d1a1de27c3c68b22353a2634390d891830eec86e47c98d1a1f223a2c28b0e8920d609d9112905300f4877454f8a9e435a411c64b231d20860fd90ec9037135485f4819868a432a409c4eb1f0d20460ac8e888edf055c3b7480f8d1a42c2406c04723ad201e27588c08f6707ec3d948058d124452251c6530945119601c8464900704dc17847fb8b5e449a3efc343223d00060f0800086071a3418144fb89d213ea081c0370205144e2758512836300e40d841b3807206ca0d7c039035d0da601d836886cf00ec1b3436b80760daa04cc0350131026e01a809a813b00d404e4117808e045a08ac0470229044e0238112820f00dc08340af808a02ba059c0450165072602481c8839701240e541c78092071a084c03702110db601d836c820b00dc08247d58d1a42921c1c04b07050e1602583848703012c1c046b78d121ada28ac4eb0a291cfe414873e8e3b20a438e47d190521f52379c8350de51ebe41a87de8f5320d43d740178ff6005a3c3c7fb0f0d1ce63fd87388e631fec39846f98ff61be23a7c7fb0e9d1c0e3fd87028f271fec3d447918ff61e4a3c2c8130f091cde40987368e2f204c38b470b90261c2a3bfc8130f211d8e3bf87628ebb1dfc3ae47438efe1d0a3dac7d10f691e763e8879c8e3f1f4438f47f7900a1fda3f7c80510051f5e40d88188eaf206c3ab478b90361f5a3bec77d0f151fb63be87ee8f7f1df43df47ad8efa1eb23cbc77d0f2d1f3e3e787ec8ea31f3c3a8473b8f9e1cea399c7cf0e651b7641186dc8f07208c3c146db90421b6a3bdc8210ef51cd641087348bff20442ff47f9901e17fa3fac80d0bfd1bce40385fe8ac31fe42b046f18fea158202ec6f300b91bae378805c8dd31bac02e46df8dd2017200bc6df002d1b7636e8016a1870d1c2dc86890412430a8a1c5a909d6))) (q (q (ReplayFast.packedGroup 6 0x4529b0c1dd26c14a9e1d992a6a7271bac9c8c76d05d54e3e0ec819d03654e2e21f849b0c661182002c791231200141c04273819e4d5a046c08d04e602f29c3c1592703063c8858104a6f709dc0e7802701791dbe3b78d9ea6ef093c12a80dd01494dae045913ea6a32a149a84cf5809a018414382ac999b33d46668d15059a316a622c0c318894da62e88cbe94db14445365363823e0394089536185ae0baa5adc51f16b54d6628d8ba0985b30b46b1839f1af94d261669278a683177429f5291a31249f638681049a5b010401e82549a5313c427a92909a430d4c3644cf599ea317c1638c5499eb0b241658cd099c313c40ff927d0a89325e01d803919a930b61d383a31ab530960ce8c2c983b326c0ab8c50951303240688c2280c7168c03186050d592a1600f806101492a0e04180bc950344040e8484d8ba2213253fca7f1a1e076c67a4a7f83d2077c67049bf8e3204524d9c7f70eea0c1238dc5d11a15018e03193890da60bca031c6050b46018c38d84db0d4d1c6e30280631366183430c84f10e3635dc09893890da61b5429f8d7d0cb60ea422f845b092e04ec09987b7021a320c242871301c642944df471b8b4646744d980630c1a186427886050da61b5429f845f08b604ec09990f1021a121407190a5194a04c463983a5137e1c6c3df8491092e11c432d8d92937f045423884731add26ee28d8b6c9367018c2788d2d0da61b5426d853f1a56347c1d38d291a421864302845f027604cc0868c7901c6049423888c7822a231c248429788de4d22031c5a3270e0a5c65980631a5923ce28d8b6680c713c43698d250a7e34ac03189bf137615de28f85251365018e0ae8159183a316c0318c96852f168c10f938b268207ac2bb8a7f025a2a04541937b184a091c1208a8518aa316401c8c67074e17444798296950b056466d8d0b05964dac6bc4a838ad61b542ef4a81a7162a0436a93629503168c8ce86d326c129fe2bb934109e2332462986d30daa330c9ad81631836091c1208d85196229fc5428a810a362a2253fc4f1197e174453f851d150515de9a085a30aee332436986d526c2196c660845726d115de9a085a327121b4c36a935b26c204b40f58c250cb6091c12080630aee3292031d0f100c64d4a2bbc0fd0ae613cc09f84a5093243c49c09359071e32446548ca3017e328401c84030ba215da9add37b137d4d069c58d97271613d436986d5271e00fc9ad9391026607449bb413382664d029c8c07721e232aa9c7cd8d198e31b40ac896d26c24e361748974a71713c49c486d30daa14fa9c4c5a323394e1e36a919ca70b13c427a9354a6c7168c9b14c25831630649c2815d184a196c60e53859a4a196c6c153838c32181422d538188ae04341fa937f804a02929becc9719220b2c628537b93764de628f898aa6ef322c67a8d2b05b625d29bac12102294dce0a282fa852f033c14b5371804a04329b7c6190c0a117a4ddc4f1136b26ec28e89b4a6db02dc20d536b8ba2297a9b4ccbf198615cc27883f519760f84592851d164d4d9e27884f503f206fa9b2c7cf0dd52136131875090932124426807c908f2114423807ca6c715ac2ef5353807e4d4a4dfc4f1137b26dc4df851b13794d86278853f16ce263c47b8b5f16da146c9ad535f906e4d768598300a6b736346638159185232ac636806321e1305e60b8c2702aa31a260bc15902ba305a9accc5921e2325260ccc191986309c0aa8c69265e329a60cd3591836056460c932f182d4d660ae8163191e4cbc62953578dda4cfa8f5d1eb05214d560fb81be9b0b32cc65682cb18a532266b78d8508e6322215bc29d0bc103fe07f82b705a130a66558d8d02b205746368c2926a703ac9a8c085227d4d3e278807900ee150a9a6c6350d594d2e2d5863d225d44468888490a6930e942018381242e10b29a3c7910f794d162cf90c0a6870ebc2a252a582724a929a0c0e902194cfe392819483e307c40e8533d81d204cc08e533b833e06ea99cc63722254cde06e90eaa66b0afc10d8314a667143c0fc90c0a663169412a532f827e43c2978c62525e14cb62cb80db07f54cae027804d03114ca6324912ea64f12f48f2c6e5107a44f2877d0ef099247922f4d20f0d65179e2f485630bcd208e2758822a64b446425d53238d32446486e53218b860aaa8fbc69923ee197298fc2b30c9e1bca982d3050ba547fe2d684eb0a3e47fa98ed1f70cc14c6e3d78824a63320b43f785d2a62f111c2404fb98c8e3ee298ac59f04a54c4e292865ca6230b1c27e530fa33220fc89750b98c7242e2986d2ef09f94c2e977865ca61347f42895307a25e156417f53058fae2002981c5bd22ad4c063f8873ca5ff49ec89752fd8336139297dc2b30de54be61bf913d09ae20ec3d0840ca5ef0dd428352f58a32463a979c6cb2339487630e92db243a0c6a4f9c3c707a20dda4f8c441029e13023ffc5810ffe133426789f30d3618ac4f849f3899e133419889f193e648bc4f847ffa47e27ba3e8c7d10ffd4a2e9458838a5e3149427d52ef8fa2205a90ad21510394bb63078680a5d718ac192869aa5d3053c26252e7a26e1aca3f4c37508c51d8e3f4876305cd4b9629e805f00f94b8e16581aea5c3047407ac0f501e6187a96fc3c30b8e4b02382c7970e094b7696b86de87ff039408343f787fe159c1fb47bb81a2) (ReplayFast.packedGroup 6 0x152c2a99296a7bf0f1c86c51ad83f646b29e9c1f5047a0aba9e5c1fd0a914efe404875f05c1143631c850ca777168435653a187664f9a9a3c46f272e4d1c248539788de100c1c05395805604729bfc047024a1bb29a6c1df09f206740d85343880e02ca968c5bf0bc64b362b3841aa4c307ec93082f8a567101c21652b18b32178a954c0dd0f7d42a60608081080e4ea4854842ca47b15c42bc841ea34f0b2c084427b84f615ea85cc5630ae2093a3a7c74f0e4d3f96048808f0af53f8e8aa81d09fbf067c9544fdd8b7e0f0c2cb857a9fb716341dd84c907d13f6615c82e7234e0bfa7d6c6cd22f93c661dc83e89db318bc8894e25a4060acc91e42858b2a467213ec2850ae209f2680c59b26991db63b683f48a0320b4638850099ff0c8c18049b981b61efe04290ea8f7b165c0fe909d07e91ede2c092ea8f2f188c2f44787841220623b6c5a521d60fda38ac60f097d1c460b884c28ce3047c958466da76a100c9dd45038b26142224bc63301e9006e7d6801b27c903e607c92b280373f8c00d441d87ca058c04dc08101350db629f82ef8b3a42e204dc0c10135006e7ee801b023e048c0928e8f1f9e3f7c6808cff06da0bca00dc01b05de3a3a1ffc40327a5006e01b804700361074071849707fe20348c48715074e1c247f281f903fe140a1ffc3ff1e96031c712816f1e31140e7e78f8b0596041a24bc71910190ffe023841d01c600b40908f1901f203dc0758e8f006e3f7406883ff23121c649ba449380760e7c8c4447d875a01f21ffc39507323f6c67f8d01073e0e947ec8fdf08aa11f430f436d8cda19c4077401b80360bbe0758f188037140c00d42578f2e01720a0c14105e1006e76c801b1fca4efc7ef83a904ae3a3c7f184910f6e1c4c406425789263a3a010c3e3259a4f5a00dce8f00424e5400d812702563d2c93c8fde80374f9400d87bd1d1e038c082870d0f0e0bbc1eb82571fb20e84967836d1fb613dc9a142ef9d1e1ef41ff939526fe107407192d084af038c08287110f7e0ffc20e80211fba26e41d280bf01a2124484e8f4b026a4f8200dc6590f7a006c7c58e8f083a038c082870f0eda095c7ef86791f9e0b2c17742578f7a038c74781050e221efc32c8257092d4b4605f92d0a72b377c9f787bd01c63a3c1ff841d27ca4b464dc8fdca4f30ed433547bd80363e2c74785031db249e47a593bf1fbe4f2c12b811f008e00dc20e80e323121c343de810705963f3c24b865905e549e674792d10a063b6400d92791bbe058c7f04257874a3f72126c24d0ad2095a93cc11f1f1610740718025004200ac9d080db21d60504414821f1f9e083c16581070e1a1cc493c93dea5a33eb41da8fdf02560ebc7ed839501c64e549cb401b80363eb676c850381e23c62249c12b27c90ffe015804903a23eb200dd3ed1fb2006c1cf8fdc80374efc9f58fdb27da3f647478fdf27e6006c7e7850309ee0ebc08f80e3005a4b441b687810f061df438987b90e220ffc1c78467022e0ba424952d1804a0f5c05293e28a07047c0238037083a038c05f86df00ba462438987bf0e1a0ffc08982e9092d006e28184f7023e011c01b841d27e201743be836d07ae006c03893e925a14f8e6ef83e31fb94b4667f8d011e3203e49f1861e8037047c20e8025003643d405281411bbe4b447a553f3805606fa9f8c01b017e43d40a093cb1e954fb60158504a7d73a3c01593eb277e3f7c9f68fd90a0b14140df53ef819a3f729f6c11f01c600ac1ac81bf09ee0dac3c093958e264e529f5c39b27c94e5e08f8047083a00941d98fdd1fb24b549cb8dde883b10747e781dd1f5a075c01581d08cd7050c9d0441d8cd63f940f28f8b0056075c0dd81bf0b3e077c7d681cf041e094c8c78025083a0bc2335c021003600ac012844319fe340417986330cd6187c9f4c0f71e314f9e2828544a7cb4efc7ef53e38cd60bda3c7c3850f1e0daa9f0ced91fc711c47f153df839e3eb29eec3af071d4f6e06d80a4a217442c0c653d981b643aa9ebc0cd07c6026a9e7c127279d4f5632a939ca7771e9c3d2877f0dea4eec9e9c39907014f4606080b0a77f4efc7f153cf81ca4e1a9dfd3bf1fc14f36078811ca78f020c06a80a4a77f4efc7a593c7279703447ee53c7a79a4efc7a593c72796063a9e6d3bf1e9612a49e653cba77e3d2c25493cb279b056478c90f11d1d4f2e7ee87230e121c848e48499277e3d2c9e384a527963f6422b8e8f020a002c0728f1927523b640bc8e24a7971c9c3c987230f060e7c1f087bb06ce4ed4200835707163f6a9dec6f50f064ef29e4c42d0f4e1e8c3c291c906ce003c05853c7a77e3d2c24c84a9024e04847478ed9278b03a408e53c3888213029e0c5c30d8d4efe26d8fe6a77b0f9c0ae83672777003c04d53b9810a20a295dc04b25754ede00d802100f9007e00c801f00f94ed61cc840308594ece1ae8376a76320243f0915aa75f002c04d520180960d6490053ad83fe15129d5c087011215ea004c037032e1c8c39287090dda002408253a9880e02c299dc1ed26754e9e20280b0a52300dc94849b9806e04ac1d2929092ff25fc4b8832513714e9631b86a8a747035487553a1807a036c03e539f872e0d641c083670f1f1e0c3c7539d8b861b229cdc353039d4e66311869a88271044209857aa72f0e5403a8781259e0f5c052539588e6)) (q (ReplayFast.packedGroup 6 0xba49f382d10cc20b8c072811f075211b44635425a2a61a9c2ca8b5ca7c3132ca1252b589ae2d028e0c4c10986181c8e051218b6e135c35d423f85720d149f0869b2242536a118c231047e15ea3a4c4eb256a1d223c3c5b90f0d4c561099314a9bf147c40354dd8c1e1b0aa6dd3e1241d44864128559219a44823a2c51f038a1d12927c5c7249d534ea6986a6a9b30bfc8ca86a0a88f1494a2353e58b564f92a6bc5810d315356021803d07f9534e30384bea9a320e435d41938a3e190c89487d70a2a0b5c32f4191832201540c954cf881244f2a66c51f0fbe47143a454cb841252ca985c52526164bc2a64c1f303a5531e0e28514a98b147c28954c38c7a460aa60c805297f43247dc54bd8b563ee2a5dcfe502a550de19382070b0a50daa5cd0b5269552de29f8d96a7b702149ed5297868e16e41049296858713f4161865ea96b02ac14354b38b760ee43f85467877a519aa58c0bb030d52be2b88252a95b164c86054ab8b320942409c51d102552a62cc8252a94f16c48ad54a5905e48fa88dd11b0d39528e1048304a94315fc3fb537b83de4dea4d9c4eb1365436686c856f22ad527e04b8de8a93b053c884549b863a18443645499905e46823f9c6e123410af627585b5038a1fca15dc2bd05761b6c39581aea82b083c2cc829d2829525e2df85e2a5331a2494c54958b7244baa49c5ab0b02483aa48c77329214a6694c85ff23a24664a48c839260d4a662ae9298a91f061c0c1808b01794fd62e093f4a01b0cec806548d8caa1b12a3bd477063950a61a8814f2851522e32a82aaa913165ca1c548787860fe2a42c1a90c6a48caa41c1611b714bee32192faa49f168c031924ea9031954690547f80860104287547d8caa1202690c5c51a4151ee27585b3077a1fda929c4eb24a551e62b9861ea8ef084c19f5437a86e0c12a3ac51b28051e963c187a4a8e70cfc18c436989f20da2976c60725d951c61d386eca8df14641b290c0a8db08641a68318a8d718243088680a8d30ee43fb50ed8b1a16ec87654678b761fdaa32c57904a1518e0e387398e721c62a16c5a9285951861bc915aa8bf429420a545d833e073a28ac5a90a3e18fc28a545b8caa4c5aa2cc1210f75515e3d3878506d1515628f863f0cbd514e2ce850a939710844e5544189d65102a28c3cd0985513e2108f18a89b0f348ba544b8b5a51223adc79d0eb537b66f783e11bd9512621085d2a88f4bc43e8c7d10ba551163e084baa88712ec2ad91d0a883192c8e8517b898a48640a6814922f550fe2b3857904a909ee1e1827b083550f6020803d049950ee1d884dea8730f0c1fd54378bf61fda92bd02507c637c27b3c64324ad08b604b8591045937d67518df502aa3d9aa1ac1fb054d50ce0b081631ecd0d761ae83d4a8630ef425e51798b5a45e2a17c1c522a950b628f85d4a85714946075429863a15c42bc86c90c1e131a1f9c3f107e615ea9dfc4eb0c9a07149df54278ca61212a12c3bb0975508e9d580a4a84315fc29292f10fa21752a0fc3c322e9507606e80a8a837158c2b783f4a83316848a34e5f9e3a397c0ac8f0aa82f01743d6842ca61314640d48508a05f15bc263501da612197a3d7c7af0ff93ba68178ee908ea4072601c51f18050246048808507f5505612993c724a1504e027804d030d2b5e1598ad6904f053c4138579098550465fd8bcf09a22f9aa07c09726014cce99985472181455631f85a90a3e14548fe865ea15b455428490ad0a1d50362cf823b0a12143c1d990ca8377143c99981baa8170a743b851758b8e45d2a04c219069a0c722b0c3bb0ac21fdc8cc87c7118148167dc843909a6481441b5407810a029aa02c0b7082d500e2c3862909f9113e26084c3089e0f4c018444d889a0f4425f54018b2e0f1c90c86190af54ffe2bf852518e21fbc97883e10ba54ff62cc93fb8426093a4d9c2090b6a1a344d953f98a3a1d229fbc5c1041e0a742cc827f221a093a9fac20f0b3215ea9f9c62d0a4a4f9a8b4c599079a45a2980c28b040a4c0411653f1804e08449bb52ef8b1618b429293e725de49626ecc097065a37629f7c34927ce49ec9a552eb865e08141458fc31f061d0c418520fa41e44ba407d2eb232a203a67fc2b519fd4f9e17486430cbd4ec627593b08013049c00452e58a764b92224c69508910dbe30e836ea7cb16049f2539183c64e429c0c127270119b6066866ca4030e5c9004cf580ca33d2002c04b00094e1e0939386a3ff192c8ff444b80a6112a7c3c3bb1f0d4c3e324930ea5670e9495947978c7a1e5a9dec0c927794be62db92f8a533155494c5249899a49223a2c5af0e894e5e15c93e6a65316ac994439b87364e5a8d3c129234d4e9e06393a6a753031c9d4534983b24d229a8c03d26a14dee06c937aa53b030494e52e383c64b8a95ec1ff257949d61909274a4df0cbc93751f38c7e47ca9e9c0dd27a54e860fc93a08a0b07e428252ab83f24aaa953c1f9254d4fb60f981d0a5e315fc97848238b66208a93bc1f524ed3a0e0638e829c2b034c70a48138c8a204a406c11f1019201e32288068fbf1a343ef4ed98da63b62142c6d505094e8e04193a2811b03640464a8381aa2a0a9f5c5a1213d48361d5920ca21f0eac88753e98b8e02ec143530f868a4c3c89053e7840e0d1417f53e5a41e4ca27d6c6511f594f8e86486baa7c3) (ReplayFast.packedGroup 6 0x25ca038dee8a9f427c68085950a9e2d8a2ffca650dba2d8c04a8b770c860acc17486270bfe4fac8c782ef063e14640d48c050cbd17fe32c82f305d20acc04a8b770dba2d8c2cd868b0c6e264c1058af10c862cbc2658d011a460c7c19a85ff13ce10dc21c8097169a37c424c80a70152117c012875380e2043238fc1c516d51b764c9809516ee082c578950314ca0acc142854e8cc717649d5454f8c4a13dc67f854f13ce157619a94fc8a9f0cb43ac4095812a264a073c0e7270d13662df918488770cc453242e588724f820d5c6e5293105ae21c84d121b903fea0188cd243d022605393a30112106a04ac20b15e210ec1058af10d2e136419f8a650662540c32c82f30c46190c0d58b2f0b1a1a84416882b105e1e6c38f854f16b20eec17280ff012a0fb4068816a85cb0acc31186870872494c5b540ff8c86540c1058af10c4619641798a6509b21a5c19f81ab165e0cc42c686a1105a1e6c41587d705661d5c16882cf0202153c5ac855d01fe475448188ff0cc644440ec88c705c9198e321950304162bc4311865905e6299426c8697067e06ac59783310b1a4c74350455d8c46157433183a707463f6a2aec3a1074a3f6a2a7c14f1e5106ae0d592e916b106ae19882b30d0e240c47f8d23204a153c16882cf020206a41778b630b0e06ac7128439169a126481683a5222203340698df104823f4a2a7c6870ea61d5c379882b0872480c5a6858723b62d8a26cca650662540c32c82f304162bc4803843b899a133c5ac92e9165d082e105865908761b6426c443b85c6264c1058b770c4610ec4f3832b05720bf4321865905e6540c532833b0a9e345468b8a1d27ea0a7495c81a9059e1d5c3ae882b103e1d04853865f294e2d8a21dc32b0b1e1a6c41290cd087513661718b7713260cac17e95032019082e171828516e218dc4c982b90d1a0bf4321820b13ce10ec3ba877318e2202c5b183371a0110f6265925e8877081c19387d484170b8c1428b710c6e0ae434686430b46427ca818a65063e189c10587750ee631c43ab87d710160b3c9f38b6303521464895420b85c6299431385a3213e0c7ca81865905e60a145b88637120a240415c868d0c86082c5ac844121a611349e18b3f219e48642d687d5165e154c2ae84210eaa2d8c0db912b0a324c1432f420b85c6264c313890311fe0ae434686430faa154c2ae855f041608343aa8b630bfe28f421b843d087210ec5978b4d0dba132c24c87cd2066116c22f84d906ca03f421083e90eb60b423aac6270c864fcc40e881718e21d5440492f105a210dc1b294b781fa118a51ec5ff147a10e45a6500d85e64032a53c519231e2cba877c4d121dd521e2cb85e48a9f0d0c17186230572190ca198a650fb2203c3b985870a9e16343eb8b63086e484c597548581ca4a422ffc6270bfe20243ae8817059e4c2432f5433864a29920e4c1d903914d5627894b686d30e8c1b4534382aa50ca959c0c725654b760639342a243191c89052bd8c8a529a92cc597290d478e2c59258a39f0ed495e47158d961c520d0c1a126a943d687a807d009a105a7bdc04925b938963158e248eb3162c92c81ad0eb130168e78816947b10fc24c91e2946b14746024a2b946a28f41bf8a2a9cf3523c06c81869ba31d5c3eb82cf290a198a419c8331ef639e40b18dd0a9a71f648e294c68e2b1c5435394d30c0215bc36147158ac6159c38a86c2aa0b0c8c53251578ac6455a891c20922461f62a81c2e914c954063e287cb23a246642ae83048f7b165c2ef87bd0bc909c60e28270a9df0c944b654e18da22632a48c6cb0da22dba981c6d1168d4a262cd947ea3bf0d9428c91dea2f31b44981516785d227ba3ecc2b90fb145762749289262533fe5b1852516e1206610482fe879b160c8bc42e3879a0b8c1a2915d26960a145b24555a16e159c84f43cd868a0b8ca488643225e1564a7783cd29c20d1432182e3225e15542a5855922ce0ae43468cfe879b0f3440c54ef868a190c171912f0b6e2cf4a778982a9c3261ca778b56a923188c3138a6299ff0c1c3b9919923a220c4259869929c10b8e1718837216652444b08cff138d524693a939699ff0d1467f42e385c65244a7ec5a3213d5246a7e9491064a0cac4b654ff88722d0aa7ec34514c633fc4c854fb86b60dda92ad0b3229249529a2c63926890ade2cc85c1056d53e605b80e0a9ef16ac2e949e98b0627a2909c639231e0dd428c921308b545862df9160918f049446354f5884a1032a79c049008e0b9aa37c5d328de0faa8a7c63908c6117c1b9914e99ff20dc8598cfea9e3117c23184a506ed495692a84bca8d31634a3454ef86565242405c7d7101553b62b783fc901713a4312880b29d14f9e31393e6a9d7109c214911090330d1415c868d060e206425f87730aaa202aa74d2f126260d94246845aa6271894989524f8d1e493aa73c3b108c5539624c84dca533171c94c54e38b8e4942a70c34522ba2da2171c2e305fa0cea41fc20f0b820a7413f4557a33220fc3bb86e50872134c35d85570979536e21f849909061214300910f08c152463218623047d11b628f882285c70a141718627068a0ae423641c9833a07240d9535f850a2ce294cc0bb0501445e2ca86d5222d0b8e171834505720a14236c31f14be4d7c9a542e3863e190c1a282b9253252443eb91d50eae)))) (q (q (ReplayFast.packedGroup 6 0x264a2f0ca6516ee0cc44c9453b8b521752243c4f504b2075424383550a76339a243c259090e13d40ea871f1925121e48289011259112e243856b09e213cc49b844b0cee184c8c28ce10bc201e41bb4677894e19ea309ca351b2d112e306856b0ae6186430d86130c0a0bcc36b86772a9e117c678955108961052aa8c13322e133c6aa7860d0c3213cc1c6848116d6121caa784f3071a07c46788b4d2aa235c42398133191555462788b630a362dc2aa7c07900f60bc2a19c0950aca548a943d54f1ad1300ea198cbc8bc315ac2b2867b231a178251acc0309e22db451a8c0c9b0f361c1d483a71aed361e9438d86aa9f35f42888ceea86732bc2888cc68a03161c3148501243d4d3e1d183a91ab905160a2867705f107c627a81f09ae7356427c8cd699ef1b5c04a4ce1828a15ac2b284a7231a178a66fc92d281124de9c289370c32181422d89578cee0bca49bc48709e2365c6b28cdf09f22d8a496c147029644fa04ac09516e914ee38f8a1c890f07fc243934f05e1139e578943316ed121e67086750cf2139c306856b0ae61864027804d00a6255c20c8487125a35cc49b44e7aa9e338429d867503fe183430284e7120233da273cce10cea19e4273471f8e3e2a9aaa7cce10cea15ac2b285e4aa9b2bc41a18aa6aa970ed4aa35549991e0554628554783fa5122a9ac4f109ea54d2aa2cc2107ca356aaa1c3fb06ed550627881ff076615128d9cc1b196208946564d1983de3e72153c06d00d20a9a630ccd31a320b2c63041bd89e213d402081f5236606f2a9fc4f308fe0e3aa9ec03903c6462aa9dc5a90b5a2f2238dc71b1b1934460d689e69857337c6888225185554e60f98f9c982313c403a80730a8530262788b630a362daa601cc030a4a146c6084c0389e2300c604553789e213d411d953583ea06f29b4ccc726d232c2a99ccdb09f2357aa98c6190c0a54be1d8845ea6d703c49b5552d8c1a13c4302853f03e619fc1da85428dbb170436e552b887e1264244552987760ef458f52bd81be50d23a3d19122824af239fc73f0e8d549e508828b13b551dea3b8316a59b158c9665525865e0ccc42455238da64672a90c6510d9e1b0a910c43924414c662c686230a3e4c648d0453d8a7614f403e551f9c9a102c83f51f78c4647da729d08d210a1014729551d87724be251ec5b71479546e1de9204889f1134867844eaa330cc4a8746dd8b320a742f24447a16e126422386dca7e3167c0db93f0a6cb013c029848a8dbb1b7422f845d0c724d92a14c1f520192bde9178af68dbb126436e5365893244249ef8447276601e41d590f126ca117a8a3c5a5228d40be0a794290c22187481740a9814a02a42cc93aaaa2f0f94203929c88fb014c23e54d58af215a4a6a55158c120c52a5ac5a30d59489619392249173070ca5a47639172449235ac76322b509b62da826c86530ca410383470d6316e435a45578c8e155a17fcd750dca133419383bb2a2a4f8425c86b105fd545610383270d164f842c885f90ac1495617990148d7713248d04559865e17a2183c4d30872155c92a8307106e156435d5513904a1f049f05431887250c2a3cc6bf01f144963259124898f1a4ca3c84c6aa23191435d54a189d252828a8c4e90b0e45443a046e78dce0c12744c5f90bda17cc2fd8e88a89313c42a25295a892209235ac6b52a2217c494a5511a25e17ac35a550f8b021a6a983c649260d35d6194858f040e1ddc41784cd0d4217c4182426d86861f640e28d7504d9543615f821b0639542e1b88462a24b16cc89252338d4a48cc2ea50ab8872134c32390aaaa13133c2c692028a97021401842ff8bfa17bc2ac854b0dce0bfa40cd1951031541e292851d16c9532e0248736a05f40bc36447fd89d2532c3fe93fea4170cac90553ff8b5a4ffa858c4e92161532e34694ca812b02545534ac385c62b0aa81c51d100d529e1718a94a8cf0b8c54b51f3868e519a409c82d1056465c3eb881305ae47caa4ccaaf05c62bfaa43d1631535519e1a48a8ea89342848b153f9a7f2458a9ffc52528912b361718acc95a70b8c56953f9a2824fe255acb0505c62ad29f1d3ff240942c62c590b0940716dc2dc8a02a6cb181c30084808ed304b40cb876905d549ee1449486940f18f4a61927b262527f64fe8345140d4c761049466a1c3133419590e0a2fb1b448be53058a7e425a965c64915454a2e28d8822a1db133c876423f8c9208fa931c3af03f215228fbc63f0b02147c8fb525f8b02145498d8698a42b16dc26a86b2a3b7134c9f188049a470ef469151ab86a21b12895c63d2516530a88fc5ad0b5e28b2889cb550a4a2d3a603c51f0a36301a298d3650a61427e2e18414a0670eb41c7502d86ca116a812c3b72581403606f82aea00f498c3384fdb8b1a133c34f4fd386ea0fda67fc4cb19fd3e1e26592049a4716dc9024d178b56481267fc591012e3e1a612c4cd02d53016269911e947b18f435949038c721422466c6e10d3d207e1c3841690171b2c88947cd887e46aa3b9d27b1f711cde0ec8c248e2f1c5c39b92ca8ebb0204057475b84824aa23acc3b10086013406c91ac8eab47cc28e92148dbb4f0c26f85ff827643c22a7cdc902c639ba04ac09516ee082c57886590bfe2d64179950314ca0acc14289930a9e11045b890bb245e2cfc597842127860cd44f38993165e) (q (ReplayFast.packedGroup 6 0x357c9c182931882327c0758d61097e076465d84db093246746ad83f508361b0c2039351089655148d48b7b099a2652132c6ff0131076664f8d5f04ca0a4c6208d610022318c07585730aca356c1fa951703b10a4e026801118c6338464f427f875a54fa132c01118c6057461090f726a6346c027805118fe33a416d88b283b34d4461041c781d244fa0d7c15d0242063a09bc04d19c1004609b8011035e32ec0ac8d5e835f06bc61080db026e00442b985651abe0fd40ec41b384c20b5c4fb41af826e1c7c0084137826e346c0f381e31a0634a466a40119ab604dc68d8129002231fc07281b31842071c081870d035e1cc414941c7826e346c27884f505960b2466a8d370383091c0e041b3802231fc07280471ab604dc68d8129006e30542b584f10aca13d406681af02060b2c1648cd51a5244349b381c11a0633a46b18c2d0bc6087c03182db0ba2353c568875115aa0f6c132825b22a106be07280471ab604dc68d8129006e13cc383870d0e2646241ca8c2d073235641c78467022e0b6c33b8ce88023356c09b8d1b025203f401b804f04fe1b7c3b5870d192e1d2c62080450dd21cb43a68cd50596040c64f80e3002206bc0d9854b184208946818973038e0bb466587388a9713d4279803d0a951d366ad8c9704fe1d2c62081371a52340c0228d1b025200dc27884f5221a4d9c0e08ce91ac6087c426474b82f2327a36fcd5b0e621b7c149c0d3018e0a4c6818c4119d21cd60f782771f391b7e01b8d5b04fe04dc68d81292312012467481371a3613c48868cd50596212a13fc395074a0e6436f8d5c828b205c32e41418e461c248d34137993e050468181f119d200dc02481370e5a0a4c0ed827f1976049c6ad81450e96354439a826302fa310239acd5b0e6a05143a6474b83b60124130874d0e6b1cd46b242f987ca027213fc19b0282340c0f88ce905f23544130856b0aea09fc2b985651abe0fd44b281d982c6327c94f8c208283076465d814105f305c464f414183b232ec0a08c4105f2308404081370e5a07c467482930dea15ac2ba8287257a087c04c871f82c6357a0ecc14118820be46108081026e1cb40f88ce9052601240a286f5006e049c482815519aa07648c542f985f21d6c64f42f989ea13c493b8cd503e233a409b872d1a6e4d2410f9337010a327a0a0c1370e1201349c28cd5028232ec09382f9007a020c89f80e3150234dc166815702050be601b81f119d204dc3968293270a33540ec81450092050465d81270dda1c946108155220d0a4e6ad84f109ea034c06380cd1a0631046108a8124ee302469b8cd5043e4d2209bc1f1006e33a4024813718fe047c3b281450dd2356c06980d11a0632ec0a0c1fb028105161ca84f11006356a09bc137052a340a09bc1451aa204dc0678ce4826f33a40ed8cd1028a3544024874b006e0be466f813719ce1ba209bc289026e013c27883950e3e358c0ff91f50cea01f42e58041007a30ac1494cdf828a35446748049006e13c467386e9072a1c7c9d68d6285f304dc03982f919d205146a8803719be358c38f89bb19cf049c672c1751975337e33a8d6499a305146a88ce9052a340c131817f1881200e1d28c2d1aba19e49d6429583f6200a0a2c13719d2051413091ef1a050516674874b028a340c0ed8d5b01a6359414a873589e2172c2e88d630cea14fa0a2cd6503f633a4024803710421cd46b1814503be357409586e91ab6325e06880c7197605cc620476583b6077c68187651ac526ee02481df0dd11d962788d650cea4d020e3cc6318c233a40e38d29038a33541658972838f071c16d82d718fe35440bd8c9e8e7314746b1473589e20e5438f89371ac51c7e1ca934f073a1b7ea9f8d58838f07746948cd5033a071c39a87650dbe32ec38f873918c604a41754739826634a466a86df19761c7c0ee819d038e1cd43b28c7f02460baa38fc2cb0e3e04ec63146df9ab603440968cd5033a325c0ee804909e2071c39a86df072a26ec616471f9a5233541658c63033a04cc0868c7f01c60b6c091871f0e72044a665c65909e24d046b24c9d867605dc18e4c0981064cda540c083014526ee6b2893783fa17742a14905aa6e54d469b821f02b6026238fc1dd05b6071a33ec345140119ee5a781ad13b5184e47491e310e1178630686052a5a19f2243c51d1375112e309848706822874225856b0aea43a4694827e889750cc2f08aa7090e15d4278856509ea112c16b871f19a23394540867a8e3f1c7ca19833a889750cc2f0871f08960cec68a471f8c262874480894c8c272a9c24383410aea186c1a18af1120a2404496831c8a77175489c950e890f2a9c2438a1d126e1c7c30984f116c62ddc2c38289063e1d0441687ef0a76332c5b8453b96d6302429d4c6189ea07bc0e8494d98c201442b58575069a25346304937926e2992630c61b19bd24de2ba856b126e3e1438f86130896339c13f8283193a43a46708c6099cf0d3419d4ce1807e13d4279808b01d600c2669c30b067528d636b8b70926f121c50e471f89ea018c27881c10e3e19ec669471f89ea018c27881c10c261c7c185867b19211c7e3098063066d19de27a93ec8c27184c33b8d328cf729946888b628cef299422584f50cee33940e890e900ee33348788c9a8cef112c68a82db18fa05ec64d46138bc2018c53289e7065a) (ReplayFast.packedGroup 6 0x6cc61b413789b64dba083c2930116136c008829301164dbc06b804d0766042c27884f306ee15cc2ba861b0aca04ec09b909d07f64e8c0fc8063193a093a045c293000a004461a808b0766042c083811b8cea5502085c4f1126d041e0088293000a30d4085808b076618643028107289219cc22f4107996632c40f38cbf01a6314c094803709e613c41d98377009a010c2b9856509ea07cc0fc8caf195a3614024811b19820fec041803101c6041c386870f23124e4487f82db2a7e31d208dc48d26dd042e27884f301160ecc1bb804d008615cc2b284f508ae330465f83fb074a0354041803101c603a40858c75213a4d9c09281d703fe07cc0fe8cad196632bc658803905b6034c7bd408b8116115c26f408b998e32fc1d38c530236306c066841f011604a40958cb30eb23302045c2ed195a331c0f280390086323c39a8caf009a13d4279808b26d600c463a80e31ef60b7c0be8cb8883f32fc08d8c1b019a314c66383a705da32b40f2804d008615ac2ba856526d2178c8d9825110fe107c9b58c75085e058c661441f983655244b1411b98a60134021811b023e128c63a411b809a13cc27a8043010600c465f82ed083e034c658811b04f2122c251d36b191d122e65c8cad0e6a32bc0718c530c3215d430d8c7501f60b7c3ad92d7196e0c54383872b059a4d240818327148d046e39a8caf009a13cc27a8043010600c46298cad0c32186c5418cc3023631d407d875b02fa32dc65c82cd02ca0b7c4b4411b8ad615cc08d945e883f4f1c66382ed195a079401c8cbf074e107c37687a70dd21c2402684f309ea010c041803101c6314c1eb936f020e36143ac93690869107e30c86050096011c65e8c75075654fc22f42ed998e0134021856b0ae613c42b284f509e632fc1d39385196607ac661841f18a634a41ed8037025232c49b485e307f6034c06a80830062038c2458cc105da1964251929112a2121c4a244a382ca4e8c1238cb685db0ec465f8cb101a64da466383a700860bb424d84ab214a01f465e81ed0096300c298448b9966331c3068605091a196c34082ec883f330c9c28cb3198e32fc306857309e2159427a860508ae3304340865b05da49dca9b8c1b07f632dc0b383e5132d0bb62b5856526d2178c5b64293800a332400884dd08ae0f6c02185730aca13d427983fb1896013404180310c32186c0b9816f01f502462b584f10aca14fcaa385e4800b024400241018afe511a048c091002102ae6be84051ae100160028011020202ac1498cbc85af15ac2b9841a815702ac008856b0ae60b5c2b9856b01561064278801105da0ecc30c848b0a8a131c09a81430946107a263c011076613c42a1885909e60ddc2b9932d2139122e055856b0aea07f40f98d0519d60a04131896685db02ac2b5857305da10646b8856b09e215944cf899d0a3614744d089a308cb1b5c2ef442f823e521220fc1d913310406002810087b7186427884f30c0a54bc1bb41018ae60de42b580ab0832260a002c0050202323a149c0ab05d90406002810105250bb62b5857305ad0a4e00882ed221e0f6c1d88ca1194632a4202829287b715cc278856509e6550a176c5730ad602ac20f857309e2159427983ab2a85040605580110ad615cc08082d78836443a080c00502010a5e14b8b85099a2dea14bc4cb099e2ee2080c011012232a408084570527186430684810c36181426385730ad602ac20c8ca51942328c653846f018e2e9c26582972566003c3d191c901610406008809101b6011427884f326de0ec41bb83d71942328c6288ca7018e0e640b2842d19361e9c3d187ad0e5e47249d3803700fe003487580a3043e091c64a8c9103c21194080805c812310048878292800b02ac008856b0ae60244002841b221e0a4c30682d701e21864008856b0ae602ac042841b221e122c25f80db014a26e4031804305da0e5421783db089605c4364442f8c1a03c430c848b1372018c6358d6f02ca351c3ad81711a1a02ac2b585751aae0a0c1338a2b099a28921edc6470022443c0ec8143091a183430c848b0ae612fc2b584f12352134c5d8891f09b6129c31487bd176e4c2c5da43959b1635b423a8c8685db15ac2b980ab0836186425f860d123a2e9c5d784cd18d2362c6bc8c87101a1c640b8892d0e061b246aa8afd25ba0d1c22542d7802215cc278856509e654c4aa14293852635ec2028d6e83b332240ec846f08e232020eccd6b08ea3212002c091015600442b58573198a106c65f80c7080e443c65e8c53198a330c0b18165183632dc3ad80f118ea11d4a1d910f21fe32f462986190c0a117c24c84a7000903c602780f10a95045e339853e800b2eac2788ba901ca047c279837707ae2eb4002851d0e1a1c646638107022e55041748cb2800b32fc2788793000a10bc0eb854526d1024604885ff1989024600881d90ae602ac2b5841b221e0a4c22b86190c1a443c24080eb008613c42b284f509e6360c6b6846f1756247489f809106ee01ec1d98d8d0a22074467941d981d618342b585730c3212fc0ec9353010a014c9b28153082a0a4c155891d123e134c22541d98ae6004422b80ab0ad6159420d83fb221e0a4c30c860d0022443c24081d88527101c2058d6883b315cc30c84bf1666159426584cd16f22e1426992f308950046306856b0ae618642b2801118c6))) (q (q (ReplayFast.packedGroup 6 0x122e2c3858f10f1107e46588af05d2256a1edc3b7249d099604080c104ca1d72190c93109a624e2176c90b09a62432175c4e90fe21cf47c142939296135c4904279807e010c24c845c83e318d494441cb80a201342bc856f050d071e1d594fa8363051c160940880ef01cc03b937121d50676063849283231a3c34a833a82830b2c75241178c9a1d2208ac5250b56161c31e918310761e5c8958c712621042e24684dc81f703ec838840520d903ee205840720d503c6040896f12fa4f441908264811700141b2938280ab0154002405784820cfa02ac3650c0a022a009ca89098e03440858a81009a1cd469e8cef0026328c27a84f124ee33649a98c672692087c954401381a2001427a84c709e249dc66c801309f235f4085873519de013401e8083227e038c5408055017e18342ba861b0e561cc4386805719064b5c07d82db1aa6347c13c882102fa02f485f831b251d015e69e803d01e1004e06884f5098e13c493b8cd902161cd4677804d007a020c89f80e3150234f402a80131aa6015c39587310e1a03ec64180f181e2071c60e8c67059a040a07dc05505be4b5a02bc19d00ae06c410f93368027131c08b81fb01a213d4278927719b2042c39a8cef033a013401e8083227e038c02a8057017e186430d827902fe49c40be8013190603ec10f9105036235ec1d6872b1aee1c4c2388114822f0344263810b0e6a33bc5408d3d09ea13c493b8cd900aa015c68f82c714fa4e3c396876705d64d840e28d5304f227d202cc19d00b2015c39d87330f9e072c9c782e90a5d022e30c84628023192415c83068013518c089400581160044149845707b615cc2b283fb0a6205040f880051afa343c0c881e71a5500160f8808b001200140f581e919f500261d3839d091635a2002c2ed0a62045c004800485db0504298856500220a4c22b83db0ae60fec0028117024e00dc04583d7083e0bb40ac80f1074e342c38d8c8703d210d4023856c83e3159404581410a620044149845707b615cc1fd8005022e049c01b83d70a9619d40c883a7095612640ac90a50e3607c48dc4191822e00146c6819102b2012c1cc85e08ceb022c27a81d703a229fa2f0c117085e32ac0788c8a895712ac2b58565011605042f1935a8323045c0088293076200146c68d712a7e06422a5c4ab052615ac2b2808b0282178c0088457000a0bb49ad8d7c8957129c1494141852600440a086792a810506298856500220a4c22b83db0ae60fec0028117024e00dc1d884f1095614fc60885430ce6126c2f081d703f242940d981410a96107c0ac87bf1a4a336c6798d6d043e0b2c1cc87368a97001408b8127032e002439183990e1219da0a0c11700220a4c22b800505da347c66c81410a9512ae2988005022e049c01b808b00220a4c1d884570ad613c42b285cb0bca19cc9d0854503ae07cc255910f036619d438586ed0cee0e641768d1f234e336233bc117000a35b466b8d1d02b2469a33ac531000a045c09380110526115c1ed83d70e4a1e9c2a58435073235b40ac81968a9714c40028117024e0044149845705da065a298c08b000a131e06880cf1a0d12ae2b9856b082a122e008848b0525045e0088293022e122e24c90a4822f0014008829308ae15941ed857318ca0fec245841f01e2313c09083d7011631640678c670732045c21a87ad0e520652245c0110526115c1ed83d7000a022c62c80cf18ca319c1cc8117086a1eb439485650ae60fec0cb8121189e03c4628411781160044149845718b213c42e585d118de045c636408b80220a4c22b83db0ae6159404583fa83234f3c645408b81161d6c002819101a2328a0c8c08b0eb60044149845718a200442458005008606440268083227e038c9c0419181161d6c24581910a6230cc63984f509e249dc008829308ae037402183b1235a022c3ad937d194615ac2b981392a7e01f420c81fd03de324c6508cab080a29b20c8c005009e131c639408b81ba13d427892770022122c14983b1000a010c2b58573011606443ac91ad0216013c0298419095614c46408c3118ee31f420282cd114914c600284c7824e442c33844ab800a042c6bc93cf1905128e1cc918883230044149808b0916001409384f509e249dc22b8ccd02121c243918190820f442c084408b80220a4c22b84f509e249dc04580dd09160ec4002804318ce0344083804f027254fc8d6807d18ca316c0eb804b073204b48c54107800a0044149845718ce034427a84f124ee31542458c4f020e333462d8c6103c6315c16d8768820f001409080110526115c63380dd09160f6c1eb83b100861d648d6805318ca0e64083448b80220a4c22b8005182e107c3ad848b18d2057c62f448b800a05640ab8d42883f00441498457083e00120f8c1f10365107e653815918a10bb66bc815918cd0a4e002818b09bd071e02781c685230e9421691b7092107660cb874f052106ce025804919d504de312875481370f9404d410b81a23112083cc2f18ca319c20287ba811700dc01c8c54802715ac2b984151505001600882930116041c00284db0c1a18640b9816f090a42946c381d9194a32846398ca9194604944638013268d001600282930116042c09b411b89b6117a085c5ff1865041e0458293000a0044083810b02e230ca085c3b3021630e408d8c3b0ad615d461f82832a72) (ReplayFast.packedGroup 6 0x169410982ad04a104561a386b0806700f402183f7007e010c22e848d0066045433b86ff051a09bc0e685ab0082245c31186f3140e1464286890e822b045431c86330c4200cc0e6803f007a0104021845d04f2123412e950f063e0a341478917115a53547e1933111010a3e31c8a0708f2243a146c03d00860fdc176425d839a20ac41287d72142097431e93130642530a12ec1cd0b5624d47dc893c822b18e43198033039a00fc02190d308ba09e42468115104a0a34850828e822b01b42e5806f0c6618e42a48621007e00f4020950f29ae0454a8c816702ca1c2c4554115a45e2152019c1cd00d601a4036806f0066097431086330c72535c35d84cf04f22174869884910ae216c42f886309ae045212ec033039a16ac33b825d0e1e0a4ca6b84cf10b90a4e311826f1279097633b86ff125e1aec31588a68067209485080330c420f62019c825214220b43f781cd0b0216ac02080430066143431c947f0a321bfc33b859f0baa0a4c14583cd10e900ce0198825214209741ecc6ff0cee0a4c8b188bb079b07348b185ab098d0a4e0e685ab05ba223c387889084bb2094850882d0fde31c40e685810b561a2416e8633110a22ac456852525e24d2c2ea85d307b20974a504033904a428401f8043083e0f3431c86790066434c22e8279091a0a34147c935227a249a146c825214220ac3eb81cd0d5e01ac034806d00de18f4a619313052500ce41587d7105a1fbc0e685810b56172c16e8033112224f442083df0d1e18f423385d50ba6197432f828d051e109c34bc131222119e620f83cd0c7219e441290a110561f5c0e682dd22c6224c9f988968cf307342d5870f079a18e43038601083e20b48cb88bb093212041bc88c91186540c46243cd904a42840e685ab05ba1bfc1e643df904a42840e685ab05ba0f7a20fc825214207342d582dd007e010c319938b079b19dc1e683df912224bc8b184c6879b209485081cd0b560b74387888f22c622ea0e6c41f039a09e449941cd85ba107c44a85b9039a1a24323870f127619dc8698639124a250c1e683b9227a21f4858883a845f0cbc2c687d30fba1e2c3f88743105608bc1ef9242883f19e439481cd05ba107c4428869112606b416e8869110a1a5c01e8041108a0cfc6ec441f8e521c6c43c886b083e1d0441290a122c621b238dc72f0e363f0c41290a122c6230a397c06b00d201b40379525040a16e40e6868900d601a4036806f0e8245444168c710e5e025c1ee90af10911cbe3a088252142458c4168517039a08142c6822f035a226a394c1cd0b1a1ca436f872f101e227a397c5990e5e0c7c6968213119d1cbe39786df0b721ca40e6858d241e18f432386491176232401f804327151cbe314862b0e351cae26794d88e530b74444834911611c7e33c88e88d63082435841cd91e2073446a471b8cf222aa385cc8d1b451b7e16e88888b130acc33a45598b2e017a285c5ab0ba910be023842e85270a4c49842dd84de0b72263d13d116e3ee486988be8917164c285441f8662210a17fc5ab0b0217a217bc1f111d10b76245855905fe1b7c31c8589129206b416e8867012e01ac01e804100da0bdc20f8dd685ff1c2c26385590c420b742458591043e477434d882521420bfc47290d304f2236489e88dc85ff131c42882ff119d1c2e2ac86090916087c2c4833f0e151c660e8827c8e170d348f445598dfe19dc4728589098e156416e88dd09a6449c47d46ff807e010c21f849908c1122e036806f098e15642c4871b05ba1c642458d810a921abc36c870b0dfe1474292894e8dff250c28f894089171c6c441848b10f2188c26486bb10f6147437f915e8e37010402186390a1e167c43847198082010c38c86390a1e19dc2cf88768e3316242ac82dd098e1abc036806f10e2360436c85490e32239486988d88e3318f4385868f04f21c641e689310a4a24ca38cc9490a4a25621e6d13d106e1b8441d87ef09ae19dc31085b70b1a17a48d0831f099e50f414483cd10c119de01f80430882118a2c4c03f00861174246863708c610dc0f882852a5619dc2ac88e511d223c431284e9098e18f43448a072626134c40a88a725f622ea2acc2dd098e00fc0218279126a15644a381f10c7219e44ad846316da11042d5870f1279156613c893505ba131c2ac895b050a19dc5b6893d0b560eec90284cb10c5156616e858904f224d426386290e3236044408559180a24f22acc279126a191c86989270b6e135c2ac88ac8e3309e449a82dd098e2db42d5870f127a434c49383b908424be44a9470f8776132490242dd807a010c16e83f7122d0b76020804300da01bc16e8479121e143433c85468de718f401f804308ba09e4231848d1216110432e8773121911e601e804307ed0b7601e804307ee189427484c70c7a1c3c246849905ba20544129313122a3604142887312363f0c45142dd9216131c34490a10f5244f448390d3121a0bb421c84790d6e1bcc16e88b48e1f00fc021845c859f0ba415982ce8e1700f40218e0b20f20f8c84746ff905a204c638886d23c6226a36fc637115d1a3e49d8525127119e602080430c72164c2874677888200fc021863708c519d627491d2898f131c48045e18b1a2332263c4c71a4115b62c0869e8a97168c19b45318c3a118a263c03f008612ae300860f08c5124e05d923d27d1)) (q (ReplayFast.packedGroup 6 0xf7e3678633094e0f7c86a41bb8076167431c83750376410221ec35122d50fae47588f911ea0fac369938910dd0fae3698ed9006a00ec14288ef11a616148a988e709fe1f6c3ce83eb11ae434c427843d11c51f3e2cc86d71d7214f469744ff8afe13fa3dec683286a179a1f5c03500760ee42c1842107d51eee0cc819b00f91ece411914122791ea62c1842128dd1d4e32993168a0300e401d850087df00d401d83bb09920fba27fc0390076146c27f41bb806a00ec01b837505de37ec75782470376009c015875321e51e7e266869f223205aa03dc1d303aa01ec017838c8f23192c1bf85b309a20ef421c879f0819006600c894c8ee70064496453d803214f223ec01908f9113e00c844e8ed700648a74769803243d23b3c01922c11d9600c90ce8ebb00648bd4759803246b23aac01918511d4600c921c88930064224436380320d8a256c01909591d3e00c91c28e9b00643d9474b8032467a1b7c01906dd1d2600c909a82a300640a843c580320f12221c01908851d0e00c90f880630064018407d803201f2394c5b90e511cfe2648986844b37e41128f9a8e7727f41a4834715251ce631490d68c2b4f9c30a8814850f16fc8ba80bb0af20a0c14391b5053e0a841c390e5033204640c344af833212ba39bc5c5039d044e0918112857700e415d46cd8b5e1b32245c04b0915141e16f8506835f03240d743078c8e0c1a398c03929951cbe2bf93fe8e53191c8ed471f8d164c7212fc42104bd0676022819c8e3718aca8c470b87864db2381c62324bd040e08f810280d30eb4034403d8ca200f237fc351205d1bce2d5911e85770ad415d46df8d1a50da13dc5c704f51b362c293008d631a1c712468f8c4e4fba33cc5ad29e919de34394688c43189498546158c4e4bea309c6271ecd180e34994008bab00ec900458b80a233d22b0c583289d156600c83b503fa470a251d3a92396063a139c1e704e5040e0728102891703442514381823e039423a8381137d0cce24583330662271a2a8c32b22350b4e2cf863906ea0bbc0d481b705a60ff4a5b454b866a34021fec01906ea111422183c5013e0ff224dc43f09360f622a2c4cf2341131690c84c5078e4f7c906919b075a43f41fb84df0b4a26e211bc249046e104a283c26103b61c5a263c04313822fe42658ba48087010c26784c9135d122e937896c88f324fc43284cd12b90e0638187910162003c1c0441f840a0a2c3fd873f045901d603a80730a8d0fe632085ad06fe147c289860308190f7e22093c30bfe117a1eec0bb0b8e0d348fc43d98c66117a1e6c39f074e41ba176c037006a368216ec43909a21334991425f877216b4206425d84ce098c7e042559c5238841308e3a8457194c319861483e31614102828b04550736014802d02a506b63bb91990dca20c425d85510d3d01be1af93dc80db006402790da80d311fc952802d071d017e16c93628087265c2668b948083158c2b88254807f1f648ca90a6807b1b3c8d5401983e2017c00c803f0a3200f44ac891b04ba252428d8954807b006446a803d10e20b74444889f007e146412e82ed25d623a201fc05f11e21b7c00c889f03e216bc47d88d50c56160401e8871065e0a2c29d403d85ba01a4036805f055a07c40e6806e806741a41358fcc803b134492440198066236436f82ed035a10842c1889f007e010402186870c56006434d8699003a0f9c7cf82cd1d59007601f803d008236ac1668dda803310842c185bb00d200cc00c82dd017a0074036882d104a1fbc2eb825f188652cc12d81cf1c3d097e210858305ba0074036825f04c652cc0e78cec85d715e41fc403380660bac48043218686203a17bce2d04c63eda176c05f11e10bae02f88f1045e06b444f82dd11ee222431588b105d250bc47642a78c4e50ba117c6510d9e42fa037c33b2879017e02f889e80d710e425d405f80da01ac02f82fb0e3e23dc117806d00de13dc2a2422f845e23a416e8889003a01b40e788ed11620ba4153422f8082010c24541ad83e223ea02fc1f111f6017c0f8803312022354366855880bf18cc01986df120201b434380430a0e07c4366865100be39cc2cc851911d223b4438861309d206b42da8205045d0a9e0e287e284533f9c6f482291f1d0a362a586a684df15fc3fe426d841209b20a0c14120160b3474e41f184de07c2101c1c5224903ee07d8e411c86100c71f41f185ee080c0f882dd00d601a4036806f051a225c42382850a920a9c99c888c854f0b7414288950a4a00cc44c8715112200f4265919d0b46381c04b8868851b0a1414684e916da15fc2d7803312be1c5449e868b10c6080c99c919d274a245c2d1831f0776503c440428d840600cc428933912021c54036806f03e20a142a4820305ba01a447288d511e20ab42658525233a3fec2d1828b10e109e63458560840700cc365890080671b7c019827911e216e4344820310e2081414581f111d20b74034806d055a010444f81ad1f1e0a347c5832d10a10a3618f86a50519080e36f803304f20b74034806d055a16e401e80410b4650f48a28251063e233c101930f11610a4e1648e86806700cc14288fa851f0ad494b428d83e2087c16e803d0082010c153889f11d2162c0d682eb1baa3e341db83dd1b1109e601988fa82830b1c0a0425d8082010ca2941cd85ba01a401e804100da) (ReplayFast.packedGroup 6 0x49c44c487986ca0014123824b047214249d9857a86131a4435f83090c3d21ae4358f751d9639d443c8f7890d71744435488781a6221a438ce6d1e9e3b1c4388f5490d721ac1cc8f76916b39b42e88e7a91670a641a981cb00f910be7b8842f1d9522c602580491dad22960f181eb1e89226e02881ef00f9217e4588ed1059a3b8237cc6f91d3a079474046f983c607ac74342ed8df239dc1768e0d1cae3684737889b1cf51be606380d11c19026e060885f0ce21c3437c88b3114a3d746e4809b1c2d22ce7be8e1b0136374a42fc0c110be3842458c2c905963b4a2a1c3b30a8522767368f471eaa077c44e48af84d60992456c081275121660948127023e3b221b5c39f06d514a629685290a462ffa081ce751b9a040c42c8eca8fc701343f148ab817e0304026807c874722646d28da91b3a36c40f5803b0746011c8c548a7914e423c1ce907e914f0e9c1cc9086914b0e9c0f5842e9147228c06480d11bc5228e6e380cd1ea1030645180c1019a031c6cc40c19b9a030470c48a3819203440618d9a913f1b6435f8182894704b4251489d9ea23d5476383a7085d217e02280371b663b3c7668ec9083a04a442f489b81360e9c023812303d6359a081c0371c2e38647088e1b0252011c08181eb074e48a244cc12d0242396244bc353030d225623a939e91273a0c70a8e269123060407a8184911f18a4877488d9bc23a447a68edb1fd203349e7453b8b02188c29d400b80162752445c28b1431222674c8def1c6221647734887818a3862442c88513aa10844eb48858b960a2c00584211419220e02983ab00f903d6348811d0d7e03d2440cdb705f23c0a43fceb521124f3c77f418d824e063243ec0cf01a63de209bceb51cf6396c7458eab01a604da43dc0451c25041e093810690f30e742174361a41a0e2c1b0846290ef348405e487593ba0a2c50942279d9e3da470d8dd3018a089c42cc08110b121ce70780811b6121c61d1842e90df04e408e486d801a2872435ce7b085e3b3a318c59f0c62430242fc85f0ded21a640692690ce1219e1a2834713f5218e431886703d2076c7dd486790c63eac0ef8fd690c707740f581e71f6109d60cf827490c304b4a9e485f83d651c2108c0d527460844414421d843a00c23b7c33902b61dba170c2e9038a0b8212dc25b28592176939896c8013098c004438188160e0242dc39908060e0242cd00701312086205882090af215c42c8e0907c237fa42cc3e307ca41da42bd0751c060f9c84542299ca6101c2018e46844b08a46ee822484473fdc7d3902b0446413242ac1c50e0521464ba834312c9213e21c91ed02d50fa62c187ef0f360fa48ef85d2909b2bbc3ef8aa490970f1489a4849a642170c3069158908f13c42cf857a908b260426490d3130d210e86690a105720d1498343298b1e0ca2420d24522c520860608380855f07d411d82ae883315cc2b58418835f03441f281af02ba1c8439187130dea4ebc9ba481da5f217443d94817884233fa0d2c1a503a1204e78382d9206d200e03c810d0521107e0e2841e8ffb1924322864715791fee1a1834715591fc6a0287688fc7036403e46df9b863cf40b18e668b9b082498743ed8f8e1f2c3cd851723320fb411685cd0dbd1f4e02881f300f9045e159811684e704b413947cd8b5e16b42d48a268f87134c26a89988f3b0d244b2478b8c220c52329c6530f9916467918f3b0ba23d0a13cc32704f10b8632482e084f3081c2c882788e2f16243e2423f8c560c9411f428f86460a3a33ec83709a610e41de87c28cbf1334855464384120d1c1814507a21e51f227dc61f08b60d9400242f180e20bc2235c64122521f5c929851308d6197227bc2c1028e0c5a1d0c2e90c861982148d4e708bd088e11182c7138d08862d885ab147507ee0fd81f7049904de28391d882630b640ca91c702250406292857f0c4a13a44458887020216b409b8a1d0d1218f41488a11077a485426a883b140e44ac63887ef0fee04c427d84fd29ee142c1d081e1044210948f54291826e287431e81010c6e11049178a0b0e5e20043c587d729d104de36587150f3a2842080c4f7141a040450e86cb0e2a1c5c5084101941a1494312863d0b56434c5088637026e282ca0c83650c420404978942101a61f4c63890a1103a3ee432f8131052104de2d5863d0afe222c443867d141e10fc24c845b142a0d9409b86210202508409881e729d51f760b984828fb74284a61479d89ee1e7499c8a0a8f3b284c1dd84dd0932283c33e8a1d0e2e283450a84d108420fe238bc5cb0b86445436389f7142a283c50b85a9087219043458a130a4a18942748659260a0d4450082b922ba202423787e10a2519f61dd85ab1f724f8c41d400da3e619f44fb400b96520a2c505400983b61c5c38080af00160034004475386a248c235dc34724cd16761dd84cb096915462d895108a0313342a843ef87761aec264932487d70eec90241bb87d6167442784cd0376234c2c683ef0f3620b4901889c8377213c28088e70ea613340dd43ef8b1a0fba3a9c84f06622272280c4cd0a01167647188f50c66129c1f588eb21a61104908910f0ea6213c46b88db06fe1674477879d2432234a3cec4cf084241ea2cec8eb11ea129c319921121a6443c3a983eb11b6235c1bf884f08823eb447f84d72432234c27fc4cf2101))))) (q (q (q (ReplayFast.packedGroup 6 0x3861bb84ab02fa1b2200fc0cb0082041c43f824d01c2039c014801f06ee075c0fb81ed10be040a083cf811ba63de47be866d1eed039e04d80cb049a010407080e710fe041c228818706a24ecc1844107808212ac42f80f103ae07dc0f68103813a22c424540f1a76e0aac0a940e7916a089c7aa402f805e009c015837702a612ac155409b8ac652ba03fc44311d9008e26d808f008212942548055043e1a442e590cb004618e42cf9333231e14248c6837127e207d43f188ab00fe4f341188fe5013a0d7404d81970e421c8c8e486f50e12039c43f88810ce23afc43993a91c1d039e3b2937910c9026e02088cd01363d9444482c902050106217804102c236840b38e7680ff136c25284a911561f8c8c683910b96432c36580550d2212342b786bd0b8a1b0439b90b7256e03e415682b100c200c41d1879300fe052c589898f26f2128c4c584eb0c7e039c7278e072122422420380f081cf039c75f8db11c1e545c75a40e7820e039c31388090289128e8058e372096128c82c47939146262c4c7851f1f02374c7be95171c350e8e1d1842f885e056c0ab815f1b5910be6fa815902ba369a1d1c04102c21f9414b8e7682c305949a18dce8083372c9a18e70804712a402a804102c20fdc9e681f509b612942548691255a008c95b807d0d7e0a6c73c416189b61294254804103ea22ac3f183910b96432c02a808f043e1a440b085770f264f3411893b3079a463404e842f032e21fc39186f50e12220433883a31d764ef4758479389b612a4360819482c312942e590cb02c101061c884a50b96432c26d84a9011e087c020943f279a05842bb879308a20c248b683511cf11e4e25586c9231a05f421780c10df109261a8818682c300841248f691cf605846e94249849241540ad8e068ef7149428f8b968aef172c2bb473180423c5479f81591cd1027644c809c8aef15dc4de4391875a0e42047c6cb011d1abe09c80f48ccf04fc8f3466589563482229c2cb0e610c2625f834b039a0dda047c4a909b6023c18485cb21e204cc1eac8c903010c2604785cb08ae0fdc229845909b612a408690f1067600b401280ed278651dc1ea86c106121b8c60c853f26b632aa047c665011e091c02a84db0952172c29f80750c720bbc94f93c711211996252808f00aa136c348833b0cca114422a83090cce1af495b80d5061e0612333c23907e621e2332c08f067614c4332835128ed199625580d509b612a46698194811f255c047434b8b4a0fea17ec6650bd6199a124c15902ba36c2098c4a52195023e04783510675023e04784db09520ceca3b82c1023a060a047c31f091a023c2b185670492167c2d290b719a6172c364853f0c7612ac1b28021069623544788621166a1084592408f89b6129425485cb19a604c444e808e826304c425584db094a12a436485710b8a0bf446b8e788697296c4478a5285fb0e449a28251118a4f34458886301960f3442f802111ea22649ab413189b6129425485cb02624a9c669808f80ea432c128808f041e02f40cad3cd030d04c6669805509b6129425486910d5e0cec109830f256e1af47f2857b279a04c40c38e7901b222ca098c213241a09448748863110e032c17e882706ba0f5c8c7802111ea22640ca887f0e421c9c3bd87930696204c9da8efd1d664084072813091eb22d40678f7d02c6374a312c57f0c4a4c3498941018202284a445c88b13c523ce4e589c891e32cec2108b2a91df16aca9d48ed8c72542c01848eb8c724b62474cf8b1f9e0b2c74748e79dc2400416f8fb491cb159ca32488f94c6295452b888f14b1238e2c0857f16c1237614589cf13be534c4e948d99b222cf244ec67310ed0a4e149889d1d420b2c7cc48d782724f3246ad0291f4a0b2c75a4293913a0b241638e84828300840a082931f29234e2c0858513d1233e603942b180122ee5398a8714f61e4453a48af8c56543a451cf491b9a3db44578e18913b3e4474c82cd200921ee0258049008a3872336cecf07ca19b211dc23b055121de1da918690bf00dc01d80351b51216631c93328a4f3a5442f8edc819f2274065c0cf01950f3629383cd20fa0e5c8394725809621ea04ec8591cae048c737402190ee2d6c5af400781a2172c29f818f0e461c9437a80070a4e0e7c213809d1bf9001e3768049008e001c6da80211da90bb61c7909e8137026c176466d88ea19b2067c0cf1145032e45180d30196373237cc87f1132063c39186f50e12439c44088bb0ce21be2217c0c1119a026c7bc8f5b03d610ba466c2ed1ce9232e50c834315d9229601b8039006a368a446c417075a230a443c887111a033c45285d11d5241849e78ef6914b3aac83293cf1df122367b785d11ed9221e4468fea90e3221c4358870879b0e641e645278a4e14ac2908bfe8a63182429845298b9614fc45285291ec121de29288f2831b063439187090ce23b1206ac0d5010621da464c0d5010602f444f8d20918b4cec9a2910c833b17440ce8e0e821319c408448c38b8622fe20d83cb882e0f2c1c748bb886222c4245818f10fe1c8c39292bb0e5a41ac7e2934d1f41122e068818f0e4a1c9c376848b079922c602388b0916f102c80d4893819e224a45ac8b51ce9221e4438892913b21ac44e41d9819e076242fc67101ca1c1c9c0871301a220347f884751fe9042642f81089133) (q (ReplayFast.packedGroup 6 0x1b2c44f86671832041a0f6c99112da25d44b2832112f5074624684a70d96136c000833f0082041e4c8898f13062614083898a834b15942b983f4833b235c12441979316261c4c187911309063699a84f70439056e0ad8de482ff2584145896482c309ac7d741458c460b7209bc8e9059a0b247c441078c4647fa07cc0470e4902de12191ae805b204473240078ede0ce4a418e5c80030004252800708ae00b48a380b6819705746df402d800e000425284a901f2230c065909f071e00b408640f98952001c22c80010d96129434880f90cce184435f802e81f313cc2b982ec8143167c99940078002170c00380f9013e0f0c8de80a1214a1db207cc0070002129405bd3c71185001e00080070b4a50e2003c4a50952000426d80f9016e032c84f800701f7429425540078b9612a425284a70196427c07d939d02fe001a07dc023049a498c953859f10b1008e0fe87e2800f032c84f8055091a03ec065909f038e217c02085c3043e1a4401182310fc605f48c681d703de02741c7857706ae3c54003829312d9008e12681a90aee2624011898e81f742949a240cb8822032c07040b781f2013400084a7094a12a42e580fb0c0212ac852909f2766503447281b9016e01f2081c98f271a25b207dc6cb00024c8419d40f9911a0002078c3c3278d03564c8897b12da203c4b240cf82b63702065d09f082e50fc0fa87e28193097412a40bf817e0306191833115dd02fe45d832b1499023e0f781a4805f43c4a3b833a8003129c00040238c4a190431f89a8803f08d4122857a8003136c011808f00021164a5a813f278a1a442e5801f21e22324017889f0ccd00be2b2857504a5008e2528001027e007c06c87e305324dc405e401f89b6000409f93c5265e0602001c003003e37dc0af8e06803f056c0ae90548007374c7b481671ef9000600f84a5000618e41b0859f0002136c2548055011e172c999837527e2008c02693c70082094c1268215041e084c44e807f01c602fc07a802f26f2263a05fc0cb131e4de478a93811d5625944bd834312e9008e02a84a9000618e400084db1121007e25280030002136c25486390b3e01542e590cb0a1207d43f18890802b1db405240038006008c00f800109b61294254808f072200540c0402380aa1a449e380d515061af425583f12581005604685770b9614fc02a8f211e2a21f4011807303ae02fc0f6887b002a39a205fc691257204740c2802501e61afc05292b70ed9008e027807d0142008c2e5853f011a15dc790887d1e2a015408e9395005a4a141bb83cd03a221ec43180be811b172c29f8730803f000c00086cb09b6172c1ea8003046a172c25293cb048a02342bb83910952037444d93d30002136c02a8691009e01f43ac81d705322a0c43d8f15003e4eac2bd80a507e20f3407d80bf8aee02fc00ac127002902fe74388611d3902362e584a52796136c04780ce803f1b040c2400389b6023c0208001094a12a42e583910a7e15dc00f824d01c20d2c001802f004601cc08e802d004a0ddc33280bc805f032c0208107031a39a2011d395037d007e26d808f008215dc2e5853f07221294254821f0006013406c937b0fc602343ac81d7053207d499880bd114a00a40128377023a39e4083809d11621be424580c91c0100562e5853f030a1abc08e845501c60f34948400389b600040c084db0002172c29f808f008215dc78a80c1072212a40c285770b9614fc02a86af023a115407183cd270236c475f8ebb1c1e3ad41f290a8800312a4047801f279a00042cf8639010a136c25280550d22172c9998375150a4f1c9f8807f01f21afc0c340018952023c26d801f279a005425285cb0002113485b922f07160ddc95c929f278e14fc1e680bf24fe443404e887b10c6040c08488710006462a000c4a9011e136c00f8023279a005404284a500aa0004050802f25720fc425580d501e201940eb81f703da06d41e280e3021302742e583910a7e0f3443d81030aee21c4449819710fe4a443938e95033a3ac2081c5cb0a7e033e01080cf0206055c0af8eba820741540ac8ea4805f136c348913525821db40a9845528f2523a000c08f0952136c00f8023002a129494f93c7005e01cc0df927f094a172c0398549017e12a49e684db0722040c2bb809d026e065c43f87210e464724384872d02123a9475f8e871c1e3a540a08001275104de7aa852910d5040e01780210b9601cc2a480bf24fe061c1a881cd06ee0f34218809d019e4e6c43d886326ad008e35e86c101aa065200ac01f010a136c25284a900aa023c10f86910b9603749e98235048a226c865929f07ae48bc177839100464f342bd83f3116214c425583cd034e0354078918d00ca075c04e83c501c6040c2bb80151cf63ddc95f8f72820702741e68021019e005600a80fb81a2030c725401588621bb437586e910fe1e9c3998783085a03ec1b385d5002a3e8c75992e32041033e7b48e7b02ca3df2011c0dd253e021426d84a90d2215bc35e85c50d821db422a80f9023a523a00fc08f0046038485b84a901364f3426d80cb049a010402a86910b9622741c8801f0dc6211c31c859f0372440ca5d82fb131e038c07c8863013a4de435f80cf0a4e4e0409b401f81c20d2c85b80410aee007a070c5672475007e04d84a50952007c07081cd01cf084c1a8878b0555) (ReplayFast.packedGroup 6 0x4a7c93593c3039a050c14b81068007000400185630d8e00240b884e2801300cc22b83f70002138c00084a70b9601d42c891cf001101d62e591530a7e1642004c001258a000c2b186c702ee129c1a88341006615f499e8457072204fc2e58591076a01d43e982550011000e00084e302a600cc001856f216e115c0b085cb0002129c22c80f50d4e0e440b780f702120314726885702860a5c94e40c5825204da001c0010d8e0d4406286c30c1a00cc22b85cb094e116407a91e10d4e1a44246815302e203aca5d922f0042000c06a41538b960004253803308ae11642c880f5876a4ccc29f40c58066000422c86a7067501fe124907a8067000427180c5000205d49e080010722054c2e580f5042a0f5c0b2807f234a438c541918f006505962e580f50002054c10a80c511ae16420a9c0c5027200043488651236204742b58496828708a4a8f8e52817f02fc0cb40c58002031427140fb81f6089c73e40fb82b2059207cc1b70a1d0316000807f0282036c0a180f507ae172c0f681710d8a491c9e086010c1e12ac10a839105220dd4062889b0067054c10e88a70452031c21687a3239202cc0108032818b00040f68171248e1b14300860f052203d4255837506ca4f041c885cb042a18ec03f9339245e05041eb92c501ee03ec01b80f9114e03140e981d7044a047c0c38f0883a74dcc0e940c5914e393483f8f01211a3fdc0628380844b08a4a0b8223818e034c71541d3891a074c335800908f208a4310892283db000407a807f02820f5c96285cb0312129c10a825d231e0e4406d85cb0b220ab493081d7114e087479d8229018e39ac01b81ec843b008472a41ed81f239ac21687a703da1bb2004c235001103d600084e300fe000407a8141a58a05dc9e08a8281eb01fc06d84a70002172c07a84a5219621dc29f929f014a49ac8a9859f0526021c19d824e825308a414b40f580024b14253888d072201fc06d84a5253e49ac9e181cd01b6029401381d524d6087c94f8a850b2203d411e874d11d6050479d8229052e04a20e6c5a325e501fe11d84a700024b142e5807f042a4b0c96986c30d8e18041a881711016066c2c882ad055207d419d9330830f174476f413784520f944ca40d581aa041a03fc07f094e04dc0208001274a123406a8230826f00040c3807f274a1d4c96284a70b9605c436286c72782180430784ab0ade0a4425f82f3033607341bb821d219621dc85c8225044623cc4428136843b158c2e5821d249a14220c3c00100fe4e942718001030e094e12e93c0830f0004253848d030e041a0a0c96d0282125210ec5710ac6094c08480f7043a131c42e937920b901fe000807f27820aae271825d82ee223203fc07f04770004271407f800201fc25586c50d860d442b1919d067501fe1b28455094e050c0008391258a12342e5828d06a246ac14986c70c224f3418881470296158c353814f02de01fc19f821f05e61f342e582ab0512503411d90e304ba08a409484c7052e50844ce4129963e10a421390351f523af47e4812908a50aae08480fb01ee058c083428d851a0cea149c35123561b1c308925a84bb229c7808e031d6e41fc84688211c99095642b8229170a287c579880f14cd09262058e48848b10844c14243864e0cac4f242359e023f1c16d902a826f04dc474407f876a151c29f887700ca07cc0d3807e84631234083422782be3a9a0b2c1651ed508760b180fa842b0ed42a381f906d907de0b280cf1e1d07b608f81291dd904de09b8e8d058e39fa0e8c811005a05746cf419d82c605946df41879e6a3d040b38dc482c3158ca7640099fee3f1c8158f011c9a0314091800882b707747df41538042423a076c62f0d5100be08680ed005d04266f48e0b0ba2380a07dce971d82174475b40f7a1163ff42e8909481eb0904a0e402d805a3c42064c0c904aa05847f540f3a8e60cf2067c15902be398a02ac055019e057c0ad40cf9b8e059c7a940559fc23d2c0ae8dde800301549978000810b07dc467400180aa021400083c3019d00063658000819f170c20a841b02fa03ec3644001810a129c00084db014e123419f804101a9015602a80850002029e9d185c308364b241e780a680ab136c042800109521b2c02a80cf278a234c0c0818301760d4419e80cb03d903564c8898b108a47dc4c74055810a170c06a805500d246f202ac4db00020214365833f000e170c46980550c02348415581ec80ab000436588d309b6021425480d5023a03cc19f800700aa224407a80bb062e07b206ac6cb09b602140008181030602ec1a08351067a001c07b83c307f615f406a40f780021b2c46984db010a060c1a8833d000e060405d834101a902362b482ea810b00040e893a3011a04fc9e280f7280e26e404280eb245e09240a940f7811a04fc9e2800103a24e8c26d8180811b08542e584a7044e463c04684a903a2087426d93cd00021efc03992a9010a48bc02a93a30d2206740c3889702a61afc93f81d301c603dc43192b70211023610a86cb09b6172c253848d011a089e44e836c811b463c0468106842b136c00081d12746501c0538025042908763658001067d08564378180819f115c1fb40cb842a033c0658f30842b3c3c78881671b71033e0af80ce83ef131c26684cf0a3e2e420e8c1d108b204fc09990f1094e1a442e5848d09b6))) (q (q (ReplayFast.packedGroup 6 0x2edc1f98bb2837704440dd823516022db489e8623106e1b842a28af6846b2ba411a84d7227a0dfc3d9883b0e8e146428f87a10386097c57c86d9098a0ac211acae90c8e2c0c28483f283770cac0dd8b6d0a7216dc26b87970b1a11341c98451245e2e7a0ddc32b11de16040dd84d7227a1e5c41b86e10ada133c2268393046a11461bf86d9210908d69178ba083770cac3238b3707e62cea088c11115d60444570913d106e1b8438d8a4c822319640dd832b08a204445a984cd046a1f22088c32b0c8e23bc2c083a309fe135c89e85e9106e17bc2f8862b0c521b842b684cf227a20e43d891d510761e8426b86470cc60d14a79930f0abe29dc1bf87b308ee11ec33c85230a420442331cac9158e2aac317d2f50f6513fe1d18b3288a3114485b922f21322ce426b8b6516520dfc27f44518656191c9178537068a2a5c54a8451153d18965f3820b158918865618be48c370b8c55c421d899a08722fec82510862a622f0c2ed17f5102e841909308ea102c78281791ca117563cf8b588ba32ad45e645918d6615fe41b9149167a14c45ab457595d616ac2a4c549106e45242b4cae1184a2b922a4cfb9227a2bfa2a3c6230cbd14e61718ab08a6f16042d59131241e20dc2f8935c8a67191c26684d322c914c626894308a5316343954527865616048988115106e1b843ff450f904a1f04415868708721334a21450d8872134421894308a1716941fe42c38fae189c2bf8525058619d2220c4d70f2d0f461e88441100653c44f9932f24211426198832b149d13ee236931b273113de14e9181107e4fd49e390e911c9058692c90a502c1128e21c84d10946437216ad45505aa11aa088c1110ddd12de34d88250f82133425c84b70abe17f437344c78f5e174a1e2c347078912ae308867e89471b94a5244978c560cc435086b1104a156ca2244958dca20bc92e448b89d61ac2244d4cf24b911e622a912e88b3053c8b4861925250f4e29291e283970f4c1e881cb006111561a0882688a7414477a847120b51146210951c888747148924431856a189c217c68d2a0110b604b83b90f5110a628f87b281db0a34076438d8c1a0e321f5c6470e82161c416882b0bd2465c3eb83ea884f11ac41543eb8a3a0faca8143f38b02188c2d5950f0bd220b441591970fae0fca208c3472972190a1f9c51f100e0fae237865c87cf06c408643d59d1243b2046d0a501190f3e1d385330f5610d21e6c4cb07d501463b883dd00a209220abc15722410f16a4a8157a16a190a07dc0fb02ae415a0cac1950309086e10d82bf034d0f0e6f381631ff10ebe2b3856f0bbd0e8e26694c0871f110c244402180422d74a838b6c871b181430d861909f50e2e29c853700f90e061c5838125a10e2e2df88be85b315a42b885e282270b640894381875e105a1bbc0e5118d03e62cf80f8803f007c9d14371877a4c9a1b6c60f08b5055e07d8f7f02ae3af21b0c6470c9225da1aec66f0cd2187a1abc44107b10d2e331933686730eec2658d16862f053c3a4430da4e649d44e34309866626444f2832d14c500468df801115490bee3248a9885f3159c2b785e485db2b3c1058b1485d72db455082e914bd0b6e04a8ae515360b8c5aa42c994421fec57d42c7800a0f9c1f08c22812315ac2b280910bbd0ac684290970a223f2a156caeb04162a82151ca9705d22952150cc13163a082c56e429793d62c649cb8ad885230134029841684bb08ec19f425585820c343b34253869a0aa2124c29f054201f211dc2a3054a01f211ac345154108c62f0883684531a2432291fb232102d62e080b524a1089e2cb9496844b0e240b0421da2961a7441287c12142206a10acaeb068e285a0fbd1570d4d07b620184051c65074e3118a7883a338f413082671c4506e6006954d10d9068e9d187bf0311065e1e1909e831f030c0c740cd819a0be20c3c68b28f505962df936c82c316fc8de415f8b0651ba0a9c59b1ba1050e31a9232828316a498c4137875a0e32098c3c30ed904a63e884fc821318e43f441078e76041c58d834315b5041e39d8a4281ef4ecc0e390d081eb03d43e1899b09ae269a07ac9ab136213444d240038ef6000a075d41101d613542698bac81d72edc26b8bd681ab44c489b850a819f4f1c8a393a2818b37b41f283e7202d02fe0dc88ea81633cf4789815d1b8502864c9898709a62612042cf331e26057c79e407580ea39940678e5c80eb01d40fb81571e2101d603a8e71019e3a8a03ac1f71e6100ce79e8f1302b2399a016c755198d009e01681d11b72058c72e400fa5ce175a004c027034620a2001d3591735000611d80030002094a001c00109c60004019845700ea129c00185cb02620e4424692c502820aa40428241039a1d4c00483d7245e506c3638171079a050c10e800f017e4132007c0c7085a1e9c3d18785239202c400783671e71002600080750006037494f80091e8101d603a823a810b4d14a14850c80eb129c00185cb026200cc000933d08ae129c0018391010a05bc03a4085a7864b142e582a9268a07341fb8857014202147a140a1a1163c14849908320ee100c44a4085810a15da03ac3f710ae050c58f40038002138c001803308b2115c25385cb00ea0ed410a853f014249aa03ac0030066000422b80f70012506c36381710b21002625380db00024b145418391091a) (ReplayFast.packedGroup 6 0x5340ef8235169909a62fc85f30bf610bc25d423586562cfc5ba82038c82143453241df829a01842f0414d8656053410e81df175a288c3118209068e14020efc4cd0656191c2699221218628a20a6c32b00c22ccc2db8235145e2f5c1048347022a0ca4311863d0bee16342c3828f102a2f4c53488a914f227341779213036e142a056c01d00c2172c32c814d0406282458a8b0f160e16ec26684d1077a30943e386e50f42465c41784e70e722ba4275837f10464494925840d03be09a40568677079d080e0a68ae3029a280c0308548829b01840a68b4d06560a0410184cd09a2437c50e94a3056a2992101c32b159e28e43ec8775232e080c5fa4281977628b421c82810fbe2ada140c4cd06561ddc8cc86e510624f8439c8b8725ee2f0a0a6c32b00c2053459885b70502135417d832b2186283a140ca2f0b9a2ae20a6c14d048608d611a8a1084870cac266800d0f9108d626b86470656430a10bc4d505720d1491b414d8656191c599928d1419018610b8aef042e2ddc10b81570c42085c11a81570ba246fc8908837216646fc03093c3216e48940a689d104860b8c14b414d8ae615e42b3814d0b821a4c14e8f85089e13dc0be8281033e0cec9bb4235842e2bbc10b8b7702ae18840ab83d5167a08d40a243d593fe0b8c520421787aa018410b83df15e22b8c56f84cf09122b821eac21702ae0f7c04a8ae307aa48bc56f43df866229321eac58d14062bb42208ae0842f085c0ab8625078f2a641718b48842f0f540ab809480c31704349859724320f1c301861927ea0fec10b921b00c21d721eac157065648bc1ea84d707be133c19d905287bf529c59543d586560f54267925d104a210c54b43d597060b8c55442b1947a1024932420d94660b8c4fc41578dae0c8a0a2c34702ad044631180af8656133c1ea401d822200745778145015e2f2c5f08bf70a621f2c8cc820d147e5244962420d8fbe2b52057cb4b11f202ba0c9c7cb23322132057cb5716d202bc59e414595de2d2c5b78193028a3484307921916d22cf45b98b2d0b52147c23685830842131a0a2c7cd245e05120c9cb6f0d9e491ca90856f000208320a2c68d16d22cf450d8aa5165a13ac10481c50b060ee4378912922490076088801d03262b8c158814517aa2db41ef8a3126064b121efc62304122afc1a1850085631b3c9628b47065616045a08b451662283c54c83bd057226ca0c9cae307be2d1c0a2c32b168a16a45a28b311692236c46f82b0803b044400e819308462bac2c08ae515da051457044238d9e4b14205cae9151e2b845008569038a1d8a0c9caeb07be064c690860f15d248645768ae108162b7a0c9caed151e280457481c50e0648bc2678ade803b04440c9801d08462db459c8b5306560fca211c32b0b02108c311950f105a465c2288b370b521092228c79f085311b45a844258656188ca87882d232e19042c08b33166e133425b851f23ee11bc28944238b020cac59d879f16a9064e088801d0326108c690860f24320cac5b28b3916520dfc85b84cf21320cec822442386562db450b8aa1245e00fc5944193803a108c00084291a421804307921908a20cac311950f104a4334416879b1056486422d923906ca064c59b8425164d11462c0832b16762cac267842124ba20b43cd902d1e3110a6327832b0572160434382710c46543c4158825219a1f641808193142909c659d8a1916ce08241a182710fb11096267856088470cac54b8a9f1546188c236931b2a1d0076367924706820f7c2118b3915420ae400e8b52884700041bdc6cf09b9083638884e0822304441068b4c85631604311851f0c7e543c29d882d1056465c3f787d70a2a144c2e994550cba076c1bd84250d2d08360888b4b022208345714231899e08c2106c20d168e19141958537068a2a62106c32b17ba1ff455e83450a6d02be1bf85b30c9613ac21c84d1077a14c43e387c50f42465c3d8840f081a19e4411847708f6173c211852326fe1c7c0c38701041a02ba088c11105622dda1f9c4cd06fb3094372882f24c90ac60888b7115e20cac158837d07e610a42c0879f09f62fea214c5810f3e2fd21f9c32b05620df41f9837f216e426436c833b2091102e267842102810fce195837d278642dc91790991746133c36c840a86fb16044778687179224ac4948bcf0c96188c28f853b0d3620b441591970fde1f5c23585150a26174ca2a865d056a0ae40ee837d01a6123c9c942b185620cac2c085d506562eec21c84cd0ada06b441287c10976157c3ea8ab68647129c26e42b1967e0cac5b5837f216e129c84c8357267a0cec0ddd047208611c47774111822206ec5b7425fa97e14c20ddc1110376097c5828ae908522c6212fc1110376097c8d485d1056244f43d988370a3e45242988bf885632fcc60785312192530a12fc1110376174426b825f06fe1b648429099216d097e5698c0e83772bbc47781bb2352191c2c841bb967a135c89e883b0f42465c5b4837f0f664a2c12f8519037608d61918a62837708d40dd833b208d08d619e9047098a2cb20ddd0a5098a18c45ce4111822206ec11a8b6d0c46197c5888bb517de0cac2db84d70f660fac3cb851917d616348c78b92846b23bc2ba85810c8e0cac1d1823509ae44f43cb85e910762fc431487a106fe1ecc5f6825f0a32463c5ca42358c8e)) (q (ReplayFast.packedGroup 6 0x3b626b913d106e4524a1882da81ab16ac59d94990872134c7dc8837229242cc25e8a550abe489a056cb332982132c58f406980d202b488e86d314c20b8c52440ada23a1b4c85b856f0af21554352831f2786052491785ab050a18dc15a833707a202b41e3913d107620dc3f790b306020c141a08553039606dc0a190ad232502be31e8649158102b6a338b3a80d30a140348b71142e18dc056831f064e52d44f040ad967205145a3406980d23b6491780ad27d60c7c76c80ec815b1bcc0568a11141a097c50740ada7d60c7c05640698c6e00fc03480d5015e03b65ba8b3f169a080c5ac40d5863e0c9c68094b513aa275c4f189c304de2772057c6f3015a282c50683b914223e1c50740ad882203ac8624069807e02542aa831f0de642dc1db80ad141e10440348583171902b6323800d225e20dc85992390c860c0415a89ec80d308241a3929a807f18dc36980ec803b17b41344011807e2bbc00e801100d2348430786010176105c44690a508b501a601f801d0022434c0568b4b14362d5c596819305c9018620b80690301004600e803f21a6018415080af00222d2a030c061017645d420b83cb00de429431984a706da18cc253954f0d0102e699e92e10c1e1182030c06105420f543c38aa4815f02e45fc406180c2475c86980af14362d5c5bb82090d1a22f45ef8347225e20ec41b8b6f169623f45b08b6918e2465ca5090b311c60c1c28d914307820efc91285f101aa076c15d84fc81732b345fe4061a1a62ddc5a58a1b16ae2cb41a384cb0e5100fe00e8061007e1b448b582ab09b9010e31190a70d3a1334591403f815a00fc117804306a6348431d8ae915d62bb456f82150c46133c0ef4043807e08bc5758a8f15da2b7c5008623099e46844169197298e2ba201fc32b045e434c056803f06a6348431d80431692188c5a381311689010e690863b06a608bc05c80428263085ca8740b986560834267925d105a20948cb87c105ca2d4c10a8b5080870cac5b680430ada20943e08b2b05ca2d52056c5c325921c2c8de80b9214a04c201fc32b015a2d2454c8a0f007e2c82056c0ad0c460cac106858d099e1a8441287c1219a0b9450887d915350836320862306562ca454a8b232a1e0ae428740ad96da010c2c0832b0d0e2cac50c8aa316aa0b9410485af06860eec3e38e890fed0186056801d00c2045404a40ad803a0184056811521a609b457141158dae06b408a40ad803a018486980ad035a0f1c16d84cd244214cc1a28aa2835b02ec96682910dae12bc1c087610491045614884af094e1f3c97e853d0f7902b60068355065608c40d680ad23ae083410485b9022a4c3c2c38aba835b434c0d6423185221b5c25787cf218d06b61aa832b035a090c16d41ad85221b5c25787cf067a416c81f84d310cd02be2df870b0b2e0a4436b84af25ca1362056c32b141e04542c68b2080c302b457880ad09ce00745a690d300c2507c59780af16b1018650e90d304122a9c327834300c102b600e80ad15d6434c55082b9068a2d4c1838b46815b00740568ae321a616ac0d688370dc22b94266870f243e2b7c8eb8ae6835b16ac11840ada1a616ac056832b0bfa160419581150d3e1ffc26684cf283e2e22056c647035a0e8ca0f8235015909c631e8647161909b6572854715d908c67dc8ae4842f20b48cb82158b52147c28a851303860de424941ad865606b450b8b53042a155c32141ad865616042d5811507462842088c0bb041e4fa420b81c328c102be2668439092a4f82056c32b015a2d6459784cd08720fbc0d685f1060102b6195853316a62c8c118913080c3018419584cd087206b4181406196a6149c5ac401d803a0184368917d258a18ec0568aef14362cf455288d916d216ec0e2915b0fc242cc3ef40ad8da245ac1a0917d0c764b147d685bd015a2b8c1958a0f15322d14136832b1662283c10b8111164102b6368916b06824b147d685bd015e09c42058439065602b41de84d121c2154c3bc40ad8656283454b8b37015a09b693d826c84e32b941958b3314222a6c1408b50815f1b448be860f258a3eb490c80af15c22ba45008a8f15da2b7c0e28623099e44940efc7f30fc102be8be860f24321b448b583410c764b147d681df0656085c31180af09d609c454a8a0b0503071422187d884e30cac2c684cf21da1a844fb88250572433418040af942a02bc59342178d0e2a8c595858d04e1077e90c80ad8656283454b8b3b163e082415c86230a51018600e8061015a077c5bb8b57169646a459e91e52861077e2e0806103be085c58a8b0f160e133461286e5105e139c39c83f3162e2c6c2c9853508c9085e5728ae3099a348c57041df83be085c5a68cf7012a13341958b3f184a1b944178d750e72279c1408b62842f077c0308b5883bf0cac0ef84cd052e2cc410b8a98852f0cac26687c9244220141a286e51aea2a8c4e786d70db90a0629a82b683bf01845998b4109ae0cac19d81df20b508d61a28a9a83bf1b5c16d414d8c5e2d42056c0ad15de02b400e8061029a29145f48bd117fa14c43e591990fbe2b720a6c14d23522d2c3238b3d0a621b9441e86bb143505368d48bd9146e191c2bf86ba815b007403080ad029a077c58a8b0f160e2c6c27383f283bf2b9426681df15fa2c3426a82b1066229420efc4cd14064884a8d8b02829b) (ReplayFast.packedGroup 6 0xba4a2a4229899a45b418f92c50da2348431d80190b8a00f434a843904522db41be8242845310e426685810ada096c3cf882b104a188c15187d70f820fbca2a806b204a2dfa0e9cb41063e1b445a982290d0e29ac5db8bb3155e18ac38d85a90a3e0acc2134187802205340e98351007a08b43a991ab22d60c7c31d8235030e2d1a11ac4cd046a2db41be8b38846b13342c0825b0f3e08d212dc58108721e7c2668a71092e2aca116c011029a074c01e822d2606061e2668b491662188ca6b882d0fde16045078b450e06096c0c3422d8da2133421c822d04863094372882f247e297a121c6d1007a2db43438bc514de13ac91f882b0c262ac2116c4cd0b0208b431182dd046b16043118699105a465c5068b37298e2a5a116c5810872133401e822d05ba08c63158a60845b160401e8a71178e13ac32586b11565074e37f8b4106a21bfc01e8b3303a61d4c8b5831f16a608a65aa86232a1e20b48cb842883a71bfc01e86d1040a2d4c2c08229105a1a6c38d81d28453465c2148b5483b716245b0414d83b62ddc0ed8b4b029a076c21c84b123520dc459e421594360d2455241db829a076c5a68a65099a128c59f41db829a076c10a8b30843b16e41a482b32482534210ac21d041b0cc452b41db899a348c32f862b14a90536008814d0405064e1bf87a1232e103c45c9124829b053400889f116b1053600889f11682076c0c989f1040a44f441b86e10e8205320edc20503b5081e4f88b40840b0c7c19888a1062e2962101c9f116ad05365a7814d1681076e0c989f1168244f40e6c8370dc23f6c59141cb83963f6c5c941cb8ada1c6c2678a68832727c459941658c8e483a080c51f0d1d02b603881948023004401f80ad0202073414286cb0b861b0c300880b0d8e0d04962822f0e2a4bcc9d2857d063e2ba45768aeb15ca2a3c4e98adf1402237434583bb040a0af2080c0ad15e202b40808ae28217134c7ff410182ca004401f80ad0216072c56f89d3012e434c8ce8ae50ac6134c265810082cb02b457180ad15e2004401f80ad0216004436a80ad007e434c10b8aeb15ca0ce456f410b95c64e24106810b0daa2bc421c84d304e2168c3458aeb15da530c41d8839106e31c48a481db0325042e8698ae4815b00fc00880ad0e2a170c36586c3258a1804405810b039a0a145a089d9141e2c845a383270516081a085c6cb0b861b0c300880b0d8e0d04962822f039a0a140858165064e27844f189c3139e53344ef416582ca080c17287cb2332489491c89ce84072ca454a8a0b29a62c9a0b2c9e3165608545b6410b8d964b14117871504062a6c5088b5116aa0a14a698b52815b00fc00880ad02161b542ca911702ca0252085c0ad02162d32103c207045a1cf43e090cd1181042e0568011007e08a4a82810b2712072c5b889e7042a2cba114c011015a035210ac585040e0b9426583bb012e0fb2056c011050a004401f80ad0429072e19b86aa8203022470240ad821602b408081cb042f1684a0c94392746429420b41cb968e2c844ec85ab09960eec13c832700390406056810b09a618f432c81010216134c10581cb1652278426580971e7a501c70241cb8b5653042658a94815b042c0568659078d02b631e865909a602b4080d41f0c6e475c0e590c30202285a056c4d3087218f4a7e831f2186085c52f80ad1651085e26984390b56530ca6088370996452450583db09790856008803f0216085410b8011007e042c10a83230da6085e5b685ab1692191ca6084cb1656278ca0f8327078a286210ac10b0b4646743698b6d0b560854a0f8b490c8e29841478a18842b2d24a6084cb1655059669781fd05220592085d0d3021505966978761095e14f43f8806f02c9042e085828502622db41058aca841b168ca914203864e276a0efc28b141d04060808a1883970c7ca5a830c8217434c0859339233a158c2d180890396159c8ba41cb8b96549c1548ffd1bd205747918f5702de4b320a4ca59051e2842085c6d321a60b6a01fc011007e052436592c515d2072c0ef828516022c2c5028a9106fe13443258439038a44943f387b5021611da0efc71515c9072e00086cb09b9052601f8011050a2bac008803f15c2052409881cb15e200fc571803f04e213542d686b3107220ec638801127d61a2c21c8aed066e16840edc7d711a2293431382c315ce0bbc90981b707f9072e1de85ad03962c6c57d8b0f0842132c0b587c70fde0fa43978b16839716b426a82710d6620ec0e587ef077a16b457a8b0d0842132c39783e91611072e13884d50b5a1acc41b91490872064e2ce8ade82932b94570922f15e22b8c56f84212a3a2ba201fc011007e1b2c962871525e60a140e693a50ac615f418f86c706821374000935f16a6052418187750eee061c372853117b905261038209138905162ca86d50d4d050ea618b4880d313ac114403f802201a401f40ad88620b9201fc285007e0ab45b64069802201a405641318da60c8a056c63701aa02b2076d1fd28a90356369809480d3004431b8069015b0a349d2406980221b4c03480d5066e4fac18680ad16622d0426a905309962c82056c0ed0b5602b206ac63729fa0c7c06a8b31169218f430d83bd09aa485441d8839106e295c4708c710eae1f5c8a482b50c4e12f425c8437099653a459082d316850356a7e831f01aa)))) (q (q (q (ReplayFast.packedGroup 6 0x18693593a3280e018427241658d162dac5328b2f13ce2dc4275832d0111054e52c8b5916a6276c54d8b5116460cb41a4841e82570cd49d24101822e1b54369855d042e00bc04a8221014e040409584cb012e2a545938b29016e1d145954101812a1a2411080a70222040421c8fb9079a481441c8a9514a62cac2ad861282032d2452b8a99168e04045a2411182c229645a98a9b16aa0a9c5a8410b8b72054c2dc809702220a2c0858b20825704ac04a4153968e05361e68b2882570aa4057868905e6058452c8b5313b62d0454d8b55290e1a3c1598627065a549c41c88372226054c67c8fd508d2202208bc14f28a10456324868b138e27644ea89dd0566134c21c84e90c5a1fe42ce41118b5e025c145949e816f2cbc1a48a94814f287450b8a0f14220ce4505409793ce27641e689d4811f053c8e0406b8032045c008835127821bfc117806b011b2d2ca488a63154a2d5c5b48b730872147c34584eb0c2901ae00c811700224c84308835127821b4437f806b067e0ccc0178315011a023c04b408d832e029c046406b86a24f0436893210c221bfc117884924460c7c047809707ba070c05b84cd00d62cac5948703164d02de12f816116a62d548aa8b50812f27bc5078a11141610e40a6408f8da208bc04784cd00d62a545958b2910aa2c9a035c4cd0776497441588250fae1f049f0806b0bde4c0c1168b48811f097c0b08b5315362d54a178b508113025c1dd86cc80df16fc9d18daf011100be1a680bb0ee200bc1ee4043a97a074a017c54103de40340ca4019805e045c0088019008601bc1798b4b14c62dcc55282e921a62d5c269903880df1b644f8827905e61a245a58a6316e62a945ab8a1b05d210e426991631a4e184c41c4043805e2dda00cc02f022e2ddc00c8b4b14c62dbc0d68b69154a1a2450d821521a62d5c21c84d300861544316883702222d8200cc02f169600bc5318011022e00bc5bb85ab0d2a01bc00c8219069a1dc41ee941f0b8e209c0478315067e02dc1db8b571f0e2cb2037c011022e00bc5528b770406191ca5e843909a620dc0378111a29216748eb8b2c80df286c344916303b620e2021c1c5069216c427582b30c8e087440493b10ebe11d4173402f80de00bc08b80110222010c08a8279045104560088117008604ac10681170022010c095811514ad04ae266818724422db208ac011022e010c266923f10561f5c3ab882d0fde18ac32f82f304522d1c54c8b4911b6237c05d87710b0216ac15993e707420ba471a82890bae0b44296852b0256031c8884043808604520b0ca5915360ba45aa4115840a045452f8161015f191c057416184be296422a9492822b081c13786470c56081438d9493104a0d048508827290e090c5084111812a01be08b8115022200bc0b28235022e004434a8161003208641a680bb0ee20f742e3858b03de428c8f4833f016e0a6c25684af082e47bc037868282c3045c0c381610326292a0b2c111022e09c400881650396004408b82691491059600882070e362094850862b0b5616040088205022e05941a08827039a090e3b883dd03de428c8f48281067d07360088341104e07320e5c34d104e29620a6d5132a1104460088117022a04442668687029a2a345f18c0d0c5648fc21c826c829b096c5a6411188762dc40a6834d0ee20f74a0f882703de428c0e58bf517b647a4416864b0b520cfc8cb8110829b299450e8b710e36209485090d3029900be08b8011005e1b6413c8243008608a6266816114c2488452b4161899a18ac91f865f0451010e102827904be081c0b0828f0682209c0214161a5d205845088b5116aa13c42da83eb169d0a3e14785b102ca163c2c68b2308b22752147d0d316a109e61a6940b0ee20f7419f829f214647a2121c02f012905862df8daf02c245649d1402f80221b5c121834d104e00bc51a823516a500be36b801104860d3408b85c70ee21a541ee81ef214647a400c833f016e0edc18f8827017609e414084cd0ada20943e083cb082e12ec03c90a5086e00bc34242818ffa16aca0f81cb105a465c0888b5084f32d64266856d104a1f040358b4c84871b5c08b8243146a09c61378235846a2d1a137d0d316a509b64158ad72881090e1218b4d1532064e0c988370dc21c6c52b4243822e00441218647030e08141348a9b1492209c31583412925061e0c3865f0c5618a48eb8a5a84d3081413487ff104a42849948455142109a61a493e504bf18ac8698a58848700444f88aa704862d6212dcaa70487133421c85810c9e2dac2458a64839b090c8b18a10808707340218243a90e27ea021ca1116aa4a540214235899a42ac3158a5e8453209485081d39532064e8b18a0e830f13342d5870f215618ac529414da90e2d6208bc187029a00441a886ff007a045c69092c50b8a086431d86d116ae08a45a5868b0432171421c81d317962a2c6058ad5077a13442d9862709d60acc0c987f484532f945b68bcd181e10e41de84d10b5a064c3e384bc822f061c0a6801106a21bfc01e822922d62d5c5a58b730d1610e45318a1b16de2da455286270a3e045a114c187029a004437f8b5716961b4401e8b7316de074e21c868b14c62da4275851f0c2a2a920c3c011029a061c8b6831f258a1bfc01e833f03a608a498184cd0ada20ac3eb8b490c4608b65a28a571532) (ReplayFast.packedGroup 6 0x6242cc8379278e020c0218a830012033c1128227110614640fc82110062006c0448fb511ce4004130814c8113058404a84cd001a4a0c5b440778016136c060806b02ea05dc1aa85c100c3064c24180db22e210fc22d860b0c1a02a46d7910e80ab0cec0198f30808717049fb838b256100ae8c0921b2345002600482d910524404a2e4009a40e3f7c004400b80d6111c060806b0286061c099800b087e136c329819302aa120a005c19100d6050c0c3843f027604cc06084db0336194c0c9848308b60e3436c83ab1106443c352804302ee002c2ae835504f6493c1078299253244b407b400b8286010c1a080c1030e04cc03586530db21a9426d848322e210fc0c9845b221e066c09d888306f20bcc31d831f021a00ac2ff80fd03160cdc03b81530ee250e40ea8095044244bc41d88370a2e465c38e80610a3208040d4816905e6002c02a8f1680c34a0c5b38a9f16ca29743478a1480ab0bac0b581f113c6537c4ef40438182061c099806b0286194c36c86a509b6120c21f819308b6443c0c8838d0bfe062405d8413008608cc15440438286061c0c884db071a0304099806b0ca61b64352848322e210fc0c9845b221e17fc0c484130276043401580bb03aa066c441837905e618ec18f80430aba08dc11c82012872146402a8089012a018494184cb164d0226083800d05da132c164405583723cda021c187026601ac0a184db090610fc0c9845b221e17fc0c480bb033604ec4418653018201dca1c804300aa3c6c005c0970996002a02ac09709960152021c0c1030e04cc03581430ca6136c241843f0326116c88785ff031202ec04a8f3705e63ca40b0868900860bac0b580b70516342404440cf87ee506c0678d94832718043038484830f01ac24d806b018254ac36c416b93ee459c50c41659e5236f40b18e6082b318f49654101820205820aac6d908b634049dd81c6829b27fc26689fa829304cc3294143822a01aa03fc14300fd040608084d50129050e20184071c8902c6874827c80c7018c0584129a7aa0bd40bd80ee818301ac06081158932137a088c49922dd04061518b3a818301ac06093d502ea0402060c06b0caa45c409984db0181040603580ef8caa45c206ac6cf05e5030621f850708b902c610985a3013603842bd40afa09e11cc779407380e60bc2053c5c1282901ae013801100d61b2c1a886c70ac64bca04bc1111421023e31383a0810b004403583510d964f02030c14915c900ce0608a4d0656298a017c46f08ea3bc2013c06b050a01ac0139153005e0044047855d006602b431b9339233a15f419180610162454c042809709962ca45298b2b164a4bbc54a4097815e454c34480a701aa297c5a39425012e2a8206ac817227610e43cc87db169102c659c8b3106722c7a030cb3314b22d4c5aa911300c22d3c33d85b70c4e04a2053c68914a62c845928a950c8e025e21c871702d5021608a89ce80c32ccc2108b2280ab02dc5054043939e0d244e14033967e2d344f38b5909a210e499c8b2f102e0a145b84027802201ac0178027008615744f886d30daa025405680b11a02015441d883718e2452401989b902e2018405389db14b22d541e98b4e80c34eec969951480ab530c0a18b548067340405885ab015a157405786b3107220dc3eb914900660d348f486092776029c52c8b551536444c9f34033855200cc02a93eb280d00ce9f58032808727c436986d5008651b42ae8095015a4fac9358033012d010e4f886d3012a02b4042402780d61b4c36a8011005e15744f880d5004e066c0cc84db00c2052c185830f062226e40b790f10d4a02b402180ef201a0abc03281ef034e0e3a077c3c31d25010e14480b10b5602b405786b3107620dc8cb914900860a0c13e92c303860404053851516a1010e05880ad008501860cc819b13e21a9435186d50aba018407793d9004a04740d18253015a3c7a077c0ad012f1b7c0a98f1e80c306640cd86d30daa157434a809724d64f6401283c9015e04741fa81a306ca0d041a680052756169c897883b18e20bcc0568f2b05d645cc030409789b61b4c36a855d0332066c34a80ad0dbe04cc086838d004a06c422280ef017a116c31d818906ca0d0435b82f3107631c479582eb0b56025c7e98060828752f40a1410196762d545b38b49077a2072056c0ad020102c65a38b53167219f489e40ad89aa134c59840278022009c185806b0aba02c49d180ad0f7d02c606a806b0022009c01789f1016204ae99784de814f54a425c84bd099610e45904043aa4e16ac021888b107620dc6389149012e0fec1fb83b706ca0dd425e92f129fd025e04b80a681631b4c17981171066042c075406191164bc443a403380c2029a013c0d5002201ac01789f10da61b542ae82f3004e04cc019812b016205320a9c2a90a820f9a0a6c133030502c6175834d04a602c47858f1d02ba36ea058c88b021602c2019c1330aba00cc095d3a3030101862dc806080673ca4786815d1b79009e01393a3030a01ac36982f302561b541758011069a094c72f888b021600ca095cf0d1e52056473040d581aa01aa08bc1171d363d740aa8df0822f153c0ac815d1b49042e15184d502c1040695a8b3280c3018404bd5270516025a030cb47029a2d4a017c06b00220a14080812b042e045c01780610552029c0a9810b02c9)) (q (ReplayFast.packedGroup 6 0xc96f40b580064eaa059c003106902b600190fa8157000c30f40a98b0253da04bc32b15d902463ce8974811718f432489788113170ca4d90a50af2427a041c98f00ff25ec105897480d703b4035406f8c46535c41587d70d0e16a428f82d50e0501ae31f806480cf000c09e91e6807b006401e801080cb16a4a624057930a135c4c1405383be2762027c6090955013654a8a0b10822c9a009c2b30025010614e80b4805b132489991830bd60eec2fa81ab0969004e1a482e0800b13444274003800600141b281a4800700b400180050ad6159404584db0026177c04b8056805b022c00184db1b1d004e03384f10a7e000c26d83b50121000e001800506ca0694009802d00822a14163404180ce13c448c89130a3a2442016c04d00a610640028365034a019c0328d7d18920f8405589088027000c02680530832013c30686191b160e5403f93651239000e0098605028a019c278808b0006008403384f10a7e00141b281a50ad615cc0168cc71afa01ac200841504fe0102035c4f3026e00141f0806709e214fc6c98d7108062c7a001c00506ca069403384f10c0a051429f85650d5a35e46c58d8d00060f8c61393c7188e0b5c203806b010654ca035c06709e22ef45e0851f177d015e033800326a9004e04584f30182004a020c00506ca30b46be8c8b07c25162009c06b016600141b281a500ce15ac2b984f10026331c65f8cbd07c21054662840316fe2df428e8b828007019c27880031732121c5cf401380d602cc0028365034a022c2b585730c3213c42b284f30c0a004c27184bf082a1264a7884a9094a01bc2e586d10bc606f4124844b1a3201041f080ac808315cc2b58415000a0d9461681a509e201046be805719b1010600280a90f4e1e141b3804106b235c2037c013000a01bc16383e126a6328a037c5730ad6105430c84bf000a0d9461681a500ce13c40378d7d1af6000c5c58b8109a22e4a037c067000a13c403780031ae2364c1ac93b50f4a0d9a02bc4f9250e2e5a020c44b0ae6186425f800506ca13c40208d6f1ae646ec5c740418ae6186425f8067000a0d64020836919ba03ac201851d00ad01be033800509e20f840548b99173e1e9c2438785259e35c2035c0b3000a0d940d2808b00ce00ec2b585730c3213c42b2954b0a7e0ed42f2806f0b961b449d694490896075c0f984bf011232fc6628caf073e0f8405480490f4e1dfc376806b04fe105465e835908060ffc2698b7a8113022c27980c100ce022c1da944903e6075c2b584f10a7e1594aa585e50da2112c9d685cb00de02cc002803b0ae6022420a81b3093202dc1f080a90f4e1e143768367025a0d6468e40b78ae6186425f80ad815a35ea059c08b09e6330c00980b709c602cc060c499206502ce6c585731b1a00146bc839f0ad615946b6841506b2100c06085cb0bc610cc02b87a30a2247246798d190e6a09640598c46818335e42018d8d0182019c24c80010db10306002835900ce13c45b680570a3a2efa05bc0051af20e7c033803b09e2552c1da8d0b275a512469281f319e6012413940a987c210d204bc3e11afd02260028397073e35a2041c4f109ea070203bc001131901d6071811c80df004c65f80d31961019e253808a80cb019c032944880d701ac659812318e901ae090812d18f1018604d824d01c21b8c0df405787320e0c90b843280ab18f497f866080830e7ca2b84348057056404a4025869a08648d14009801201aa00fcb7314c60ba455240098012539200dc1d11fda3ecc1358e2a8017126427240098016002436b82f2801301ac004814309b605b42ff801a801b07ac0ad40098012050c03591090016030400f8025009e0464099817302ea1b7c0b286d70daa040420b838707120a1c12e823b031a00341848f2e804b007c004814309b601ac00585dd0332064c24180df24120094441948903ea140c0e3401f8012050c03591090016176c060801f02ea1b5c36a8057005601bc1848f250202351c6a4834a80570a749368033001a3cba00fc06b001600240a1802b09b6037c2ed85d9026645c40c9860b0c1a0184904942307e2007a006c00d0129002600586d50011009621f845b221e120a004c06b001242f4884949d0676009402085ff02da536a020c12b008100969ef93db02290026004802502da17fc035802b89b6006a012c0250012002c060806b025620cc0208191067e334c19d83110b320944a0981470ee61b5c1798117020216fc3b384df29f2178c0da84a1093a1da2012c009001601ac0a185ff02de05b49ed8daf29b5006e0c9922c801301ac004814300aa006c19f806b0286136c0c9800b00121a541098199033648b40c98483021a10fc22d838d005600948878fdd0149010e0a4849a80370024035804309b6006c02ac13302ea0444a3b401b80d6120c0c98053003618443079477063605dc2b885790836443c22d404380d6032c03a813322e2060430891f12745006e24281930c3a1122004c00b00d600cc19d80550286002426d81990336006c015c133087e120c0c9805308b6443c2df9489038e164c1c585e280370674731400980aa0cec0a180330016030406d86d705e601dc00481731e4a00ac0b08095099613340068b2d16e640f46d7810a8013015419d8143006601ac06080db00ee4cac00586d705e6066426d81a30906) (ReplayFast.packedGroup 6 0x1e0038cfd1a76034c02d8c9902da05e40bd8cb5187a34c46a282670dfa4b72006c491239a4cfa003c00d09be003465a82951a2634ec02d84ef09da04e41d880391a9607f40118155187a03740228c1f006a020402488d7023a4cf40718c5d000e005a024c4ed08ce11fc6a28d39115a1c141ff40398272034402d84ef09da07ac1d38039199e07d403e87e301ba30f460f8045006a4b54040804b00ea1b6a01cc1eb0072012c46b8c98801b0a5468984eb09d2012469f83b102ca054406b8d4b001a07d46718ccf01264cf40ba817318ba34c461e82cb04d60722049c03909d613a4049804b00b21e52024c0df026a0a546898d3b00b60e94083889b00fa338c0eb81fd03ea01246a58ccf01d200e43f6805d018e05cc61e410789da0ecc1d58d4b1a7203a43f5878d07363512074c4eb09d2196c0f583a90a5d035e0f78150809711fc69c804b00b6024c1ce82568153034469d409389da13ac233847f1a720e741c2405b812632d40908c7b024e3174074812f1a7e016c27684eb09d24cf4952846708ae34e43c78d34812732640b68c7b023e17fc62e407f9a7e136c6a6406782fe263202bc00f0b5a160402b85d310021f5c4b693e712e9015e28c85251302463c4c4400f930601fc032800f1322041c4c9400f80fe2644033898f088e035c0078057106e1b8419990a680af260c02b8a3c801f035c4c185ad0b06111c00780570f2d003e18f80d70c7a01fc4c183b90b5a09142c1844700ae28f4007883b05121e6c3f7872f0152146428f8129064a024c4f8897e812718e42cf815f01264c54574412987ae25a44b882e30c72167c05f93f112d6057c049806081af01944c9406780ca264c03383d701ad041e8a6898681af129c06b406780fe015c4c882451306019c31d83b90b5a460c41d87a1081a04a44c24067930a45342538633227a547441d87ef0152146434089ad0d26019c1ab406580ca041c1bd4065848a260c03f898b07ae26444c781410c7e01940198129088e2612032c5830a3e01943d7944a80ff18dc0988983077209144c7807f031a1b2c0fb898b07f226120c6c245130604c403f818d0e2a261a0c6c4d1130a1b2c0fb407f931e264c0c684d509ae261c4c2949d00fd06364c789930b0628f441d87ef26f253da0a2c6e1115d04a64c1837f1315035e21f8145026604a200bc01724f902f60c4818301ae02f2034c43909a601a2036c1ff00d904de09b87ba831704dc1c54187826e0c5a070c13701c1030609b80c082d704dc2854169826e19aa0b2c1370ab1058e09b876a82c304dc3ac415b826e49e20acc1370ea1055609b909c82a704dc1b14151826e1d3a0a6c1370e95052609b836e828f04dc0a84031826e00c203ec13700f900fe1a8803e826f0024429400f8b56003a094d2c7245a11742408639038d042e9b984e4812f263c04b8b7280df00244c6406b801225d200cc01900de01ac5758b6f142e2d942da8aa106860ae4117810b168e195424c843f22e251f40878379028d042e5b6862321a62d4c50b8b6515420d0c15c868d08720bac9df406f80325204042898c803308bc094810b00de2dcc4c88b6900325204a668a1a80df042c094806f026e2d9c4c78a190c9a006419582090686071432a8fd9021e45c209bc12900de042c15c8149142a262c1a181368293188c094806f0b02042c15c814d27aa0d049058148829b04a4085806f010a0526a66896480df5204a0f8085289a26144c7898b006601ba094c10b154a2a8c311814929024f5409489f706822a6c104850112e905260428974828f19340e286b4821708bc085806b15da2ba40358a8f21a625ec5728019099a520438181c51401042e0358aee811300244bd407794ae2a641748b4880d70d449e086d12642183c30085c306a2522c03584df08b60224852816f082d01ae2e1948b010a01da019c73f130100be019844d00d6042c86c839302922d2c46c802f00022dbc7d6917d0c020bcc00f8146805f00bc2704149898613042b794dc805f05b419d802e828f00cc146900280d7434c3678a6329222dcc313801f16d201ac1bc88d90932516a019c033024b04944c840eba55a03aa092c033024a00cc4b641458906064c887920882872d7c52d82e9153904de2c086230656206434d410580120412095c4e302563b7c0b68f228257138c0958f22802b00a41af801482573fdc0958fef02de38ac111813702863a5c7ff84dd10b63fcc24c920c828704ac7f7845709b904de0b7812b1fde04dc20b413d88e20e941bb4137a9ca4292096c16325421072095cfff1fee04ac1cf816f1c56088c20393c882570f5c1f193db1bd102e623880b8824b0c944bd4123824638cc8138405203d048e0918e2f080638c2091c407116d02be0578ee8823300244b64117a9de2642085c5c329ba42ea083c49f000104063469122811f0024142849900ee18dc04786a70ace454c14284a70932123485b8993014226344c78a071311023e00486cb094e023c4f88082811f00244c380090d960a142538499091a26344c78993130a52f441c87d712da023c4ba4019810a006207bc00912c902e609280e5255d02be2398471203d00161bf8004815b1664056402f837600bc0574003800602e2076c00309ed03ae001835c81c3000c12a40cf80064b82065c0030ccd0306001884a816f))) (q (q (ReplayFast.packedGroup 6 0xcec092800c80370aa400d40378962014a018c05f2075007e00f804a8047138c17c8023075d00ae06292572031007e36a806f00d600c43698019005602542d580370b3618d4680831f003e011435988390232002401d898e808b0024050401f80321b4c04a85ab003e00ac23c80371a020c7c00f854b0c6a166c00c86d3012a16ac035883b0f361fbc02289e3131e48bc8698b2b085a2cea022c83b0fde1e6c41c85ab0076271c4b6922f21a6294c2168a5480771f5c3ab93e7261200ea01bc06b0012046400f86d30daa26244c6898f25de15744b040318daa1b4c00c802b012a023ca958133006604640048483131a263c4c583790b56189c01b401f8da6006400f40058c960012017c0190db1007e0048082803b127ca13401b808e04aa00cc6cb003600c400c94910d9e00bc00f808d0232189c5529481143650bc5b4401b8da201bc03580190c4600c42c0801b02320ba41598089064a1edc190882b0eae1f5c168945501fa4b1c6908a148037126400040198d9e00c43658aa30da2006400e8b3b16560ee45b685ad16e6160457680451432232c4c7809700363a24080404596da52040088064803b1b3c3688aa30d9600c400c8b3b245e2d541de8b6d0b5a2bb45b98b6d0b02263c04b8011099a007408094811431006636586d1003100de28f901c80631b3c01880338012040a018c031006e01140b6816f09b61b3c17986d10d960064077845d241a00ca022c031006e0d4426d86cb22de51da01bc03103321b44365801906a200dc8bb813326e202f201bc5ff006100ce019812300122662018c03101aa1b4436586cf0012006408c898b131a26444c789830b52147c31f862b00ae07b480e403186a200c436586910306045499e94770c12184430e80cf0272117a018c17901de002401884de806701147748eeb08de3b92018c00129c100a64b2803301910086048899280372dcc2678b2a802b008402792db04260c6c30882c100360d441a6817700b2005430486950166187406d80a5005200c49fd859f29e100c606d80a5005200dca7880bf02c5005606d82130b4a027c060824f0062136c01b80150bce105c2e440598426013c18d860900421a5430880b322dd013e0b8801b8042036c109926d02de4ee405890e90012259400d92230c3a182493685ff023500de0fc815a804300dc2538020806f137c01b8213262a09340d0805b062900de010804f006e137a027c24d266a488c03081f928d500de10994a9009e0084126931500ba07e401b80590bfe056202ed2ed28d60f642ff831a809f0084109804f00b705c418d403783f21a540754021a62a084ca54805d0a7e016c01b806300421b6481d4063849a4c5410994a90a7e016c0d4803702061b64010801f0286382c006816701fd017e2bb89b516d901760fd922b042652a402d81fb006e1b64085405b8136039a007c00f13010166339854308b900ce019899080a748bc4c3404b811e1372024c2a900ce04aa023c053168d00be38a802e808b043c057403f8c2e038201ac639006900ee31382ce8073021401f40378d2a018a00ec55b003900d61b9818b2959008e0b284dc802b0d6c00a4017876a1f4a006c00d0046114c006905100463bd401a8ea701ca231c0069051074a4132006c00d1ed6005c0118ef5006a3a9c0729381001a00d407d400da0b641340118ef5006a3a9c01c87070e26203423a9049075a416c09b81d71e6a1c1c8e4870d00463bd401a8ea7023e00dc023816f02e238e481f80c725ba4624133800d1fcd00e60118ef5006a3a9c072811f020900d679a85ff09c5008e01a802311ae3cd2011c023001500d6270802382da3cd200bc0d1209900361d383a520ba059482840079a76008c65a80171a6a35040068d3f08ae31740038c7b01ca03449c340239932003469f8035183e12640114035801a34fc00b8d351a82001c63d845718ba039469d805b025a05bc61e4023801a34fc00b8d3508ae317401b83b11a76001c63d804700b605a40b781d7187a031c8528d390732095c025400d801a32d469d802318ba17fc64c40239a8a001c09e8c7a801b34ec06883a5000e31ec02d8d4508e2003200bcd3b002e13b4274836a802f00e401a8cb5015200ec3be80171a7e001c63d804700b60174011804519f9008e0038c7b008e016c3be803b00ba075c00b8d3f0092317409f87831a76008c61e87e3076a352c4dd81e519c6333c13b8fde8047005c69f804918ba04fc01a8cb50f0a1bdc3c0878d0076012c69c802301ba307c04093d702ba3502025c4ed09d6017a024c03b0efa005c69f87810e261e340038c7b008e016c27784ed09d6039436d804b00ba01240228c3d19fa020460f80dd00b2344c0b08d3b075a34e402fc405070501660038c7b03c6077402f8ccf19c609d4698404b806a02a465a4049800e31ec023805b00ba011467e80491a6205f464c404981b2001c63d936301ca044c16f8d1319c609dc3a18fdf1a960794667404583ce07a468992a31a9500d601c803480471df43c4800718f6011c02d84eb09d20eb423e81d700ba031c0698c3d19fa008c44d816103ea352c6718d1300b2333a01cc39f1a7500d603f80179a8a1e0c3dc800718f6016c2388490800f001c0b68c98800f137c09c8007279a3262003c0071a6a13b427584e908ce11fc69c83970f1d) (ReplayFast.packedGroup 6 0x34007c01b12da003c02d88af104a428402b80030b56004c4ba8649230611e40218044801f004400d800f00b500460218012801f25b44c2864700c2015c00180130c5616ac4c58005008a261c35984a7005a01a441d8981058a31c400894751311001600a8005001d0056009844713e200f2009c057001600bc02a400fa78600c40a7800e8003006403780930002009c01140058026000435f8004801b003402b40138106019a006c0550017084c01982f3001a0024001801f0016008480a80130312061418e813309b645ba009c00d00060024005802100fa004c00a8085002d004e00480130006002c010800d05e600cc80a901100fa007c7168029201e545c6f540178026000c0068827001203d401982f30016008480a80f7003e04647e8801705ee05b426d807b090500a601f80790112014c94f400b803e004c0018009001a209c17980330d2a087c12c81b1011a00bc71a82651be600a400594e3016e0a6c94f400b801203d4233800b0332043474f816d10d23bb2014c033001a007c046802f05e6002412c821f1c6a09946f9821324da0c74a8682410496182438c827d03e63f8c03a401f8026000c00688270012007c0b98029004202ec0154029801a084c00f8179063a49b4099801300060024413807d010200e408880f4803f000c004800d05e600cc014803b01ee008400f90148077004c001800d104e0024a58802b81ea002c0178077010e0052014c013000600240068827042605bc936831d0c2200a401080bb22e203d2014c01300060024006882705e600cc03e9015010200e426d928101e90036006834105e600cc0098213069a03dc014817102760434160831b063e3cb4004811913e2006c0459495106e25d402d898f130e1b84159806b24ca12cc032402980520d3407b8009001a04cc1a08181265e007c27040298026000c0bb84df13e21264022400d869a03dc0048013001a25b41a082f3006600a400b8f2c805305d47618e611e5a136c05c8f26804b111c4c3400d82fa017c179817102f602741a680f7001225b41a082f30066087c00f8f631d3e38d400682cd0186063c7cb87231fbe1bd47de8263025608f401d8df2803f25b40198017803616e44c784df0c4e00a2009c00900660bcc81c800312da00bc009808700ee0d3400a40138036008407b898f12ea1ae441c91d50026262a00ac0091326209c00a821f00660bcc047801f2a1a00ac10d94c904b21dc4012804102f205bc26f932f002e027425080f51ebe3f5402781d880575434109821f048e067c04f80f7004240446f5900f1fa203341f282f70df605e40b787ad20263b8c7ac842b09ae06ba00fc2f3006600244c98015014e084c34a801f015200ac01281b101824f1a015d20701ee00847e882f701e22a0a00fc51905e600cc123850507ee00ac04b804c802b029c10980990122023c0fc80150632014c99a809b039e051c9e38009003d0056048808f0a3206a403881b7002a137c246834100120d3407b80331326022ca4a883b107231c43eb82fd00ba500c4db40718426026404886950102023c05a80a70a0a4aac03f831b0c3a0b040a680a500e20434231407f8d2a024404792ab014e0c4c0a980ab02e2045432b407d805e00cc92a403d807a008a03ac5772075015e004811912f6008c03a8691290219544b2805712e901d6004805b12f604644c9823f12e9015e02d83210b0e16344c48057130100d601a807f012a01f448181f500e901be21e806e800b00140374035806a01ba024c5cb009102a6a55806e814f02b403740a382ae01ba04fd17f00dd0096012806e8137029c0374099a95201ba04bc0ed00dd0146028806e812b062c0374039807201ba020c04100dd024e8bc806e81234ff4037408fa56201ba046d18100dd00be2e5802e8113176403740878b8201ba042c5bf00dd020e2de806e81031664037407f8b2601ba03cc2a500dd01de14e806e80eb178c037406b8c4608c2029d33524460b04060403f8eb6014a01cc2bf007d00d603c8034804f00e4013406780321b0a032c687107220dc8e886e10a9a1a6a031c6871f864c7c4124059865e046202bc43f06ea18e408480cb241100ee04c8f2d010205f471a4037863e015a018c447004d008e4c280231326016c4bd800f130e00c44c694bd106e1b843db896c801f00c4869800f131900c60ab80230105003e01b800e8047006401d401b8032264a008c63906ea03e40b5845a800b008c85b400386a2000600c91a500325234362800522d60004008898c80030064a46800100c61a4436284e10c0200140cc8011130a25ec428906720c611bc238905f1df648340014005800a194401940058062018c00c801b0ca2195437f843d00ca1384246800100b22d944c68b3916a61334002406582da0bcc776903908e211d48188391204500c600c8292803700641a7801b0032194432a82f300ee00247de897712ca07144d4401b8032194432a8601246a3f7ca64843d00364b6403b80090061018e00c93c0803700bc00d4055809601840064029891a015200fc01f005100f600f803c80c3007c184405f803e334a017c01f005d017600f89c080b7007c4c84059803e2dba02bc01f022e0c24936897a80a7007c0518241010e03ca027c1e703c23e4a025c01f067d011e24e83870fba207a01dc01f0012)) (q (ReplayFast.packedGroup 3 0x18a002c005130d000601280570002003426a89830006262c04280a3131e25d424c84df03360664023803500a226249fc8964801b015c00180a30016012c179806100664022000c0030002264a001c00d0046000c4c9800d0046003c4ba898506820d344b28361292a20dc370805b12da18ac15988af063e061c4c380691315003e02d800d0046000c4c289930b56191c4b6800f08f2053c41b80370289003e0068023001e25b4315800b130a000c4c986470b56261c050870f05fe260418f8037094e00440a58148801f003c02a4011801a008c007922323d20122006c00d001e10fc626822b2a9e01cc036801c801b) (ReplayFast.packedGroup 1 0x2402d8003000a028c000802300162582002c9750006028c4c780050002261421c8623043e25b402c804b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27019 : (runProg 6 (evenMask 217) (s27019,get4 s27019 0) p27019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h79 h90 h91 h96 h104 h106 h110 h111 h112 h115
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,Z7688,(R u1 Z4 1)⟩,⟨Z1018,(R (R Z5222 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1977,(R Z5855 u115 115),Z1977,Z1977⟩,⟨(R u121 Z2930 121),(R Z6872 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4178,(R (R Z7827 u110 110) u111 111),(R u1 Z176 1)⟩,⟨Z1178,(R Z5405 u90 90),Z1178,Z1178⟩,⟨(R Z2236 u111 111),Z6206,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3102,Z7084,Z3102,Z3102⟩⟩,⟨⟨Z452,(R (R Z4466 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1470 u13 13),Z5538,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2585,Z6456,Z2585,Z2585⟩,⟨Z3385,(R (R Z7282 u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨(R u53 Z2755 53),(R (R Z6672 u64 64) u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3632,(R Z7486 u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,Z7716,(R u65 Z25 65)⟩,⟨Z1077,Z5257,Z1077,Z1077⟩,⟨Z2033,Z5998,Z2033,Z2033⟩,⟨Z2946,(R Z6967 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z270,(R (R (R Z4264 u32 32) u90 90) u96 96),Z270,Z270⟩,⟨Z1218,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1218,Z1218⟩,⟨(R u112 Z2275 112),(R Z6266 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3183,(R Z7131 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z551 4),Z4530,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,(R (R Z5589 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2672,Z6514,Z2672,Z2672⟩,⟨Z3469,(R Z7341 u13 13),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R Z4855 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z5699 u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),Z6733,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3684,(R Z7546 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3943,(R Z7744 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1116,Z5310,Z1116,Z1116⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6070,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3002 57),(R Z7010 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4340 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z5478 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6330,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3246,(R Z7172 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z589 68),(R Z4674 u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R (R Z5617 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2714 u115 115),(R Z6553 u110 110),(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3531,(R (R (R Z7394 u13 13) u64 64) u110 110),Z3531,Z3531⟩⟩,⟨⟨(R Z915 u90 90),(R Z4901 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1891 53),Z5740,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2836 117),(R (R Z6775 u13 13) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3733,(R Z7601 u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4034 u78 78),(R (R Z7783 u104 104) u110 110),(R u68 Z160 68)⟩,⟨Z1134,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1134,Z1134⟩,⟨(R u106 Z2186 106),Z6134,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3075 u64 64),(R Z7057 u13 13),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4436 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1363,(R (R Z5510 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6402,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3331,Z7238,Z3331,Z3331⟩⟩,⟨⟨Z669,(R (R (R Z4755 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨(R u65 Z1700 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z6618 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3575,Z7442,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5123 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,Z5812,Z1935,Z1935⟩,⟨Z2907,Z6820,Z2907,Z2907⟩,⟨Z3786,(R Z7648 u110 110),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R Z7694 u111 111),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),Z5234,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,Z5861,Z1990,Z1990⟩,⟨(R u121 Z2934 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4202 u32 32) u96 96),(R (R Z7838 u104 104) u110 110),(R u65 Z208 65)⟩,⟨Z1182,(R Z5412 u90 90),Z1182,Z1182⟩,⟨(R Z2240 u111 111),(R Z6222 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7098,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4472,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1474,Z5553,Z1474,Z1474⟩,⟨Z2608,(R Z6477 u110 110),Z2608,Z2608⟩,⟨Z3413,(R Z7292 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4832 u32 32) u78 78) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1802,Z5672,Z1802,Z1802⟩,⟨(R u53 Z2759 53),(R Z6688 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3639,Z7501,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7721 u104 104),(R u65 Z30 65)⟩,⟨Z1093,Z5265,Z1093,Z1093⟩,⟨Z2046,Z6022,Z2046,Z2046⟩,⟨(R u57 Z2951 57),(R Z6978 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4284 u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1230 u96 96),(R Z5443 u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z6282 u13 13) u111 111),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3207 u110 110),(R Z7139 u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z560 4),Z4549,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,(R (R Z5594 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2679,(R Z6522 u111 111),Z2679,Z2679⟩,⟨Z3475,(R (R Z7349 u13 13) u110 110),Z3475,Z3475⟩⟩,⟨⟨Z864,(R (R Z4871 u78 78) u115 115),Z864,Z864⟩,⟨(R u4 Z1838 4),Z5719,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z6740,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3692,(R (R Z7563 u64 64) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3986 u78 78) u90 90),(R Z7753 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1120,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1120,Z1120⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R (R Z7023 u104 104) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4358 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R (R Z5483 u91 91) u115 115),Z1300,Z1300⟩,⟨Z2356,(R Z6346 u64 64),Z2356,Z2356⟩,⟨(R Z3263 u111 111),Z7191,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u79 Z638 79),Z4686,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1571,(R (R Z5622 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2718,(R Z6560 u111 111),Z2718,Z2718⟩,⟨Z3540,(R Z7417 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z940,(R Z5076 u90 90),Z940,Z940⟩,⟨(R u117 Z1907 117),(R Z5746 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2857 u115 115),Z6782,(R Z2857 u115 115),(R Z2857 u115 115)⟩,⟨Z3739,(R (R Z7629 u64 64) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4122,(R Z7796 u64 64),(R u68 Z164 68)⟩,⟨Z1141,(R Z5355 u90 90),Z1141,Z1141⟩,⟨Z2190,(R Z6154 u110 110),Z2190,Z2190⟩,⟨Z3083,(R Z7066 u13 13),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4446 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6418,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z7243,Z3351,Z3351⟩⟩,⟨⟨(R Z675 u13 13),(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1735,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1735,Z1735⟩,⟨(R u117 Z2741 117),(R Z6630 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3583,Z7451,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z989 4),Z5136,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,Z5816,Z1945,Z1945⟩,⟨(R Z2911 u104 104),(R Z6828 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩,⟨Z3792,(R Z7654 u104 104),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R Z7701 u110 110),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2016,(R Z5867 u115 115),Z2016,Z2016⟩,⟨(R u121 Z2938 121),Z6902,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4222,(R (R Z7849 u110 110) u111 111),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),(R Z5427 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6238 u13 13),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7109,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z503,Z4492,Z503,Z503⟩,⟨Z1481,Z5562,Z1481,Z1481⟩,⟨Z2623,(R Z6490 u64 64),Z2623,Z2623⟩,⟨Z3420,(R (R Z7303 u13 13) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R Z1816 u115 115),(R Z5682 u115 115),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2763 53),(R (R Z6700 u64 64) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3645,(R Z7516 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R Z7726 u64 64),(R u65 Z34 65)⟩,⟨Z1103,Z5281,Z1103,Z1103⟩,⟨(R Z2054 u48 48),Z6034,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2974 121),(R Z6986 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R Z5460 u91 91),Z1235,Z1235⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3231,Z7150,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z566 4),Z4598,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1519,(R (R Z5599 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2691,Z6533,Z2691,Z2691⟩,⟨Z3493,(R (R Z7358 u13 13) u110 110),Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z4882 u78 78),Z887,Z887⟩,⟨(R u68 Z1859 68),Z5726,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z6746,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3719,Z7576,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7762 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z5331 u90 90),Z1125,Z1125⟩,⟨(R u106 Z2164 106),(R Z6106 u13 13),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3026 121),(R (R Z7033 u64 64) u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4372 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1311,(R Z5495 u91 91),Z1311,Z1311⟩,⟨Z2412,Z6362,Z2412,Z2412⟩,⟨(R u112 Z3298 112),Z7204,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z644,(R Z4695 u115 115),Z644,Z644⟩,⟨(R u79 Z1595 79),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2724 53),Z6570,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3550,(R Z7428 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z5100 u91 91),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u117 Z1914 117),Z5752,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,(R Z6790 u111 111),Z2878,Z2878⟩,⟨Z3763,Z7634,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4138 u32 32) u96 96),(R (R Z7805 u104 104) u111 111),(R u68 Z168 68)⟩,⟨Z1155,(R Z5370 u90 90),Z1155,Z1155⟩,⟨Z2196,(R Z6168 u64 64),Z2196,Z2196⟩,⟨Z3094,Z7072,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4454 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5520 u32 32) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,Z7252,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4793 u78 78) u90 90),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u106 Z1746 106),(R (R Z5649 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3591,(R Z7462 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5196 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,(R Z5829 u115 115),Z1957,Z1957⟩,⟨(R u57 Z2918 57),(R Z6835 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3801,(R Z7667 u104 104),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7708 u110 110),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2026 u104 104),(R Z5966 u13 13),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2942 121),(R Z6940 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z249,Z4250,Z249,Z249⟩,⟨Z1209,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6253 u13 13),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3179 u64 64),(R Z7122 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4504,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1497,Z5584,Z1497,Z1497⟩,⟨Z2666,Z6498,Z2666,Z2666⟩,⟨Z3427,(R Z7333 u13 13),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4850 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u4 Z1825 4),Z5694,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),Z6716,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3671,(R Z7525 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R (R Z7731 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,Z5291,Z1110,Z1110⟩,⟨(R u57 Z2095 57),Z6054,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7000 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4328 u91 91),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1248 57),(R Z5473 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u13 13),Z6314,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3235 u64 64),(R (R Z7167 u110 110) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4626,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2705,Z6541,Z2705,Z2705⟩,⟨Z3503,(R (R Z7376 u13 13) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z903,(R Z4892 u78 78),Z903,Z903⟩,⟨(R u53 Z1874 53),Z5730,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z6764 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3726,Z7580,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4008 u78 78),(R Z7766 u111 111),(R u4 Z154 4)⟩,⟨Z1129,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨(R u106 Z2178 106),Z6122,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3052,Z7042,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4426 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,(R Z5506 u91 91),Z1347,Z1347⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6378 u104 104),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3312 u96 96),Z7228,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z665,Z4714,Z665,Z665⟩,⟨(R u1 Z1663 1),(R (R Z5631 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3568,Z7435,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5118 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,Z5794,Z1925,Z1925⟩,⟨Z2894,Z6796,Z2894,Z2894⟩,⟨Z3780,Z7644,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4166,(R Z7817 u64 64),(R u68 Z172 68)⟩,⟨Z1163,(R Z5394 u90 90),Z1163,Z1163⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,⟨Z3098,(R Z7079 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4461 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5529,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2576,Z6449,Z2576,Z2576⟩,⟨Z3376,Z7263,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4810 u78 78) u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R (R Z6658 u104 104) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3596,(R Z7477 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5213 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1973 u104 104),Z5835,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2926 57),(R Z6847 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3809,(R (R Z7682 u110 110) u111 111),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7690,(R u1 Z5 1)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨Z1982,(R Z5856 u115 115),Z1982,Z1982⟩,⟨(R u121 Z2931 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4182,(R (R Z7829 u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z5408 u90 90) u115 115),Z1179,Z1179⟩,⟨(R Z2237 u111 111),(R Z6210 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3103,Z7087,Z3103,Z3103⟩⟩,⟨⟨Z461,(R (R Z4467 u32 32) u96 96),Z461,Z461⟩,⟨(R Z1471 u13 13),Z5539,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2601,Z6462,Z2601,Z2601⟩,⟨Z3386,(R Z7288 u110 110),Z3386,Z3386⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨(R u53 Z2756 53),(R Z6674 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3633,Z7490,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7717 u64 64),(R u65 Z26 65)⟩,⟨Z1087,Z5259,Z1087,Z1087⟩,⟨Z2036,(R Z6006 u104 104),Z2036,Z2036⟩,⟨(R u57 Z2947 57),(R Z6970 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4266 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1221,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1221,Z1221⟩,⟨Z2278,(R (R Z6270 u13 13) u104 104),Z2278,Z2278⟩,⟨Z3197,(R Z7133 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z554 4),Z4532,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1506,(R (R Z5590 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2673,(R Z6517 u110 110),Z2673,Z2673⟩,⟨Z3470,(R (R Z7342 u13 13) u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R Z4856 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z5701 u115 115),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z6734,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3689,Z7550,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3978 u78 78),Z7749,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1117,Z5311,Z1117,Z1117⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6077 u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3003 57),(R Z7013 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,(R Z5479 u91 91),Z1290,Z1290⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6334 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3258 u111 111),(R Z7177 u13 13),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z590 68),Z4678,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,(R (R Z5619 u32 32) u96 96),Z1564,Z1564⟩,⟨(R Z2715 u115 115),(R Z6554 u110 110),(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3534,(R (R Z7397 u13 13) u64 64),Z3534,Z3534⟩⟩,⟨⟨Z917,(R (R Z5060 u32 32) u96 96),Z917,Z917⟩,⟨(R u117 Z1900 117),Z5742,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R (R Z6776 u13 13) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3735,(R Z7604 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4038 u78 78),(R Z7790 u64 64),(R u68 Z161 68)⟩,⟨Z1135,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1135,Z1135⟩,⟨(R (R u106 Z2187 106) u110 110),Z6138,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3076,(R Z7058 u13 13),Z3076,Z3076⟩⟩,⟨⟨Z387,(R (R Z4437 u32 32) u96 96),Z387,Z387⟩,⟨Z1364,(R (R Z5512 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z6409,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3335,Z7239,Z3335,Z3335⟩⟩,⟨⟨Z670,(R Z4764 u78 78),Z670,Z670⟩,⟨(R u65 Z1703 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),Z6622,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3579,(R Z7443 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5124 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z5813,Z1937,Z1937⟩,⟨(R Z2908 u104 104),(R Z6823 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩,⟨Z3787,(R Z7649 u111 111),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,Z7695,(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1995,(R Z5864 u115 115),Z1995,Z1995⟩,⟨(R u121 Z2935 121),(R Z6883 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4203 u32 32) u96 96),(R (R (R Z7839 u64 64) u104 104) u110 110),(R u65 Z212 65)⟩,⟨Z1186,(R Z5413 u90 90),Z1186,Z1186⟩,⟨(R Z2241 u111 111),Z6226,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7105,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4478,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1476,Z5555,Z1476,Z1476⟩,⟨Z2609,(R Z6478 u110 110),Z2609,Z2609⟩,⟨Z3415,(R Z7295 u13 13),Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z758,Z758⟩,⟨Z1813,Z5676,Z1813,Z1813⟩,⟨(R u53 Z2760 53),(R (R Z6690 u110 110) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3641,Z7502,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R (R Z7722 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z1098,Z5266,Z1098,Z1098⟩,⟨(R Z2051 u48 48),(R Z6026 u64 64),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2953 57),(R Z6981 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z281,(R Z4290 u90 90),Z281,Z281⟩,⟨(R Z1232 u96 96),(R Z5446 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2284 106),(R Z6286 u13 13),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3208 u110 110),Z7143,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z561 4),Z4551,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,(R (R Z5595 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2683,Z6526,Z2683,Z2683⟩,⟨Z3488,(R (R Z7350 u13 13) u111 111),Z3488,Z3488⟩⟩,⟨⟨Z879,(R Z4875 u78 78),Z879,Z879⟩,⟨(R u68 Z1848 68),(R Z5720 u115 115),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z6742 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3694,Z7567,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3987 u78 78) u90 90),(R Z7757 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1122,(R (R Z5318 u90 90) u91 91),Z1122,Z1122⟩,⟨(R u121 Z2125 121),(R Z6098 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7025 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4362 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5484 u91 91),Z1302,Z1302⟩,⟨Z2357,(R Z6348 u64 64),Z2357,Z2357⟩,⟨(R u112 Z3293 112),(R Z7196 u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u79 Z639 79),Z4690,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5623 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u53 Z2721 53),Z6561,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3546,Z7424,Z3546,Z3546⟩⟩,⟨⟨Z941,(R Z5077 u90 90),Z941,Z941⟩,⟨(R u117 Z1909 117),Z5748,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,Z6783,Z2859,Z2859⟩,⟨Z3741,(R (R Z7631 u64 64) u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4126 u90 90),(R Z7797 u104 104),(R u68 Z165 68)⟩,⟨Z1146,(R Z5365 u90 90),Z1146,Z1146⟩,⟨Z2191,(R Z6158 u111 111),Z2191,Z2191⟩,⟨Z3087,(R (R Z7067 u13 13) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4449 u32 32) u96 96) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1415 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R Z7245 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z676 u13 13),(R (R Z4785 u78 78) u90 90),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R Z1736 u42 42),(R (R (R Z5646 u32 32) u96 96) u115 115),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3585,(R Z7452 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z990 4),Z5190,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1947,Z5824,Z1947,Z1947⟩,⟨(R u57 Z2914 57),Z6830,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3793,(R Z7656 u110 110),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7702 u111 111),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨(R u121 Z2939 121),Z6910,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z228,Z4230,(R (R (R Z7850 u64 64) u110 110) u111 111),Z228⟩,⟨Z1205,(R Z5428 u91 91),Z1205,Z1205⟩,⟨(R Z2266 u42 42),(R Z6242 u13 13),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7115 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4496 u115 115),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1485,Z5564,Z1485,Z1485⟩,⟨Z2634,Z6493,Z2634,Z2634⟩,⟨Z3422,(R (R Z7304 u13 13) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R Z1817 u115 115),Z5683,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2780 117),(R Z6702 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3647,(R Z7519 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R (R Z7727 u110 110) u111 111),Z35⟩,⟨Z1104,Z5282,Z1104,Z1104⟩,⟨(R Z2055 u48 48),(R Z6038 u13 13),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6989 u111 111),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5461 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2296,Z6306,Z2296,Z2296⟩,⟨(R Z3232 u64 64),Z7156,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4606,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1520,(R (R Z5600 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2692,Z6534,Z2692,Z2692⟩,⟨Z3495,(R (R Z7359 u13 13) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z888,(R (R Z4889 u78 78) u115 115),Z888,Z888⟩,⟨(R u68 Z1860 68),(R Z5727 u115 115),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z6749,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3721,(R Z7577 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7763 u110 110) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1126,Z1126⟩,⟨(R u106 Z2166 106),Z6110,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3028 121),(R (R Z7035 u64 64) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4421 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R (R Z5501 u91 91) u115 115),Z1313,Z1313⟩,⟨Z2413,Z6366,Z2413,Z2413⟩,⟨(R u112 Z3302 112),Z7205,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4698 u115 115),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1599 79),(R (R Z5628 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2725 53),(R Z6578 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3563,(R Z7430 u110 110),Z3563,Z3563⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R Z5102 u32 32) u96 96),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u117 Z1917 117),Z5790,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),Z6791,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3775,(R Z7639 u110 110),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4142,(R Z7806 u104 104),(R u68 Z169 68)⟩,⟨Z1158,(R Z5371 u90 90),Z1158,Z1158⟩,⟨Z2198,(R Z6170 u13 13),Z2198,Z2198⟩,⟨Z3095,Z7075,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4455 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5521,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6434 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R Z7254 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4794 u78 78) u90 90) u115 115),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z1752 106),(R (R Z5650 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2747 117),(R Z6650 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3593,Z7466,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5200 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,(R Z5830 u115 115),Z1969,Z1969⟩,⟨(R u57 Z2920 57),(R Z6838 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3803,(R Z7672 u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7712 u104 104),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5970,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2943 121),Z6944,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z250,(R (R Z4254 u90 90) u91 91),Z250,Z250⟩,⟨Z1211,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨(R u106 Z2271 106),(R Z6254 u13 13),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3180 u64 64),(R Z7124 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z4506,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1498,Z5585,Z1498,Z1498⟩,⟨Z2667,Z6502,Z2667,Z2667⟩,⟨Z3430,(R Z7334 u13 13),Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4851 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u4 Z1827 4),Z5695,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),(R Z6725 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3675,(R Z7530 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R Z7732 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,(R Z5303 u115 115),Z1113,Z1113⟩,⟨(R u57 Z2100 57),Z6058,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,(R Z7005 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z327 79),(R Z4334 u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1253 57),(R Z5475 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2320 u13 13),Z6318,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3237,(R Z7168 u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z583 68),Z4634,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5605 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2709,(R Z6545 u104 104),Z2709,Z2709⟩,⟨Z3505,(R (R (R Z7387 u13 13) u64 64) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4894 u78 78) u115 115),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u53 Z1879 53),Z5731,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z6767 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3727,Z7586,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4014 u78 78),(R (R Z7767 u64 64) u111 111),(R u4 Z156 4)⟩,⟨Z1130,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1130,Z1130⟩,⟨(R (R u106 Z2183 106) u110 110),Z6126,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3072,Z7051,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4433 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R Z5507 u91 91),Z1349,Z1349⟩,⟨(R u112 Z2499 112),(R Z6386 u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨Z666,Z4722,Z666,Z666⟩,⟨(R u65 Z1689 65),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R Z6606 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3569,(R Z7438 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5119 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,Z5795,Z1928,Z1928⟩,⟨Z2900,(R Z6800 u104 104),Z2900,Z2900⟩,⟨Z3782,Z7645,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4170 u115 115),(R (R Z7819 u104 104) u110 110),(R u68 Z173 68)⟩,⟨Z1169,(R Z5395 u90 90),Z1169,Z1169⟩,⟨Z2215,Z6193,Z2215,Z2215⟩,⟨Z3099,Z7080,Z3099,Z3099⟩⟩,⟨⟨Z436,(R (R Z4462 u32 32) u96 96),Z436,Z436⟩,⟨(R (R Z1446 u90 90) u96 96),Z5531,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2581,Z6450,Z2581,Z2581⟩,⟨Z3380,(R Z7264 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1771,Z5655,Z1771,Z1771⟩,⟨(R u117 Z2752 117),(R (R Z6662 u104 104) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3606,(R (R Z7483 u110 110) u111 111),Z3606,Z3606⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5214 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5836,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2927 57),(R Z6859 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3823,(R Z7683 u110 110),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7691 u104 104),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),Z5231,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z5859,Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R (R Z6878 u110 110) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4190 u90 90),(R (R Z7831 u64 64) u111 111),(R u65 Z206 65)⟩,⟨Z1180,(R (R Z5409 u90 90) u115 115),Z1180,Z1180⟩,⟨(R Z2238 u111 111),Z6214,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3104,(R Z7089 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4468 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1472 u13 13),Z5540,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2602,Z6466,Z2602,Z2602⟩,⟨Z3390,(R (R Z7289 u64 64) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R Z6678 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3635,Z7492,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R (R Z7719 u104 104) u110 110),(R u65 Z28 65)⟩,⟨Z1088,Z5260,Z1088,Z1088⟩,⟨Z2040,Z6010,Z2040,Z2040⟩,⟨(R u57 Z2948 57),Z6972,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4272 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1224,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1224,Z1224⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6274 u13 13),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3199,Z7135,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z555 4),Z4538,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R (R Z5592 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2677,(R Z6518 u110 110),Z2677,Z2677⟩,⟨Z3471,(R Z7343 u13 13),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z4858 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z5705,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z6737,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3690,(R Z7555 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3982 u78 78),(R Z7750 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,Z5312,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6078 u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3010 57),(R Z7018 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4350 u91 91) u115 115),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1293,(R Z5480 u91 91),Z1293,Z1293⟩,⟨(R Z2346 u110 110),(R Z6338 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3260 u111 111),(R Z7186 u13 13),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z592 68),Z4679,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1566,Z1566⟩,⟨(R Z2716 u115 115),(R Z6557 u111 111),(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3536,Z7409,Z3536,Z3536⟩⟩,⟨⟨Z935,Z5069,Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z5743 u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R (R Z6778 u13 13) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3737,(R Z7612 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4040 u78 78),(R Z7792 u110 110),(R u68 Z162 68)⟩,⟨Z1136,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1136,Z1136⟩,⟨(R (R u106 Z2188 106) u110 110),Z6142,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3077 u64 64),(R (R Z7064 u13 13) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4438 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,(R (R Z5513 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6410,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3337,Z7241,Z3337,Z3337⟩⟩,⟨⟨Z671,(R (R (R Z4771 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1712,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z6626 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3581,(R Z7447 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5125 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,Z5814,Z1939,Z1939⟩,⟨(R Z2909 u104 104),(R Z6825 u110 110),(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨Z3789,Z7650,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R Z7696 u64 64),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R (R Z5236 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1998,(R Z5865 u115 115),Z1998,Z1998⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4206,(R (R (R Z7841 u64 64) u104 104) u111 111),(R u65 Z213 65)⟩,⟨Z1189,(R Z5414 u90 90),Z1189,Z1189⟩,⟨Z2242,(R Z6232 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7107,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4482,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1478,Z5556,Z1478,Z1478⟩,⟨Z2610,(R Z6482 u111 111),Z2610,Z2610⟩,⟨Z3417,(R Z7296 u13 13),Z3417,Z3417⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1814 u115 115),Z5677,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2761 53),(R Z6694 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3642,Z7504,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R Z7723 u110 110),(R u65 Z32 65)⟩,⟨Z1100,Z5267,Z1100,Z1100⟩,⟨(R Z2052 u48 48),(R Z6028 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),Z6983,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z291,(R Z4302 u90 90),Z291,Z291⟩,⟨(R Z1233 u96 96),(R Z5453 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2285 112),Z6294,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3209 u110 110),(R Z7146 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z563 4),Z4552,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1517,(R (R Z5596 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2684,(R Z6530 u64 64),Z2684,Z2684⟩,⟨Z3489,(R (R Z7352 u13 13) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z882,(R (R Z4878 u78 78) u115 115),Z882,Z882⟩,⟨(R u68 Z1853 68),Z5722,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2809 53),(R Z6744 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3696,Z7568,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3988 u78 78) u90 90),(R (R Z7758 u64 64) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2126 121),(R Z6100 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R (R Z7026 u64 64) u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4368 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R Z5486 u91 91),Z1305,Z1305⟩,⟨Z2358,Z6358,Z2358,Z2358⟩,⟨Z3295,(R Z7198 u110 110),Z3295,Z3295⟩⟩,⟨⟨(R u79 Z640 79),Z4692,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1593 79),(R (R Z5624 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2722 53),(R Z6565 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3547,Z7425,Z3547,Z3547⟩⟩,⟨⟨(R Z964 u91 91),(R Z5080 u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1911 117),Z5750,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,(R Z6787 u104 104),Z2869,Z2869⟩,⟨Z3752,(R Z7632 u64 64),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4130 u91 91),(R Z7800 u111 111),(R u68 Z166 68)⟩,⟨Z1151,(R (R Z5368 u90 90) u115 115),Z1151,Z1151⟩,⟨Z2193,Z6162,Z2193,Z2193⟩,⟨Z3088,Z7070,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1418,(R (R Z5518 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6425 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R Z7247 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1738 u42 42),(R (R Z5647 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2743 117),(R Z6638 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3586,(R Z7455 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5193 u90 90) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z5825,Z1948,Z1948⟩,⟨(R u57 Z2916 57),Z6831,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3799,(R Z7659 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7704 u64 64),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5923,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2940 121),Z6934,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z243,Z4238,(R (R Z7851 u64 64) u110 110),Z243⟩,⟨(R Z1207 u32 32),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2267 u48 48),(R Z6246 u13 13),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7116,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4498,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,Z5565,Z1495,Z1495⟩,⟨Z2635,Z6494,Z2635,Z2635⟩,⟨Z3424,(R Z7305 u13 13),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4838 u78 78),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1818,Z5684,Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3649,Z7520,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R (R Z7729 u64 64) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,Z5283,Z1105,Z1105⟩,⟨(R Z2056 u48 48),Z6042,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2977 121),(R Z6991 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4322 u91 91),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 Z1242 57),(R Z5462 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z6309,Z2316,Z2316⟩,⟨(R Z3233 u64 64),(R Z7161 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4610,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1535,(R (R Z5602 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2703,Z6537,Z2703,Z2703⟩,⟨Z3498,(R (R Z7361 u13 13) u64 64),Z3498,Z3498⟩⟩,⟨⟨Z891,(R Z4890 u78 78),Z891,Z891⟩,⟨(R u68 Z1864 68),Z5728,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),Z6751,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3722,Z7578,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4002 u78 78),(R Z7764 u110 110),(R u4 Z152 4)⟩,⟨Z1127,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1127,Z1127⟩,⟨(R u106 Z2176 106),Z6114,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R Z7036 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4422 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1343,(R Z5504 u91 91),Z1343,Z1343⟩,⟨Z2415,Z6370,Z2415,Z2415⟩,⟨(R u112 Z3304 112),Z7219,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z663,(R Z4702 u115 115),Z663,Z663⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R Z6586 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3564,Z7432,Z3564,Z3564⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5115 u32 32) u96 96),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1919,Z5792,Z1919,Z1919⟩,⟨(R Z2881 u64 64),Z6794,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3776,(R Z7640 u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4154,(R (R Z7807 u64 64) u104 104),(R u68 Z170 68)⟩,⟨Z1160,(R Z5388 u90 90),Z1160,Z1160⟩,⟨Z2207,Z6174,Z2207,Z2207⟩,⟨Z3096,(R Z7076 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4457 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5523,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7256 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u106 Z1755 106),(R (R Z5651 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2748 117),(R Z6652 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3594,(R Z7468 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5202 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5831 u115 115),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2921 57),(R Z6844 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3805,(R (R Z7675 u104 104) u111 111),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7713,(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5986,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2944 121),Z6964,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z254,(R (R (R Z4261 u32 32) u90 90) u96 96),Z254,Z254⟩,⟨Z1212,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1212,Z1212⟩,⟨(R u112 Z2273 112),(R Z6258 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3181 u64 64),Z7126,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4520,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,Z5586,Z1499,Z1499⟩,⟨Z2668,Z6506,Z2668,Z2668⟩,⟨Z3452,(R (R Z7339 u13 13) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),(R Z4853 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5696,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z6731,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3677,(R Z7538 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,(R Z7738 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R Z5305 u115 115),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6061,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),(R Z7008 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z330,(R Z4336 u91 91),Z330,Z330⟩,⟨(R u57 Z1254 57),(R (R Z5476 u91 91) u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u13 13),Z6322,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3242,(R (R Z7169 u64 64) u110 110),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z586 68),Z4638,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2710,(R Z6546 u104 104),Z2710,Z2710⟩,⟨Z3527,(R (R (R Z7392 u13 13) u110 110) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z913,(R (R Z4895 u78 78) u115 115),Z913,Z913⟩,⟨(R u53 Z1885 53),(R Z5738 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2834 117),(R Z6768 u13 13),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3729,(R Z7587 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4018 u78 78),(R Z7768 u64 64),(R u4 Z158 4)⟩,⟨Z1131,(R (R (R (R Z5347 u32 32) u90 90) u96 96) u115 115),Z1131,Z1131⟩,⟨(R (R u106 Z2184 106) u110 110),Z6129,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3073 u64 64),(R Z7053 u13 13),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4434 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1353,(R Z5508 u91 91),Z1353,Z1353⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z6390 u111 111),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3319,Z7236,Z3319,Z3319⟩⟩,⟨⟨Z667,Z4724,Z667,Z667⟩,⟨(R u65 Z1692 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),Z6610,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3570,(R Z7440 u110 110),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5121 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R Z5807 u115 115),Z1931,Z1931⟩,⟨Z2903,(R Z6805 u64 64),Z2903,Z2903⟩,⟨Z3783,(R Z7646 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4174,(R Z7821 u104 104),(R u68 Z174 68)⟩,⟨Z1176,(R (R Z5403 u90 90) u115 115),Z1176,Z1176⟩,⟨Z2223,Z6194,Z2223,Z2223⟩,⟨Z3100,(R Z7081 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z440,(R (R Z4463 u32 32) u96 96),Z440,Z440⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨Z2582,Z6453,Z2582,Z2582⟩,⟨Z3382,Z7276,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z745 79),(R Z4815 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1773,Z5657,Z1773,Z1773⟩,⟨Z2753,(R Z6666 u104 104),Z2753,Z2753⟩,⟨Z3613,(R Z7484 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5219 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),Z5837,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2928 57),Z6861,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3826,(R (R Z7684 u64 64) u110 110),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R Z7693 u110 110),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),Z5232,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z5860,Z1986,Z1986⟩,⟨(R u121 Z2933 121),(R Z6879 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4201 u32 32) u96 96),(R Z7832 u64 64),(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5410 u90 90) u115 115),Z1181,Z1181⟩,⟨Z2239,(R Z6218 u110 110),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7093,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4470,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1473 u13 13),Z5541,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2607,(R Z6470 u104 104),Z2607,Z2607⟩,⟨Z3412,(R Z7290 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z4830 u32 32) u78 78) u96 96),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u53 Z2758 53),Z6682,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3637,(R Z7500 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R (R Z7720 u104 104) u111 111),(R u65 Z29 65)⟩,⟨Z1090,(R Z5263 u115 115),Z1090,Z1090⟩,⟨Z2042,(R Z6014 u110 110),Z2042,Z2042⟩,⟨(R u57 Z2950 57),(R Z6976 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4278 u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1229 u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z6278 u13 13) u110 110),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3205 u110 110),(R Z7136 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z557 4),Z4542,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1508,(R (R (R Z5593 u32 32) u96 96) u115 115),Z1508,Z1508⟩,⟨Z2678,(R Z6521 u111 111),Z2678,Z2678⟩,⟨Z3472,(R Z7348 u13 13),Z3472,Z3472⟩⟩,⟨⟨Z859,(R Z4868 u78 78),Z859,Z859⟩,⟨(R u4 Z1837 4),Z5717,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3691,(R (R Z7556 u64 64) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3984 u78 78),(R Z7751 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,(R (R Z5313 u90 90) u91 91),Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R Z6086 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z7021 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4352 u91 91) u115 115),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5482 u91 91),Z1299,Z1299⟩,⟨(R Z2347 u111 111),Z6342,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3261 u111 111),Z7190,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u79 Z637 79),Z4682,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1568,(R (R Z5621 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2717 u115 115),(R Z6558 u111 111),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3538,Z7411,Z3538,Z3538⟩⟩,⟨⟨Z938,(R (R (R Z5075 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R u117 Z1905 117),(R Z5744 u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2848 117),Z6781,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3738,(R (R Z7622 u64 64) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4042 u78 78),(R (R Z7795 u64 64) u111 111),(R u68 Z163 68)⟩,⟨Z1137,(R Z5352 u90 90),Z1137,Z1137⟩,⟨Z2189,(R Z6146 u104 104),Z2189,Z2189⟩,⟨(R Z3078 u64 64),(R (R Z7065 u13 13) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4445 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1367,(R (R Z5515 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6414,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨Z3341,(R Z7242 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z672,(R Z4773 u78 78),Z672,Z672⟩,⟨(R Z1734 u42 42),(R (R (R Z5644 u32 32) u96 96) u115 115),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2740 117),(R Z6628 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3582,(R Z7449 u110 110),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5126 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z5815,Z1942,Z1942⟩,⟨(R Z2910 u104 104),(R Z6826 u111 111),(R Z2910 u104 104),(R Z2910 u104 104)⟩,⟨Z3791,(R Z7651 u64 64),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R Z7699 u104 104),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2003,(R Z5866 u115 115),Z2003,Z2003⟩,⟨(R u121 Z2937 121),Z6899,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4218,(R (R Z7842 u64 64) u104 104),(R u65 Z218 65)⟩,⟨Z1192,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1192,Z1192⟩,⟨Z2252,(R Z6234 u13 13),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7108,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨Z1479,Z5558,Z1479,Z1479⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,⟨Z3418,(R Z7297 u13 13),Z3418,Z3418⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R Z1815 u115 115),Z5681,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2762 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3644,(R Z7511 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R Z7724 u111 111),(R u65 Z33 65)⟩,⟨Z1101,Z5277,Z1101,Z1101⟩,⟨Z2053,Z6030,Z2053,Z2053⟩,⟨(R u121 Z2973 121),Z6985,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4306 u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1234 u96 96),(R Z5456 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2287 112),Z6298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,(R Z7148 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z564 4),Z4590,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1518,(R (R Z5597 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2690,(R Z6532 u64 64),Z2690,Z2690⟩,⟨Z3491,(R Z7353 u13 13),Z3491,Z3491⟩⟩,⟨⟨Z885,(R Z4880 u78 78),Z885,Z885⟩,⟨(R u68 Z1854 68),Z5723,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),(R Z6745 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3716,(R Z7574 u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7760 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,(R Z5329 u90 90),Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z7032 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4370 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,(R Z5487 u91 91),Z1310,Z1310⟩,⟨Z2368,Z6361,Z2368,Z2368⟩,⟨(R u112 Z3296 112),Z7200,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4694 u115 115),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1594,(R (R Z5626 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u53 Z2723 53),(R Z6568 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3548,Z7426,Z3548,Z3548⟩⟩,⟨⟨(R Z966 u115 115),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u117 Z1913 117),Z5751,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2871,(R Z6789 u110 110),Z2871,Z2871⟩,⟨Z3756,Z7633,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4137 u32 32) u96 96),Z7801,(R u68 Z167 68)⟩,⟨Z1154,(R Z5369 u90 90),Z1154,Z1154⟩,⟨Z2194,(R Z6166 u64 64),Z2194,Z2194⟩,⟨Z3089,Z7071,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4453 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6426 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,Z7250,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4788 u78 78) u90 90),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u106 Z1743 106),(R (R Z5648 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2744 117),(R Z6642 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3589,Z7459,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,(R Z5828 u115 115),Z1949,Z1949⟩,⟨(R u57 Z2917 57),(R Z6833 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3800,(R Z7666 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7706 u104 104),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5958,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2941 121),Z6935,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z248,Z4242,(R (R Z7852 u64 64) u111 111),Z248⟩,⟨(R Z1208 u32 32),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6250 u13 13),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3158,(R Z7117 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z517,Z4502,Z517,Z517⟩,⟨Z1496,Z5576,Z1496,Z1496⟩,⟨Z2639,Z6496,Z2639,Z2639⟩,⟨Z3425,(R Z7332 u13 13),Z3425,Z3425⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4846 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1822 4),(R Z5693 u115 115),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),(R Z6710 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3651,(R Z7521 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R Z7730 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,Z5290,Z1107,Z1107⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6999,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4326 u91 91),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1245 57),(R Z5463 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2318 u13 13),Z6310,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3234 u64 64),(R (R Z7162 u64 64) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4620,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5603 u32 32) u96 96) u115 115),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2704,Z6538,Z2704,Z2704⟩,⟨Z3501,(R (R Z7366 u13 13) u110 110),Z3501,Z3501⟩⟩,⟨⟨Z897,(R Z4891 u78 78),Z897,Z897⟩,⟨Z1871,Z5729,Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z6762,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3725,Z7579,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4006 u78 78),(R (R Z7765 u64 64) u110 110),(R u4 Z153 4)⟩,⟨Z1128,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1128,Z1128⟩,⟨(R u106 Z2177 106),Z6118,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3050 u91 91) u115 115),Z7038,(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4425 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,(R Z5505 u91 91),Z1346,Z1346⟩,⟨Z2418,Z6374,Z2418,Z2418⟩,⟨(R u112 Z3307 112),Z7220,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z664,(R Z4708 u115 115),Z664,Z664⟩,⟨Z1659,(R (R Z5630 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u53 Z2728 53),(R Z6590 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3566,(R Z7433 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z970,(R (R Z5116 u32 32) u96 96),Z970,Z970⟩,⟨Z1924,Z5793,Z1924,Z1924⟩,⟨(R Z2883 u64 64),Z6795,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3778,Z7641,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4158,(R (R Z7814 u64 64) u110 110),(R u68 Z171 68)⟩,⟨Z1161,(R (R Z5392 u90 90) u115 115),Z1161,Z1161⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨Z3097,(R Z7078 u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4458 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5528,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2560,(R Z6448 u64 64),Z2560,Z2560⟩,⟨Z3375,(R Z7259 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4804 u78 78) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1761,(R (R Z5652 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u117 Z2749 117),(R Z6654 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3595,Z7472,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5833,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2922 57),Z6846,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3806,(R (R Z7677 u64 64) u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R Z7715 u111 111),(R u65 Z24 65)⟩,⟨Z1076,Z5247,Z1076,Z1076⟩,⟨(R Z2029 u111 111),Z5989,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2945 121),(R Z6965 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z264,(R (R (R Z4262 u32 32) u90 90) u96 96),Z264,Z264⟩,⟨Z1215,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z1215,Z1215⟩,⟨(R u112 Z2274 112),(R Z6262 u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u64 64),(R Z7127 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4524,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,(R (R Z5587 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2671,(R Z6510 u104 104),Z2671,Z2671⟩,⟨Z3456,(R (R Z7340 u13 13) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4854 u78 78) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z5698 u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),(R Z6732 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3683,(R Z7540 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R Z7740 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1115,Z5308,Z1115,Z1115⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6066,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3001 57),Z7009,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R Z4338 u91 91),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5477 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6326 u104 104),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3244,(R Z7170 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z587 68),Z4640,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5607 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R Z2713 u115 115),Z6549,(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3528,(R (R Z7393 u13 13) u110 110),Z3528,Z3528⟩⟩,⟨⟨(R Z914 u90 90),(R Z4898 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1888 53),Z5739,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2835 117),(R Z6769 u13 13),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3732,Z7595,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4026 u78 78),(R Z7781 u64 64),(R u68 Z159 68)⟩,⟨Z1132,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1132,Z1132⟩,⟨(R (R u106 Z2185 106) u110 110),Z6130,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3074 u64 64),(R Z7056 u13 13),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4435 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,(R (R Z5509 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z6398 u64 64),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3323,(R Z7237 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z668,Z4726,Z668,Z668⟩,⟨(R u65 Z1698 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),(R Z6614 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3574,(R Z7441 u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1933,(R Z5809 u115 115),Z1933,Z1933⟩,⟨(R Z2906 u104 104),Z6819,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3784,Z7647,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z175,Z4175,(R (R Z7822 u64 64) u104 104),Z175⟩,⟨Z1177,(R Z5404 u90 90),Z1177,Z1177⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨Z3101,Z7083,Z3101,Z3101⟩⟩,⟨⟨Z446,(R (R Z4465 u32 32) u96 96),Z446,Z446⟩,⟨Z1469,Z5534,Z1469,Z1469⟩,⟨Z2583,Z6454,Z2583,Z2583⟩,⟨Z3384,(R Z7281 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z748 79),(R Z4820 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z5658 u115 115),Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R (R Z6670 u64 64) u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3620,(R (R Z7485 u64 64) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5220 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5854 u115 115),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2929 57),(R Z6862 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3827,(R (R Z7686 u64 64) u111 111),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27019 ok27019)
