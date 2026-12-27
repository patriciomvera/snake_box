import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24873 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 10773132748219717271556) (lf 1130531062167699512) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161633475) (lf 7010609521500759752752) (lf 14161633475) (lf 14161633475)) (lf 2056431)) (node (node (lf 7453250302387237781643) (lf 138549069316126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 6494001589552452780046) (lf 103915728511117) (lf 103915728511117)) (lf 1062963875027697804) (lf 16712007896)) (node (node (lf 1237015) (lf 9298077846437966217268) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 127550328897556) (lf 1499191) (lf 1499191)) (lf 14295908548) (lf 3326223)) (node (node (lf 34636831121435) (lf 15435874368) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504365) (lf 6789194540624220913696) (lf 33539064504365) (lf 33539064504365)) (lf 52232641437727) (lf 3309885))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 792710503452540940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 8191291214212866113584) (lf 56630687948871) (lf 56630687948871)) (lf 16980484301)) (node (node (lf 43433863667727) (lf 837764092986343468) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 8191201123528620867598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 122609573945543) (lf 114852565098911132447113276)) (node (node (lf 1677910037) (lf 981884780365217846) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 8560009908611962896406) (lf 105015642742935) (lf 105015642742935)) (lf 122609976631495) (lf 3277083)) (node (node (lf 86441664369572614550765582) (lf 116562057658446) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135011022429913260) (lf 846764697050382368) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1004422578034032798) (lf 3440973))) (node (node (node (lf 1171591) (lf 14228185172) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 8560117989505461846028) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 855787289467928636) (lf 5973286981) (lf 5973286981)) (lf 7584161873)) (node (node (lf 2214731789) (lf 1135007169977434158) (lf 2214731789) (lf 2214731789)) (node (lf 11879678096) (lf 1044917583901540372) (lf 11879678096) (lf 11879678096)) (lf 12396576851988690042896) (lf 8523817025)) (node (node (lf 972878685320454294) (lf 981886979388473402) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 136901614297269) (lf 7674692293861860409366) (lf 136901614297269) (lf 136901614297269)) (lf 136903762026649) (lf 3162407)) (node (node (lf 122606218076303) (lf 138552827412566) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216672815) (lf 6936804524210208047140) (lf 69823216672815) (lf 69823216672815)) (lf 108203214782563847118798918) (lf 3178841))) (node (node (node (lf 1253521) (lf 10603724830) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 675618015605342222) (lf 12550758563) (lf 12550758563)) (lf 14698504331) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 917550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6863008549520194945170) (lf 855780690384781332) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14295916739) (lf 3383707)) (node (node (lf 102815008776339) (lf 1144016568390123578) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124557991190806554) (lf 720660608948895770) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1126021967331868874) (lf 3424567)) (node (node (lf 10625612834976808763408) (lf 846754801915494414) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738222010401) (lf 7010591501604692099110) (lf 35738222010401) (lf 35738222010401)) (lf 15638257833) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 12148088997) (lf 936852083230507068) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 7969840213335401267248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056363)) (node (node (lf 81000834017446539126980612) (lf 837764092583591980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 6789194530728616263694) (lf 130303739076749) (lf 130303739076749)) (lf 52232238784583) (lf 136904768684216)) (node (node (lf 84023517546404981246148614) (lf 9298122882434240004148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 6789095455934860443670) (lf 34638307581975) (lf 34638307581975)) (lf 52232775720983) (lf 3277077)) (node (node (lf 52229017165847) (lf 17046683712) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311925) (lf 7674638256163890004000) (lf 68723839311925) (lf 68723839311925)) (lf 12913288357382577635358) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8559964867118130970636) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 8560289146082511536176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584211047)) (node (node (lf 81605370723245044522893318) (lf 11543248940) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189365777) (lf 8191291195521168441358) (lf 26941189365777) (lf 26941189365777)) (lf 131405666967695) (lf 2089087)) (node (node (lf 2214797333) (lf 112162400469046) (lf 2214797333) (lf 2214797333)) (node (lf 855785096552431766) (lf 747680007689912342) (lf 855785096552431766) (lf 855785096552431766)) (lf 999917878962176198) (lf 3522847)) (node (node (lf 105014166282395) (lf 126457662455886) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 855771896305139744) (lf 35738356244511) (lf 35738356244511)) (lf 843875) (lf 3457359))) (node (node (node (lf 204807) (lf 1106032) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 675618010907705358) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 972881979291402302) (lf 7047159881) (lf 7047159881)) (lf 111225344864161882050265136)) (node (node (lf 5436088337) (lf 113254932676654) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 792721498568917012) (lf 3691421747) (lf 3691421747)) (lf 14027440332) (lf 8389533761)) (node (node (lf 10404368998033136959498) (lf 1135009369000771642) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 855766398747000854) (lf 136901614280857) (lf 136901614280857)) (lf 136354006220952) (lf 3309863)) (node (node (lf 122608365592727) (lf 139652607492186) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551833759) (lf 846766896073637924) (lf 140200551833759) (lf 140200551833759)) (lf 128108608413863) (lf 3293529))) (node (node (node (lf 1138699) (lf 112160789856286) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 6789095451536813932558) (lf 33538393350181) (lf 33538393350181)) (lf 44535388872717) (lf 7852433461)) (node (node (lf 1812127763) (lf 138546787516462) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 999895880608120852) (lf 31339638464533) (lf 31339638464533)) (lf 14430134419) (lf 3260681)) (node (node (lf 12684894363) (lf 1035940071326974016) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648923) (lf 7674638252865355120666) (lf 103916399648923) (lf 103916399648923)) (lf 9224371956382669815962) (lf 3211577)) (node (node (lf 88521290481808) (lf 846759199962005526) (lf 88521290481808) (lf 88521290481808)) (node (lf 4362575905) (lf 8560136018197622521894) (lf 4362575905) (lf 4362575905)) (lf 893027) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 1044938474623098940) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868503918762827780) (lf 7674701315354766327856) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 8389533805)) (node (node (lf 13758472331) (lf 6862999537914772619308) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488486540) (lf 792711605917188110) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232104501263) (lf 1007675)) (node (node (lf 118209782145171) (lf 12080513076) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 8559982887014198624278) (lf 105015777091763) (lf 105015777091763)) (lf 103367511432038939215151126) (lf 3211543)) (node (node (lf 17044242358287) (lf 9298086866831360507980) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 8560081971703559094304) (lf 103916399665325) (lf 103916399665325)) (lf 122610245099679) (lf 3342661))) (node (node (node (lf 565253) (lf 94567060209708) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 6936768482219049484300) (lf 7046766631) (lf 7046766631)) (node (lf 1035941177349128326) (lf 8560136028093227171896) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7449927727)) (node (node (lf 927820697673220230) (lf 116559775957036) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62126769446959) (lf 1044913185855602702) (lf 62126769446959) (lf 62126769446959)) (lf 8191291231262545068174) (lf 140204511707358)) (node (node (lf 5972959257) (lf 116560447045686) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136309) (lf 7674638250666331865110) (lf 66524279136309) (lf 66524279136309)) (lf 1777753) (lf 3277089)) (node (node (lf 122606352326807) (lf 117661971955796) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356146207) (lf 8560226086891635212320) (lf 35738356146207) (lf 35738356146207)) (lf 15906709669) (lf 3211601))) (node (node (node (lf 598033) (lf 86865713938462) (lf 598033) (lf 598033)) (node (lf 15637881001) (lf 936826793187508238) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 1044949469739319376) (lf 13893214411) (lf 13893214411)) (lf 958515)) (node (node (lf 11879456911) (lf 112157702848558) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 792723697592205332) (lf 12550840499) (lf 12550840499)) (lf 14027423888) (lf 3227907)) (node (node (lf 10671579275) (lf 116560715481146) (lf 10671579275) (lf 10671579275)) (node (lf 9150418326558640242840) (lf 8191291199919214952470) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 51133398212635) (lf 3359023)) (node (node (lf 8191210140627843104910) (lf 16912449648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356260913) (lf 8560226089090658467876) (lf 35738356260913) (lf 35738356260913)) (lf 130857387475110) (lf 3440987))) (node (node (node (lf 9597722763) (lf 8043735266125826129950) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 6493974567954688507918) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912724082829) (lf 7986798647)) (node (node (lf 12013756563) (lf 837768491032854580) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 1044936275599491092) (lf 101716973740197) (lf 101716973740197)) (lf 1744981) (lf 3195149)) (node (node (lf 10738679948) (lf 1035941170838618176) (lf 10738679948) (lf 10738679948)) (node (lf 9224227824150620029082) (lf 8560145018799807512602) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68725718556749) (lf 3359035)) (node (node (lf 11476967587) (lf 846764697520144416) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 936839988132839462) (lf 4362477601) (lf 4362477601)) (lf 811083) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1130531063778312272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295867589) (lf 882802290162434096) (lf 14295867589) (lf 14295867589)) (lf 8389500973)) (node (node (lf 13758734477) (lf 6863008545114027376684) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994319) (lf 7674674275065304383502) (lf 34637904994319) (lf 34637904994319)) (lf 100949364644899552838074382) (lf 2056379)) (node (node (lf 7896026202252887867526) (lf 9297996782744185028662) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 7231844335302459260950) (lf 101717107859607) (lf 101717107859607)) (lf 119311441748119) (lf 3326231)) (node (node (lf 52228882915343) (lf 9298140910026889052236) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058221) (lf 828750298540867616) (lf 12685058221) (lf 12685058221)) (lf 122609976598687) (lf 3260743))) (node (node (node (lf 122887) (lf 1089600) (lf 122887) (lf 122887)) (node (lf 3825606697) (lf 792710506405560332) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 936849883737489464) (lf 5436416071) (lf 5436416071)) (lf 16040911055)) (node (node (lf 1140973581) (lf 1135001672419770412) (lf 1140973581) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 792716001010696212) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8781650092016033906830) (lf 8523849849)) (node (node (lf 14563877015) (lf 139650191573046) (lf 14563877015) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 6936804516513626652694) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 12691900403601495359512) (lf 3227941)) (node (node (lf 87421577519247) (lf 138552693194836) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 6789194542823244169252) (lf 69823216705591) (lf 69823216705591)) (lf 15570862244) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 100066161770526) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 6789077437138304417806) (lf 3959808043) (lf 3959808043)) (lf 13893198019) (lf 679987)) (node (node (lf 14026940557) (lf 14227767342) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 792724797103849492) (lf 12282388643) (lf 12282388643)) (lf 6107619411) (lf 3416479)) (node (node (lf 14698111123) (lf 126456320278586) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 6493974574551758274586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 104576584816600607743361050) (lf 3522863)) (node (node (lf 10625612834976808763408) (lf 139654889193596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592313) (lf 7305703377987562766374) (lf 4362592313) (lf 4362592313)) (lf 13282160193960348811304) (lf 3342685))) (node (node (node (lf 11476787339) (lf 119857371365406) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 7674566188674247294990) (lf 95119232770189) (lf 95119232770189)) (lf 130305886822541) (lf 8121032761)) (node (node (lf 10182981044251920580612) (lf 954862082686713908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103366442524850) (lf 104459779162132) (lf 103366442524850) (lf 103366442524850)) (lf 102762974726248130400632900) (lf 3211535)) (node (node (lf 12617777292) (lf 1135023662652096576) (lf 12617777292) (lf 12617777292)) (node (lf 1548349) (lf 6494001599448057430048) (lf 1548349) (lf 1548349)) (lf 52232909938719) (lf 3506491)) (node (node (lf 801734203301724323) (lf 1130506872374657072) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624713411) (lf 7674674293757002055728) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3539307) (lf 90119) (lf 90119)) (node (lf 11611185315) (lf 855787289937690684) (lf 11611185315) (lf 11611185315)) (node (lf 945866985711370435) (lf 7231970450385677025328) (lf 945866985711370435) (lf 945866985711370435)) (lf 1958091)) (node (node (lf 1155085) (lf 139648580960286) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 7305658328797149446158) (lf 130304812916909) (lf 130304812916909)) (lf 1062962225558880396) (lf 16712007864)) (node (node (lf 47832447049751) (lf 113261777895476) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 1044957166320730132) (lf 34638441930791) (lf 34638441930791)) (lf 14497259716) (lf 3178773)) (node (node (lf 52229017165851) (lf 917568) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 6936768493214165762080) (lf 68723570860085) (lf 68723570860085)) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1044912086343385100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 8560226095687728234544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484269)) (node (node (lf 81604190059559036492267526) (lf 9371783753541599313964) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 7674701296663068655630) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 131405666967751) (lf 16980590828)) (node (node (lf 2214797335) (lf 12214337590) (lf 2214797335) (lf 2214797335)) (node (lf 855785096552530086) (lf 7674584207470803320854) (lf 855785096552530086) (lf 855785096552530086)) (lf 122609976631447) (lf 3326235)) (node (node (lf 86441664369572064459407374) (lf 963883577471844430) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 8191201133424225517600) (lf 1564735) (lf 1564735)) (lf 1144036915530088606) (lf 3359055))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 8560145011103226118156) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 8560226102284798001212) (lf 7047028805) (lf 7047028805)) (lf 7584161841)) (node (node (lf 3288473613) (lf 102258876825646) (lf 3288473613) (lf 3288473613)) (node (lf 11879645328) (lf 720660604922314772) (lf 11879645328) (lf 11879645328)) (lf 12396716465226540187664) (lf 8523751489)) (node (node (lf 1269787) (lf 12482773050) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 846759199492243478) (lf 136901614297257) (lf 136901614297257)) (lf 136354006221012) (lf 3211559)) (node (node (lf 122608365592731) (lf 126458467762266) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911309471) (lf 7674674287159932289060) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118798886) (lf 3211609))) (node (node (node (lf 1384593) (lf 7600977379558972555294) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 8559964868217642598414) (lf 12550758539) (lf 12550758539)) (lf 8043708269824413548682) (lf 16778936498)) (node (node (lf 1204243) (lf 16912449582) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 891809487940616212) (lf 1482805) (lf 1482805)) (lf 14295916691) (lf 3178761)) (node (node (lf 102815008776331) (lf 954875276826345536) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559987) (lf 8191075029336124031002) (lf 105016045559987) (lf 105016045559987)) (lf 1126021967331868826) (lf 3473719)) (node (node (lf 1297071879269580816) (lf 138000520839188) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362575929) (lf 7674674288259443916838) (lf 4362575929) (lf 4362575929)) (lf 136904835915945) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 972880880249536572) (lf 12148121765) (lf 12148121765)) (node (lf 11953832472922519257092) (lf 846773493143404592) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1663147)) (node (node (lf 9887797121270329483268) (lf 11543101484) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 6936768483318561112078) (lf 130304812884109) (lf 130304812884109)) (lf 44535523106831) (lf 1024123)) (node (node (lf 118207768879251) (lf 119858847760436) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 7231817313704694988822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 48934106488855) (lf 3293461)) (node (node (lf 34636831121423) (lf 1135033558256894016) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311917) (lf 7969786161343779700768) (lf 68723839311917) (lf 68723839311917)) (lf 12913288357382577569822) (lf 3195205))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 6493947545257412608012) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 7010609525898806263864) (lf 127007486173379) (lf 127007486173379)) (lf 7584211023)) (node (node (lf 113810124972175) (lf 1135001672419377196) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 8560226076996030562318) (lf 62125695688749) (lf 62125695688749)) (lf 131406606491847) (lf 8523604031)) (node (node (lf 3825410069) (lf 9298077847537477845046) (lf 3825410069) (lf 3825410069)) (node (lf 855784546461073558) (lf 6789194535126662774806) (lf 855784546461073558) (lf 855784546461073558)) (lf 999917878962176150) (lf 3178785)) (node (node (lf 122606352326811) (lf 13825343566) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823350956091) (lf 8560145022098342395936) (lf 69823350956091) (lf 69823350956091)) (lf 811075) (lf 3490127))) (node (node (node (lf 204805) (lf 16912523388) (lf 204805) (lf 204805)) (node (lf 15637749925) (lf 693632409685622798) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 1044939574134669374) (lf 5302231115) (lf 5302231115)) (lf 974965)) (node (node (lf 5436219409) (lf 524334) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 828750296124751892) (lf 3959857203) (lf 3959857203)) (lf 114912791199888) (lf 8121098305)) (node (node (lf 10404369013426501148690) (lf 112162668904506) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 833265998702641304) (lf 8560145016600784257046) (lf 833265998702641304) (lf 833265998702641304)) (lf 136354006204568) (lf 3326247)) (node (node (lf 7010483411371519295630) (lf 15435956326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105015844192414) (lf 855774095328395300) (lf 105015844192414) (lf 105015844192414)) (lf 130857454854342) (lf 3342681))) (node (node (node (lf 1006739467) (lf 9298077834343338311710) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 7231817309306648477710) (lf 26941055082509) (lf 26941055082509)) (lf 51132727140365) (lf 8121147447)) (node (node (lf 10403111059) (lf 139646433361966) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 1044931877552914452) (lf 33538661720085) (lf 33538661720085)) (lf 14698569923) (lf 3293449)) (node (node (lf 12684845197) (lf 112157702848576) (lf 12684845197) (lf 12684845197)) (node (lf 105015911276699) (lf 792718202986954778) (lf 105015911276699) (lf 105015911276699)) (lf 51133398294605) (lf 3227961)) (node (node (lf 1335331) (lf 936831192509579286) (lf 1335331) (lf 1335331)) (node (lf 35737953509409) (lf 7674701309857208188966) (lf 35737953509409) (lf 35737953509409)) (lf 1007725) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 936853182742134846) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289283) (lf 7969849220534656024624) (lf 117111747289283) (lf 117111747289283)) (lf 7584194637)) (node (node (lf 112711552835723) (lf 810742495222071340) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 8191147080333092323342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 100949364644900102929465414) (lf 2072827)) (node (node (lf 118209782210711) (lf 138550545711156) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 6493974572352735019030) (lf 101717107957911) (lf 101717107957911)) (lf 103367511432038389123694614) (lf 3227927)) (node (node (lf 34636696870935) (lf 116561923440716) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 6936804522011184791584) (lf 12685107381) (lf 12685107381)) (lf 140202699612367) (lf 3162439))) (node (node (node (lf 1155205) (lf 9060220974) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 7010555458514021908492) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 7674701319752812838968) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8523735087)) (node (node (lf 927828394321764486) (lf 119858310889516) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62126769446957) (lf 8560289127390813863950) (lf 62126769446957) (lf 62126769446957)) (lf 8781587041621250719886) (lf 140204511707326)) (node (node (lf 5973155865) (lf 9298140897932261146678) (lf 5973155865) (lf 5973155865)) (node (lf 66524816023607) (lf 792716003963699222) (lf 66524816023607) (lf 66524816023607)) (lf 12691760790363645214744) (lf 3326241)) (node (node (lf 105014166282383) (lf 119860995244116) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956079) (lf 972865486616985632) (lf 69823350956079) (lf 69823350956079)) (lf 15637979301) (lf 3244369))) (node (node (node (lf 335897) (lf 927828389891784734) (lf 335897) (lf 335897)) (node (lf 1400875) (lf 1044913185855012878) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 8560289163674697580624) (lf 13758980291) (lf 13758980291)) (lf 974947)) (node (node (lf 14026940559) (lf 13825065006) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 936838887815544852) (lf 12148170915) (lf 12148170915)) (lf 1728595) (lf 3260675)) (node (node (lf 12550660251) (lf 117660227125306) (lf 12550660251) (lf 12550660251)) (node (lf 1116994424628641944) (lf 8560226081394077073430) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 104576584825608357357961290) (lf 3408175)) (node (node (lf 8191210140627843072142) (lf 17046683760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356260897) (lf 6789194543922755797030) (lf 35738356260897) (lf 35738356260897)) (lf 1908841) (lf 3473755))) (node (node (node (lf 10403029131) (lf 116558836432926) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 6789122473134578204686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 112713566560397) (lf 7986667575)) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 936852081955274772) (lf 103915996995749) (lf 103915996995749)) (lf 51133264076821) (lf 3244301)) (node (node (lf 12617777306) (lf 1135020364117164096) (lf 12617777306) (lf 12617777306)) (node (lf 9224227824150619963546) (lf 936833391063072794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1567303803656110156) (lf 3391803)) (node (node (lf 12013838499) (lf 846766896543399972) (lf 12013838499) (lf 12013838499)) (node (lf 96716463925156082222497824) (lf 8560226090190170095654) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 811051) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 5903597691702104670220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284410613892) (lf 7674737344151785357360) (lf 954875284410613892) (lf 954875284410613892)) (lf 2072813)) (node (node (lf 7527046280383705464964) (lf 819749694476828716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 8560117990604973473806) (lf 34637770711055) (lf 34637770711055)) (lf 114912858300615) (lf 8389566557)) (node (node (lf 7896026205551489900678) (lf 918834384642506806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642841255) (lf 7674566193072293806102) (lf 105015642841255) (lf 105015642841255)) (lf 122610110881991) (lf 3162395)) (node (node (lf 34636696838159) (lf 13691125836) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100905971885) (lf 8560118000500578123808) (lf 139100905971885) (lf 139100905971885)) (lf 140202699579551) (lf 3293511))) (node (node (node (lf 188423) (lf 1105984) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 8191147079233580695564) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 8560226100085774745656) (lf 5973286983) (lf 5973286983)) (lf 17114718415)) (node (node (lf 2214731791) (lf 819754091852234798) (lf 2214731791) (lf 2214731791)) (node (lf 97318323159184) (lf 828744798566531092) (lf 97318323159184) (lf 97318323159184)) (lf 1712209) (lf 8523849841)) (node (node (lf 12416458905) (lf 918836583665762362) (lf 12416458905) (lf 12416458905)) (node (lf 94300641436780481776779288) (lf 7674674279463350894614) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 12691900403601361141784) (lf 3260709)) (node (node (lf 105014032031895) (lf 139652204838996) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 6936768495413189017636) (lf 34638576082975) (lf 34638576082975)) (lf 15839297700) (lf 3424599))) (node (node (node (lf 1187975) (lf 9297978755151535980574) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 6936651389728249266190) (lf 11611234467) (lf 11611234467)) (lf 14698537163) (lf 111830139851395718072385586)) (node (node (lf 11879587985) (lf 1135024762163740718) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 1044926379994693652) (lf 12282388627) (lf 12282388627)) (lf 6107586579) (lf 3482023)) (node (node (lf 12550627467) (lf 12483166266) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 6789122479731647971354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 104576584825607806998102042) (lf 3260721)) (node (node (lf 1297054836638023696) (lf 138001326563388) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356162593) (lf 7674638259462424887334) (lf 35738356162593) (lf 35738356162593)) (lf 13282196222757367775272) (lf 3162463))) (node (node (node (lf 13624270987) (lf 9298140884738121613342) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 720654011879129102) (lf 103915460059277) (lf 103915460059277)) (lf 1062963875027697860) (lf 8120901689)) (node (node (lf 83418980840614172431630340) (lf 12080119860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167217918116) (lf 1044939574134423572) (lf 101167217918116) (lf 101167217918116)) (lf 119311307530437) (lf 3244303)) (node (node (lf 1302559) (lf 14362001472) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 7010510433512864399392) (lf 35738222026805) (lf 35738222026805)) (lf 69825364451407) (lf 3522875)) (node (node (lf 1351717) (lf 1130517867491098672) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 828759094633889840) (lf 14161584323) (lf 14161584323)) (lf 2056429) (lf 3359083))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 12148056227) (lf 882808887701962812) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 7305757426680649449520) (lf 1613893) (lf 1613893)) (lf 1958059)) (node (node (lf 9887652990688889487364) (lf 1144001175227334686) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 7674593210272011567118) (lf 103915460010125) (lf 103915460010125)) (lf 1062963875027648652) (lf 16711876792)) (node (node (lf 84022336846697872777953286) (lf 9298086853637220974644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 5903651740395191353366) (lf 34638441930775) (lf 34638441930775)) (lf 1761367) (lf 3195157)) (node (node (lf 18144022421519) (lf 16643981376) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 7010555469509138186272) (lf 68723570860077) (lf 68723570860077)) (lf 69825364353055) (lf 3375425))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999046) (lf 6493929530858903093260) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 98531217785703672605851654) (lf 999895880608481328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906480301)) (node (node (lf 81605370651179753903570950) (lf 918828887084367916) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 855762000700489742) (lf 1450033) (lf 1450033)) (lf 114912858267791) (lf 139105000063164)) (node (node (lf 3825410071) (lf 1035927976698970166) (lf 3825410071) (lf 3825410071)) (node (lf 855785096552530070) (lf 7305658333195195957270) (lf 855785096552530070) (lf 855785096552530070)) (lf 118211661586583) (lf 3408159)) (node (node (lf 88521357615255) (lf 119860592590926) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244535) (lf 8560136014899087638560) (lf 35738356244535) (lf 35738356244535)) (lf 1144036915530023070) (lf 3408207))) (node (node (node (lf 1368199) (lf 917509) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 936825694481678348) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 936853182272372798) (lf 5973352521) (lf 5973352521)) (lf 62129454063665)) (node (node (lf 5435957261) (lf 12482723886) (lf 5435957261) (lf 5435957261)) (node (lf 97318323159184) (lf 792718200033984532) (lf 97318323159184) (lf 97318323159184)) (lf 12396716465226405969936) (lf 8389599345)) (node (node (lf 50031738740763) (lf 102262098100282) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297241) (lf 8191201127926667378710) (lf 136901614297241) (lf 136901614297241)) (lf 119311374647448) (lf 3227943)) (node (node (lf 105014031999119) (lf 14630649946) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 828752497564123172) (lf 140200551866551) (lf 140200551866551)) (lf 108203214782563297027211302) (lf 3227993))) (node (node (node (lf 1384601) (lf 7822338308443889827870) (lf 1384601) (lf 1384601)) (node (lf 837764100167843978) (lf 5903651735997144842254) (lf 837764100167843978) (lf 837764100167843978)) (lf 1679437) (lf 8389566549)) (node (node (lf 1543675923) (lf 17046683694) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 936845484885409812) (lf 33538930286629) (lf 33538930286629)) (lf 14698602707) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 981896874993221696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 6789194537325686030362) (lf 105016045559979) (lf 105016045559979)) (lf 1126021967331803290) (lf 3522871)) (node (node (lf 10805829785) (lf 103360737280020) (lf 10805829785) (lf 10805829785)) (node (lf 35738221944865) (lf 828753597075750950) (lf 35738221944865) (lf 35738221944865)) (lf 16712016041) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 103360737542204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 8191201142220318539824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1126030764565676202)) (node (node (lf 9731940491) (lf 1135001672419229740) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488486564) (lf 7010555459613533536270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52232238784527) (lf 1040507)) (node (node (lf 118208171548823) (lf 9298140896832749518900) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 7674539171474529533974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 52232641372183) (lf 3326229)) (node (node (lf 52229017165839) (lf 138546787516480) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 792721501521838112) (lf 68723570810925) (lf 68723570810925)) (lf 12913288357382309134366) (lf 3260741))) (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 6493974566855176880140) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 7674692312553558081592) (lf 127008023044291) (lf 127008023044291)) (lf 7584210991)) (node (node (lf 711647915559436422) (lf 9298077842039919706156) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622121) (lf 972855591012335630) (lf 35737416622121) (lf 35737416622121)) (lf 122609439662223) (lf 115457101795695841518534718)) (node (node (lf 5972893717) (lf 113261912113206) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 6936768487716607623190) (lf 1515577) (lf 1515577)) (lf 972895731106496662) (lf 3211553)) (node (node (lf 88521357582479) (lf 138552290541646) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211759) (lf 936836689597956128) (lf 35738356211759) (lf 35738356211759)) (lf 811043) (lf 3539279))) (node (node (node (lf 204817) (lf 16912539772) (lf 204817) (lf 204817)) (node (lf 12416589993) (lf 720654007852498958) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 936857580318883910) (lf 6107537483) (lf 6107537483)) (lf 958563)) (node (node (lf 9731956877) (lf 138546787123246) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 936836688792256532) (lf 3959873587) (lf 3959873587)) (lf 114912791199888) (lf 3162371)) (node (node (lf 10404369013426501148682) (lf 9298077849736501100602) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1116994424628740264) (lf 8560181045397803286550) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1794139) (lf 3375405)) (node (node (lf 8191075032088930599054) (lf 138553901154406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139650796044470) (lf 8560145024297365651492) (lf 139650796044470) (lf 139650796044470)) (lf 130857454854310) (lf 3359067))) (node (node (node (lf 1812045835) (lf 113260301500446) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 7674539167076483022862) (lf 33538393350157) (lf 33538393350157)) (lf 51132458639373) (lf 8523800631)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 936849882931986452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14698569875) (lf 3326217)) (node (node (lf 12684894349) (lf 1135019264605519936) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 8560081968405024210970) (lf 105015911211163) (lf 105015911211163)) (lf 68725718605909) (lf 3277113)) (node (node (lf 2617548835) (lf 846761398985261082) (lf 2617548835) (lf 2617548835)) (node (lf 4362543153) (lf 855775194840023078) (lf 4362543153) (lf 4362543153)) (lf 893003) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 114355853819984) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931139) (lf 855780692398161968) (lf 13758931139) (lf 13758931139)) (lf 7584194605)) (node (node (lf 11611021453) (lf 7527082324569524437036) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 8560081961807954444302) (lf 34637904994343) (lf 34637904994343)) (lf 100949364644900102929465358) (lf 2089211)) (node (node (lf 6715326495144419672198) (lf 9298194940028278063156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 6789122477532624715798) (lf 105015777091751) (lf 105015777091751)) (lf 122610110882003) (lf 3277079)) (node (node (lf 52228882915351) (lf 9298122895628379537484) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107373) (lf 7010591498306157215776) (lf 12685107373) (lf 12685107373)) (lf 140202699612319) (lf 3211591))) (node (node (node (lf 1351813) (lf 112159246352448) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 7231916387398939181068) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575865442438) (lf 855785090444673080) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7449731119)) (node (node (lf 927828394254614662) (lf 11543642156) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695672337) (lf 693636807732150292) (lf 62125695672337) (lf 62125695672337)) (lf 8781650092566125297806) (lf 140204511576254)) (node (node (lf 10805780631) (lf 12214730806) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119913) (lf 8191147084731138834454) (lf 66524279119913) (lf 66524279119913)) (lf 12691900403601495457816) (lf 3178789)) (node (node (lf 122606352326799) (lf 126458065109076) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148527) (lf 999887084515459104) (lf 34638576148527) (lf 34638576148527)) (lf 15839592644) (lf 3260753))) (node (node (node (lf 598041) (lf 1134993975837835294) (lf 598041) (lf 598041)) (node (lf 3154485291) (lf 5903633721598635327502) (lf 3154485291) (lf 3154485291)) (lf 14698520779) (lf 811091)) (node (node (lf 10805715085) (lf 1035941170838618158) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 90166127788052) (lf 12148170899) (lf 12148170899)) (lf 5839167571) (lf 3293443)) (node (node (lf 14698143899) (lf 119859250413626) (lf 14698143899) (lf 14698143899)) (node (lf 1116994424494424216) (lf 999881586957320214) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 104576584825608357357961242) (lf 3440943)) (node (node (lf 8191210140077751713934) (lf 138555109113976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 6936768496512700645414) (lf 35738356228145) (lf 35738356228145)) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 11476770955) (lf 9298113863140357341214) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 6936696425724523053070) (lf 103915728511147) (lf 103915728511147)) (lf 114912724033677) (lf 2039929)) (node (node (lf 945853788618670227) (lf 918833285130879028) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916265447589) (lf 103360267517972) (lf 103916265447589) (lf 103916265447589)) (lf 48933972254741) (lf 3260685)) (node (node (lf 103364831690892) (lf 981901273039798336) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224218816401005428890) (lf 8560226083593100328986) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1826911) (lf 3440955)) (node (node (lf 11476983971) (lf 846767996055027750) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 6936804530807277813808) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 6493893502061884063756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 891809489417191472) (lf 1630279) (lf 1630279)) (lf 1941709)) (node (node (lf 1171471) (lf 7527091331768779194412) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 7674692289463813898254) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 122609573945547) (lf 8389566525)) (node (node (lf 7896026205551422750854) (lf 927841584031465526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 720658409925640214) (lf 105015642841239) (lf 105015642841239)) (lf 122610110881943) (lf 3195163)) (node (node (lf 52228882882575) (lf 138552156323916) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 7010609512704666730528) (lf 16980091061) (lf 16980091061)) (lf 140202699514015) (lf 3342663))) (node (node (node (lf 319495) (lf 139646903238720) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 8560081960708442816524) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1044936275599786040) (lf 7047028807) (lf 7047028807)) (lf 7584194641)) (node (node (lf 3288473615) (lf 12080021550) (lf 3288473615) (lf 3288473615)) (node (lf 11879678120) (lf 855766396733407252) (lf 11879678120) (lf 11879678120)) (lf 62127843434573) (lf 8523849793)) (node (node (lf 14563942553) (lf 927843783054721082) (lf 14563942553) (lf 14563942553)) (node (lf 94300641436780481642561560) (lf 828744800982728726) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 136903762043093) (lf 3309861)) (node (node (lf 122606218076311) (lf 1144030862041284692) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705583) (lf 7674638258362913259556) (lf 69823216705583) (lf 69823216705583)) (lf 1892455) (lf 3473751))) (node (node (node (lf 1253511) (lf 7600896314765679738910) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 7231799294908138962958) (lf 12550774955) (lf 12550774955)) (lf 13893197963) (lf 2056403)) (node (node (lf 14027071633) (lf 14630469678) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 828759092217905172) (lf 12550824099) (lf 12550824099)) (lf 14430150867) (lf 3514795)) (node (node (lf 14698111115) (lf 138550948364346) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 7231844337501482516506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 122610245066907) (lf 3375413)) (node (node (lf 1297071879269629976) (lf 792710506875322380) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592289) (lf 792724800056721446) (lf 4362592289) (lf 4362592289)) (lf 13282196226605859799080) (lf 3244383))) (node (node (node (lf 11476885643) (lf 126454441230366) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 8191075022739054264334) (lf 103915728511141) (lf 103915728511141)) (lf 936861435992506508) (lf 66527500640313)) (node (node (lf 10182981059645083369476) (lf 1135006070465888308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103366241173668) (lf 114355383959572) (lf 103366241173668) (lf 103366241173668)) (lf 14497259730) (lf 3260687)) (node (node (lf 18144022454295) (lf 14630469696) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738222026797) (lf 7674593220167616217120) (lf 35738222026797) (lf 35738222026797)) (lf 52232909873183) (lf 3244349)) (node (node (lf 88253503491431971867082756) (lf 138000521199664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8191183127821809025072) (lf 13624729795) (lf 13624729795)) (lf 1941707) (lf 3391851))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 11611218085) (lf 891816086956720188) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 7674692308155511570480) (lf 46734412161093) (lf 46734412161093)) (lf 2056395)) (node (node (lf 9887797105876965343236) (lf 819749693805674540) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 747675609643401230) (lf 130304812884133) (lf 130304812884133)) (lf 1695823) (lf 136904768684216)) (node (node (lf 84023517438318590189256710) (lf 116560312827956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 6493947550754970746902) (lf 31339772698647) (lf 31339772698647)) (lf 52232775721031) (lf 3227925)) (node (node (lf 34636831121431) (lf 16912449600) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738221977645) (lf 7231916398394055458848) (lf 35738221977645) (lf 35738221977645)) (lf 12913148743045081579550) (lf 3547567))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 7674521151578461880332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1044931877553274928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999)) (node (node (lf 81605370723245044590043142) (lf 927836086473326636) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737416622125) (lf 936826793993306126) (lf 35737416622125) (lf 35737416622125)) (lf 122609573945487) (lf 139105000063164)) (node (node (lf 5972893719) (lf 1135007169977516086) (lf 5972893719) (lf 5972893719)) (node (lf 828762948696850582) (lf 7674593214670058078230) (lf 828762948696850582) (lf 828762948696850582)) (lf 122609976533143) (lf 3490079)) (node (node (lf 88521357615247) (lf 9298140911126400680014) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244527) (lf 7674701306558673305632) (lf 35738356244527) (lf 35738356244527)) (lf 1144036915261587614) (lf 3440975))) (node (node (node (lf 1630343) (lf 1089648) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 8560226075896518934540) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 8560226103384309628990) (lf 7047094345) (lf 7047094345)) (lf 7583965233)) (node (node (lf 3288604689) (lf 112155286831150) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1044919782924828692) (lf 1466419) (lf 1466419)) (lf 114912858316945) (lf 8389599297)) (node (node (lf 10404224882845061103626) (lf 1116994970222854202) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614280873) (lf 7674701301061115166742) (lf 136901614280873) (lf 136901614280873)) (lf 1117012018962530456) (lf 3260711)) (node (node (lf 122606218043535) (lf 138553095848026) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866527) (lf 7674692301558441803812) (lf 140200551866527) (lf 140200551866527)) (lf 131407277777095) (lf 3277145))) (node (node (node (lf 756688309946728580) (lf 8043699237328807100446) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1417261) (lf 6493947546356924235790) (lf 1417261) (lf 1417261)) (lf 51132727140421) (lf 8389566517)) (node (node (lf 1812111379) (lf 1135033558256893998) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 96763197653012) (lf 33538930286613) (lf 33538930286613)) (lf 14430134467) (lf 3227913)) (node (node (lf 10805797005) (lf 13690830912) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559963) (lf 6936768489915630878746) (lf 105016045559963) (lf 105016045559963)) (lf 1126020317460381850) (lf 3178809)) (node (node (lf 10805829777) (lf 138004279394324) (lf 10805829777) (lf 10805829777)) (node (lf 4362575921) (lf 8560118003799113007142) (lf 4362575921) (lf 4362575921)) (lf 136355080093864) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 999902478013808700) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 8560136023695180660784) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1941613)) (node (node (lf 11610988683) (lf 1144008871808188460) (lf 11610988683) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 7674638246268285353998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 43435743043599) (lf 1007707)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 693636812161368086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 103367511432038939215151174) (lf 3162391)) (node (node (lf 52231030448159) (lf 113263388508236) (lf 52231030448159) (lf 52231030448159)) (node (lf 11658900736126696718380) (lf 8191147090228696973344) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 140202699612375) (lf 3293509))) (node (node (node (lf 303109) (lf 94567060062252) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 7674566187574735667212) (lf 3825541159) (lf 3825541159)) (node (lf 963883583311200390) (lf 846777891189915704) (lf 963883583311200390) (lf 963883583311200390)) (lf 7449927759)) (node (node (lf 7600770206283894702214) (lf 113261241024556) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622097) (lf 999877188910809102) (lf 35737416622097) (lf 35737416622097)) (lf 131405532684431) (lf 140203773386943)) (node (node (lf 3825475609) (lf 9298086854736732602422) (lf 3825475609) (lf 3825475609)) (node (lf 35737953558581) (lf 7010555464011580047382) (lf 35737953558581) (lf 35737953558581)) (lf 999917328870719638) (lf 3244321)) (node (node (lf 105014166282391) (lf 139651802185806) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211743) (lf 8191291205416773091360) (lf 35738356211743) (lf 35738356211743)) (lf 15906709701) (lf 3178833))) (node (node (node (lf 335889) (lf 17046757502) (lf 335889) (lf 335889)) (node (lf 15637815465) (lf 792711602964168718) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 999913472794525776) (lf 6107553867) (lf 6107553867)) (lf 958547)) (node (node (lf 10805715087) (lf 13690830894) (lf 10805715087) (lf 10805715087)) (node (lf 12282405043) (lf 1044923081459761172) (lf 12282405043) (lf 12282405043)) (lf 14027440272) (lf 3195139)) (node (node (lf 10671579283) (lf 113262180548666) (lf 10671579283) (lf 10671579283)) (node (lf 1116994424628740248) (lf 936831192039817238) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 52233044189211) (lf 3391789)) (node (node (lf 8191210140627843104918) (lf 16643981424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260921) (lf 936838888621211684) (lf 35738356260921) (lf 35738356260921)) (lf 127558852591782) (lf 3391835))) (node (node (node (lf 1812062219) (lf 9298086841542593069086) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 693632414114856974) (lf 33538124849165) (lf 33538124849165)) (lf 100344827939109294114947140) (lf 7986798679)) (node (node (lf 14161207443) (lf 9297978767246163886132) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 101161244229652) (lf 103916265447603) (lf 103916265447603)) (lf 8043744303020015894674) (lf 3178765)) (node (node (lf 103364831690892) (lf 13825065024) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150620029098) (lf 8560117997202043240474) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 68725718605901) (lf 3309881)) (node (node (lf 11208532131) (lf 1130500274231050272) (lf 11208532131) (lf 11208532131)) (node (lf 4362543137) (lf 8560181054193896308774) (lf 4362543137) (lf 4362543137)) (lf 892971) (lf 3539303)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 138002668683344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295802051) (lf 7674728336952530599984) (lf 14295802051) (lf 14295802051)) (lf 8389501005)) (node (node (lf 13758505101) (lf 98967589650476) (lf 13758505101) (lf 13758505101)) (node (lf 26941189316623) (lf 6936804512115580141582) (lf 26941189316623) (lf 26941189316623)) (lf 100949364644900102929432590) (lf 2056411)) (node (node (lf 7895918115861830975622) (lf 102266795671606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 6936696430122569564182) (lf 105015777091735) (lf 105015777091735)) (lf 119311441748167) (lf 3293463)) (node (node (lf 34636696870927) (lf 119860458373196) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 7674674284960909033504) (lf 16980091067) (lf 16980091067)) (lf 140202699579599) (lf 3227975))) (node (node (node (lf 1613957) (lf 113258757996608) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 7674638245168773726220) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 8560145035292481929272) (lf 4899528773) (lf 4899528773)) (lf 17114718439)) (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 720658405899026452) (lf 62126769446929) (lf 62126769446929)) (lf 8781650092566125265038) (lf 1148555359906676926)) (node (node (lf 12416393367) (lf 138550679928886) (lf 12416393367) (lf 12416393367)) (node (lf 94298575369917379513745432) (lf 8560081966206000955414) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 103972048106303450790821912) (lf 3195173)) (node (node (lf 122608365609119) (lf 14227996756) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576148511) (lf 8560289137286418513952) (lf 34638576148511) (lf 34638576148511)) (lf 15839592612) (lf 3342673))) (node (node (node (lf 598057) (lf 7600869293167915466782) (lf 598057) (lf 598057)) (node (lf 3959791659) (lf 6493929531958414721038) (lf 3959791659) (lf 3959791659)) (lf 13758980235) (lf 811059)) (node (node (lf 11879456909) (lf 1135020364117164078) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1044925280483049492) (lf 12550856883) (lf 12550856883)) (lf 6107603027) (lf 3326211)) (node (node (lf 12550627475) (lf 9298140900131284402234) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8560289131788860375062) (lf 1531963) (lf 1531963)) (lf 104576584825608357357895706) (lf 3457327)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (node (lf 35738356228129) (lf 7010555472807673069606) (lf 35738356228129) (lf 35738356228129)) (lf 62129454243913) (lf 3539291))) (node (node (node (lf 10403045515) (lf 117658348077086) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059301) (lf 7231844330904412749838) (lf 103915460059301) (lf 103915460059301)) (lf 130306155323533) (lf 8121032793)) (node (node (lf 10182836929063844724740) (lf 927840484519837748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 936853181466918932) (lf 846777897163571364) (lf 846777897163571364)) (lf 51132995510293) (lf 3162383)) (node (node (lf 12617728140) (lf 14227767360) (lf 12617728140) (lf 12617728140)) (node (lf 9224227823600260169882) (lf 8560289133987883630618) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 52232909938767) (lf 3473723)) (node (node (lf 12013854883) (lf 846773493613166640) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 7010591507102250238000) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 819747502366670982) (lf 7674485122781442850828) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 47834058006599) (lf 936845485690978352) (lf 47834058006599) (lf 47834058006599)) (lf 1941677)) (node (node (lf 43432789811215) (lf 9371765739143089799212) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169870) (lf 846754801445732366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 114912858300559) (lf 8389369917)) (node (node (lf 1253401) (lf 963870381587300406) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 8191075027137100775446) (lf 100617327796375) (lf 100617327796375)) (lf 119311441649815) (lf 3244315)) (node (node (lf 86441664369572614550798350) (lf 9298194953222417596492) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 7674692299359418548256) (lf 16980091053) (lf 16980091053)) (lf 1144036915530088654) (lf 3375437))) (node (node (node (lf 581639) (lf 13691314252) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 7674674273965792755724) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 7674701321951836094524) (lf 5436416069) (lf 5436416069)) (lf 7584194609)) (node (node (lf 5435957263) (lf 100059853537326) (lf 5435957263) (lf 5435957263)) (node (lf 97318323159184) (lf 936831191234035732) (lf 97318323159184) (lf 97318323159184)) (lf 62127843434569) (lf 8523817073)) (node (node (lf 14564139161) (lf 954865381221597242) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974297) (lf 8560117995003019984918) (lf 101717107974297) (lf 101717107974297)) (lf 136903762043033) (lf 3326245)) (node (node (lf 105014032031887) (lf 14362214486) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 792723700545093668) (lf 34638307647519) (lf 34638307647519)) (lf 57731273252903) (lf 3490135))) (node (node (node (lf 1384583) (lf 918821190502973470) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 7674521152677973508110) (lf 11611234443) (lf 11611234443)) (lf 14698504387) (lf 2056371)) (node (node (lf 14027202705) (lf 1135026961187029038) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 846773490995822612) (lf 12550824083) (lf 12550824083)) (lf 14698586323) (lf 3547567)) (node (node (lf 14698373275) (lf 139650460008506) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 7674566195271317061658) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610245001371) (lf 3408183)) (node (node (lf 1297071879269629968) (lf 846753702403866636) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738222010417) (lf 8560081975002093977638) (lf 35738222010417) (lf 35738222010417)) (lf 16712016103) (lf 3277151))) (node (node (node (lf 13624369291) (lf 10604118046) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 8560009904213916385294) (lf 97318390243469) (lf 97318390243469)) (lf 8707800064226900869260) (lf 136904835801273)) (node (node (lf 10182981059645284720644) (lf 112162266251316) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103366442524836) (lf 1044949469739221012) (lf 103366442524836) (lf 103366442524836)) (lf 118761551708356) (lf 3293455)) (node (node (lf 18144022454287) (lf 1135026961187029056) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 8560036935707285307424) (lf 68723839311931) (lf 68723839311931)) (lf 69825364451359) (lf 3277117)) (node (node (lf 10773096719422698307588) (lf 846777891659677752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161600707) (lf 8560118009296671146032) (lf 14161600707) (lf 14161600707)) (lf 1941675) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p24873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c1fe4d1180863442668c62519a1318634c8c609a9f08fc10f4ca7808e329a656c0431959325634b8c94829b1a5c0a64ca18d323282646c245191908860228220844701141114227808a089a219c047086510c60238430885f011c2174435808e10d235ac6950d691ace34a86b28d631a5435846b78d2a1ada112c0450449159634b85648ac71a5c2b143778d320dda2b4c6970ad1158634b85608acf1a5c2b34ced8d2e33b2058c041016102d602080b4822f010c08b41198086046208ec0430239046e021811a8167010405940ad808202b2057c041015d026e019809a822b010c08a420d806a083220dc03708350dbe34c836e86e31a641b843738d320dca1bac69906e9255e345895699bb1a5c66e46cd8d9a003a4c6c0ad00f201ec30648e980b203dc38286e49173190c3238bf2911b22e444688cd055622aa446c2b10566223245cc98d11d20a9c45c4d4d88660ffc3314d4b84c609846a4c6631a8f139c27480289a8b2f545fa83071659350e6a18b9307da2e0a6a1c3ef07e22fd224dc17902e601cc04d43fd89360ff421849578d1e1a444ab4be18b6e1a0c1248d3896f72dec1f78be09a8315043424b5d868a2d7269fc53d0d0934f626e84fe9a7704e409b86849a731a04341813f069534de26f866296bb0d0c0334b19808601141954a7794ee2c640c88b5c96c32d8458e819114f534d62d486310ce208542e147618ce6040c40b8761061934ce2278c5c98c709646314d3184ea18323d4c8090f5134be28b86629a5b0b843314d2b8d2209641da83589a53339c164832f0615349e3ab877698ef31dc32d4cc1859e349a150c6310ce2085466082a09a4f0d0417d478598e61e123f4c7e9102e1e9a294c53d0a511b9e40a86e700b11ede3db81db0f061cca692c13700cd348e28d851f03a534863e0870f90321c3a682c13b1a092036410880d0cb5224e47888a10706224a478c385071a23c2684c1db1a121c4a68fc0c703c534763e1870590361c1268dc72f03c5265e4d98571132d34662b7856d1325345e07281069a2b25f42b689769a27271c4ce856b1371344609c81149a1f205c3b0480f902e203c32d47c5902a1f12686c72b0def206437b4d0b83b61f14684c8150e5d32e639781da8b8319bc2878cb90b811ec63d886f190361bc2683c13d1a0b036c0334d0381ba019a680c13f0d0533fe01d8711020d33f6632875e8e73205439c4cfb81a6019a67cc13f00cd1a9e34986a699ef0d743bd855a89d7159c30684ed09d6097c12d802899eb03742674c6182a60e54630477b8ef61e1c3eb4cf38d2a18dc3594ce58ce63392351c6970d4533c634986a299df036c0f447bb902e1eea676c4df0ac11ff631584bd0bee1ff424947ab8fca1eaa675c0df00cd33a63c3877a99cf1d8c3f5c8090fd532ce2fb8cb30eed32c6639881c90571a441d28cb08f4720ac3d14cbb8b5232ea672c103061d338e21085c099c3104c0144cdf88a211ea66ec45509be159a62cc69918ae0dd462c82dd05be331238dc8190e35336e39886e98dd2016262bc6990c1609841318c5699b31cbc3b5c8150ed5335e12585e68ffb1ff441087a48edf1f843b74801900217da66ac6990ac619841bb481f81422a8236cc6d9103d334e20c847a999f18946674cd184ba0e54667c09905211f3641587cc995b03ac08e475189c2138c01442c1995a1d4215ec2c100c60af2666c699078e1ad2665c1130655332622e8459005117162d485c48ff7091411f85b68dc31b843fd85f68fab17dc14e87fd10421d4a36ec6dd0fa9331e04c82928f9f20843e74cc588c2117c014445388ae114c0144c9589ca16442b447738c4a32523acc4d70ad6154a36dc61f1929123e2d487730eee1b6436d87530fce200415185c5091e17da36fc6df0eb1330e1ef830a9983170c3aac755197f205c3f44cbd84b20a721a7c34f0bed32ee21085c499731fac40487bc996f035c1614cb58bee1f4c659c809100132c616683589853191c3208c28995f1f34656c82b10391d5e4048756843f011410f4cab87aa0cda654c33b00b21db4374c8050dd1329e1fb8430994b0114120821e99471c1440d872c829b13942b1414b829a001c0a54ca185a20dba64fc2cf0649327633085289937145433144c38c8e130a646c5c91919326602383fd08a210ba64bc241047e0a3264ac69904ba1832649c13f191d324631c84510c1932360228c8c991f01141218066991b088c01384328a4314843314c8b808e019a5d8c6430c8e2ec2644c2810589321e34a8662990b0bd41a5473790361cda640c23f1901320e09d81e8990301140f7822298ff01141218223002a019a63ec045048208923c9c8190f2531ee3b988210e491dc634587710aae0d6c3e686510dc2207435047718d161dc43bc86e10dba20743ea85550aae193c2f686a0833f0eec050819e8d4b1a4c30d86a4901731e4350881d0dc21dc440583590be6196a63cc5e90bde196c1ac8c77901e205c3ba4c7580c21512639c82b0ee131c616882fc98df1c4c40a86fa98db1a5c22a856698d705141b04c69882a00a2633c4190b7520b64168c6590421dca631c2cb06b1318612e837298bf1bdc40c87ae869f20843fe434d869e01941a64c5d8d1e135c2b6855298b71a3c0a2835c98b3159c330837498af159c27584ed0051315603080650589) (q (ReplayFast.packedGroup 6 0x396e06f84ce9cb30b3c1914e578bfa182c146447188e211dc3064e55825a039428581089ca713ec3314e51824203940ce80f91c8a0292727c7eb0dd539360668e4b80e202c2724c2db05aa0d42723c6ed0431382e0668e0a9c8b1c1c37d4e4381e2198a720c4a5016138fe07280f89c7b001c0424e3b8cfe152a71cc3130cc538de6fc80f89c6b039c07c47df8dfa1f7a293c4a10a4e10ba719c8011c631c44717c70501f138b62a78e189c57001c0434e298e7a1c2a713c30703da086a712c5df1041385e0358e169c471bc437c46b98d72261a710c0f71bf6041a70fc2e901ee1c2437a873b010e00241004e1d85aa00a270dc3071245385e0528e170df138660748149020e1c4c38f4e178de2021a70ac06d010a052438d86ee9c2701c406680ae8d1b33243464e1181b6320a707c1ed0401383601b80669c1701c404d49c3936a15b44e14e098ea213fa703cc771005381605e80bb1711380e03780a49c03032405f8a708bbb1b8c3ed85dc9127351c295489184b20a7a15dc0d10575201e449880706fe0e244484c7b877609640cf8c7b06b91af64e886bd13a5376634c8dd88d7b1af44c14dff826a046a6fec0f71bf71c14388468d8c721832319c6330d1936c63328db09aa719946a94ddf85ae0f146ef8de086e70dcc30286b29bf31bd43844df785960dec1ad4df580c20b0a6f9c3ff09dd37c669085369bdf03ac08b4ded8d7a274a6f5c3b11bd309546d14de7868237526f2c25d072a0dba6f1c103061937861e286b29bbf18141bb4ddd84b2316a6edc3cb0d65376616b86629baf0e0c4014dd5859e0be26e9c6230d4d374616c82209b9f0eec12c88089b9b0d043424dcb8bde1a826e4c0c10115371e0a2835e9b8b082c17e4ca1872632826d3c3931b4d370e12382c29b83113c31a84989b7f0da433145f78142112c15186df0bed36f63b5833c9b77352c1ba4db98c3a16d22a9c5f10aa536ae33386191b5536de30b899a9b6b02841504db384160bfa6d8c6170d4136be30b8cae9b5b082c2db4ce78ce2085469a8ce7061536ae1c686a09b5316a4338880e9b4f0b441b84da58d72274a478c63511e1098e13183729b47028431a829e99b7336c0ec4da18dce1bea6cfc44f014218d424a4d9d859a0d6a6cdc1390235366622885a09b2f090c1124d9582760d4a6c9c06109a1364616882f89ab30e546ac4d8f826a04526c6c20b1b17187c2dd4d8988aa35ca6c3c6231b0b0e7c3534d8386fa095c1ae4d8184ba0dba6bfc2d10cc535f603c80b49af704ec0334d798bbe34126bbc3fb083535d631b86b09ae7189404c84809ae3177c2e585cf0bf235ae3fd8d6a9adf057c62c4d6d83e608326b5c21f03de16da20ec41d0ba135a61fb842e99c30b4c67085009acf091410f4d6583ee087a6b1c61b19e1358603b80ac9abf03ac6aec1370229356e09f854a9ab309741ba4d5787260dd23f6c24d06951eae22784d90fce1fb43e787ab0f7e156c24c81910a25155e65785569aab01dc05a44f98ad613e43ac42f784160bda657ccaf0d41354e30c86a09aa31ab437c4d3782121c3c36a4cd38c3a334a68bc077015d341630e84190b6933de06980b299c71ea43e94cc78c4233c2655c4d90ade32262268552990b135c3dcc44f0aa513e627c87b90fa131e6075811498d709641b04c638c761ac2287c7a70f76143a4c6c0d1016523c612a87f68963180c258482187ee10ca40dc34f0fcd206636686d48eb311343ac448f8c6a123a275c69709d5205e3488cf68ffb112c3fe480b8d16202a40ac041131917062d485c08bd717ac63c42a18b520a82409c66f19c5204611c8caa8987111426148098d2231aa403c38b11e1201634b8d3690071a4463148018076345a3ffc24d1a091fe63128cc68eb31a3c3ac47f5849232123f2c0d719110d76348835c81ef00b407b41ff805e07fa100c02f040107f601781fc881f00c4207440b8062102a204c03108111036018840c811300ac044408580560212043c02b010d022e015808a821300ec08441078076041a082c03b020903ee01680fa814700e405140a580720292054c0390151029e01c80a6843300f410c421b807a086a10bc03d042d087601e821c81ff00b407f44118062104207ec02d01f903e601680f8884b00fc2124427807e109a211c03f084510a601f84288b8716a42e1474f90421d3a369c8050da51e36402878c8e8f20143a3473b900a1cea37ac8050de91d6e402875a8dfb201437e47b5900a1ed23ccc8050f311b3e40a86ce8f2f20543fa4745902a1d12389c8150e251c1e40a87068f0f20543cb47658f0e1d92394c7870e511efe3f287be8e4f1f9439347f7901220023f1c809100d1ee640b87b88f071e0c3f147d98f061f623c8c7830f211f863c187f88f971e0c3e5479d8f061e723edc7e10fed1e063f087808e931f843a4473d8fc21cf2356c81b0d591e2e40d878a8e3b206c38e46cd90321b323a0c8190fb51bb640c87408cb7204c32d46eb9022196a2fbc8030bed1b963ff85f680b31bb402c46e38dd6016236bc6e500b11b563718058801f1b5c00746d38da6003a368c6d5001d1b3e368800e8d5b1b3c00743598d220d621b0c69106c10d6e348835a86bf1a441af46a18d161a82346c68d0d59155e34785568ab71a3c2ad45538d1e154a2aac68f0aa91566347855887fb) (ReplayFast.packedGroup 6 0x1bc54581b318020c141848bf5191e2f527b6c40902ed1c862048b6710ee04f42788adf1eda28c406a8c0b0e4207a27bac0ad15151c86073817b036206b40d78c0d151630042a7806f02921c7c39087070dfa03f407c82e3009a04ac79c8bf517aa0c64121834a9edb10240418176881321dc09e8167146210245968e51834a37ba204cadf181613c4072812101f21c2437a8409180e0314235808700d201ac54580cf034e02b2204cadf0242039460584f11eda3dd4601850108da13842048c051e9610bc7288c0c9eeb048427880e501f21c0c387880101ba1bdc7ba8c0d099e121c2538a8b1eef01ac05c80a49eeb14346028d691ca3121c2528a8b00d602e47284f6d81ba2b7c0bd8f6d1ee335845454f6d81ba048427880e501f21c2437a806b0172021c23284d09ec3034c2674877970621dc7b08c0d02f605e40b980731e862cb40c28a8b019a02b27b2ce99022d3d8e39681da9927076466c833a90ef21dc6008b8318163dc46068f6309e227e456f817902e600cc64981db1e223dbc39580e3000e2cb437b813902323db45458f391e762f54603831f01b2394c7b28c02992702dc05d8a8b1eda2cb407280f90e061c3c082830506122fd46498bd490ef2e0c7b88c0d1eea02dc06080c9017628c46038a8b00e205cc7b681bf165a21dc057850d094a30127bacb831ec613c45c18adf02e63c447b780e3165a04e40dd81169ee32e0c7b18b831eea301c7b880b701762a2c25384ce9ee313c47b84f75970613c40648f709ee7121c2604f7197062b7c0b98f6f1e862cb27b7c0e51e213db60dc8f2c9ed714342114f698622198a7b3c24b19153d96018872d0e0a1bc439586f70e5e03e47a280e3000a001c0728b671eaa2cb45188043022e06ec0198067037230041148a8b1e721b9c5ea8443048a303a7b0c17b030606247b04f6382522b7a7b0cb2d1e5a2d9a7afc4df0ac53d7612883549eb7004c00c8066802f07cc17040118022005c0334f5985e2198a7a1c1bd1e853d5e74380fe9eab11b40434f5380c2018c18882ef06953d4606e84ca9e9f12747724f4d901a1f9c2e24f4b8942146c2174f4983123bda7a3c6390b993d160948e349e8714747964f4181ca1c1c38980f702120b8c18082e09e7f04e428e85449e7b00b40f1872d0e5e1c14373800501f13cee246818d01493ce614d80a29d9708fc7654f378916029279ac191052e028a799c1911c0539f60168e7c9e6300b409684451cf93cbe0df8d60811301ac23480889e5b04e46f744a980660354033449f893e12a43064f2b8f161e52794c63b0d6d34661bd83a71005344e2cb8c62932f34644cb8d129a3334646894f2781ce13dc2044f258a16041a791c0e705d203da781c22f1e053c8609c851d022d3c7e073812d09e603e468ecd1d0a653c7629180ef022d3c6e0758d109e3312b42174f178456383a78ac251049216da789c4dd0a7a13fa719c12101ca06547194f1183b6328c07c4f0f895a35a2786c03108821ba2785c06f01450eae1dc83ab12453c26173812b01ed3c1e0908f0581ca0412781c303066d3c0638480f89dff033403880ac9dfb01b40424efb820e3484299475d98e61d7277cc4a508613bde09181069deb1e3438a4ef3827e0d52778c5f50ab13bbe125828e9ddb13642aa4eeb8fb61b8a694c671075a34d410a8d289dd3036423a84d09dcf04fc033824d04920a3a772c0d909953b8e11083269dc31b0c4ad4edf8fae33a41ad4edd82ba05640144edb8c76167435b4df186960d5418086751be2042276cc43b07ea13d421385370f321f1a76bc1f705c13b5630f85b49da704e428f81189da304e428f85468a4b14943314ecf8e5a1c1407b4ecd8e5e0782765c1ef0419173e120824f0b9d3b2616e826106dd3b1e2e88d670b953b162dd824b0b693b0e30e84150b753b060678d609d7f11542b04ebd89ba198a6d7ccab0ade36ba409c5a910253aee09a81169d7319842ae8c5706ed387632084929a372e245d383d5172d316609b811a8f77157462c474d8dce346a370c25b04be3872327c2d706dd192e370874c8a231fdc375430d8ca2192c3278d0f0f760c34288832d0a621a122e0c4210b813ade34a8eb5859e198a759c25706b13ac62d984fe9d5f03740f44ead85aa0be2755c61d08f6120c2da80d90bca019a754c4df09f9327e1a08c9e9d4f10642804dad8c3e36b26b2c5e31aca1742752ce990272045c6888ea38a323a8618e86629d3f045c1e48118916722c4459856d116d224e0c88e168217008c00e810b11253a7614d821683fb0ba40fe4e9b82323a660778e9781da198a380c79d0e013a5600f8e93819e3a460d680ac9d1f04e428f8116890b13d407280fa88fb12142fe847c8f6f03243db84c09d1b0b4c16c834a9d1703dc744c3371d0f1dbc3854409886e0fd407c8e6308113a1600f809b04063a0e30f85b68b7f0c242df821a9d0305ec0564e7f8056031436a44af8b8e12bc2184e7d9c5e1b5a73dc5ff0c16120273cc13b019e383225bc79d0e3112c625884b69c8f18dc35b47359c8e1cd273bc5e700ca152273ac0df09a139ce03085489ce303642674e6f88e213426fac0651be939b6082800d042d39ae73180f89cd30b0c1268e67849e1a22732c5f90c06120270ac54f1c29398e3c8870c9cc304f42a44e5f80c6133a72ec67f0bcd))) (q (q (ReplayFast.packedGroup 6 0x3045c14335803a006400980231c11027e56f8ca9067e302404f83349c771d4427e409f8a16048401d802d0426038c00e83f509ea10343c4878b0f261c3c36b84231e4a02dc243809f02f63e1a19fcca9067e2b7c2d98c031c7638be18081010032004c01180b71c5e019a71dc3f50602048401d8101005a084c01186d500b21e4c3c8840d09e2392c72a82231c76351272ac5bd0bbe109c28285469c970c040808e2f827e087c6a24ca9886e0cd219fcadf024200ec0168213067e30242d98c0307ea34745fa8e2f1c9614346068e5500b21e4420684f10a8a150c09e86751a8632a272ac01d0032004c05b8067027a2e0c06080c9017628c46038a8b094e02bc77281c108ca2d9c7938c0a9c970fd401d821301c6006400981090e2a1e643748423016e121c033813d1706030405d8e499462392c5454e2f87ea00ec10980e30032004c28281090e221c543c587990dd2108c05b848700ce04f45c180c1019228c4603840b08ca3b9268ec03b0426038c09f867f1eb63e5405b85051a6d12de25b8426867f0cfc19ac5b31805084e1098bf5045e2f541148023066a0882637cc6f02090cfe27a83f51caa3bd4206433584262fd411a8bbb047a303c2d98c0315be08bc5ea8f89165a014c2de85c9180a0cfc6048d1d0a160cd476c433f84262fd411e8c0f067e177c2a1821317ea008c114822f17aa007400c801313f2351c11b4537827a12a219fc0190026008c00e875104262fd41178bd5045227e411bc023043e0b6c3314213804614dc00c8013004600741098751046e08a44fc8adf067e30147c68bd504562eec7ac8d491d610cfe11b8f89165a08a419f82e31a9230242858229046e3524604821309e2015c02980e3069a19d4717433f842613c411b8f89165a015c029822901c603ec38687cb067e300c7248c090a1614ca724c13f0cfe35247248d958b660bf219fc0e300a6084c27880fb0e121e3402b83f50819084e7c48b2d067e301410982e305aa3b3c56f82fd0b66300c68e8c09027e38ea68ec50b00ae014c24284f51a3914de11b8536842708dc11480231b2a0cfc60282371f122cb402b822900463524604850b1f2e088c5ea822b177616cc60183f515be13d420687890f261c3c21382131ca93e5e11b8d710699352609f867f06a114de1148d94867f08a411b80231b2a352433a82370452008c33f8f8d18122f5456f822b177616cc60184f50bbe30247c48b2d00ae014c027801d0032004c011802513f210c421984870a0a351c29585370cc612b43e080f115161bdc19f4f8d8b92088a767c2370452008c6cacc0f04623e326a4c2371f122cb4029804f0452038c4fc8adf1b2a0d345c182e305aa198c0798b6702fa0d5676781da867f3ccc5b34237867e2eec1158bd5062a300411b8c0f05b60c046a4867f06aa30226a4c2db003a0064009802313f23e5c6a48f949f2f3024180833f177608ac5ea831518020b6c1aacf89165a27e43318adf01e62d9c0c983549f2b04fc2a4433f85b627e419f8663181e08c45ea831518020c047c48b2d09d2138c0798adf16ce064c1aa8c091f2704fc2a2435586aa3e462798c0a86ab3e2459680e318fd0cfe19f83549be304fc33f8546867f27e456f830105c63d641a0833f09d2138c07985b316ce300c6f88547181137c67c48b2d00a6038c01284850e061c3c0848e55020a14246028191181a3c64545435593f22b7c16d83011f122cb407185b30cc6300c27480f316ce0d5409f813b18122e0c27a817d18fd0d567c48b2d00ae014c11480e3004a0d542ef867f181210cc27a8c050a1637c27c7c0190026340a717c5371c5e1f0a7c6c21f17a93e2e07b8ca303b13e264fc8e989f0f02bc5454f85830a05fc59680eb16cd3a5e1fb841a8e3f04f44fc871f165a06c478e8e971e411c7e09e8adf0e3e00ce01985448e3f3e1438f86f301ca048428288010e221c1407c84f309ee3024601813d1f0e2a2c06781b503d13e1e28d8c051f063e1c5b38167146202e40438f37014a119460384871ea13e1e7c1851b180a050c0a481770ad603547c380bf180e11d443485991ea13e1e79b80a5180e121c23a84ca9f0b039409087070e2603e408384f109e6141460487df827a15122c5c0bf091a153c05287df0b153e0e035806f14623e060b38b669eff031423480869efb11ac0434f7980da021a7b6c12903123dba718c5971e51342621c842290ef153c43c4721824605f4684810688130944033403390ee10245b38721165a03a40198e31032206545458c0d019e320c5fa81251ef2301c7b680ac9ef7137c2b34f6d80d201c47b68a309ef3033c25380b29edb13c40628f05010e1bcc38380f915bd38c6019840916ce1c8459680e910ee38c405b80dd019e03546038a8b146201bc78280871c2e1bbc243848d0e3630340a4854d0b413c162358c0a9c6300cc43b883d827a07a20a3c76f0e2d00ce3908b2d08122d9c43b817b03ce00cc60681b5036e2a2c0378e3118020c145fa830917aa090c18080e9027a13c4730883d028e19fc38f8d390e0e2b7c17180fc9c6310245b3817b0e422cb407484f115be31fe0908e311e0920f66008301060a0c241d283b917ea2f546478c7f19e620f2019c87703ce05ec2048b670e422cb4074813d09e2302c2a78f6d00662b7c09080f90e061c3c38d8f050292) (ReplayFast.packedGroup 6 0x302a084c08904862f541248bbb03da0944607810b0426009418481090e2e1d2410d85bf1d3a16f46028ef91515042607188e90211042e603810b11d3048456f47218c3a16da085c10b15bd13e613c860c82170224031810b09f2031405f8e488b0f122468444f9821600b401d80890426038c27c8587048608fc1228bf51776303c174844711d113e627c87148b0f00b401d81010112084c07181090b0e351437982510dce111c60744f9805a084c27c86e88b0f042c0058b830112018c00e880102f602bc54581911f062d9c0b38a311efa302a27cc089004a111c21c8c0f180a1784218410b805a00ec044821309f21cec08586e9088e303c122824b04a22f545dd8bf503da13b617482008217002c5c180c514623e0405f8a8b090e002c5c180e309da041c38c8783021606d46068c0b0a6b153c2c344ed817e13b454544f98e2a2004078817b0112018c00e81911ee913b60bd810b8112018c00e80ac801703c409180e302fa3bdc38a879909da2a2c27c8c070216014429a8487094e12946068c050846002c29dce2d181514d60448063003a02c227cc0e301921c82276c0bb0217038c390409f832e3cda044c09f18122b7c7c88089181e027c604844902162b7c07180f90e1a1f2c33b853a899b129421744af895a06d470944118f3a016219ac42f09423c6460380bf151508de075816e82231ba439881da813f044404f817281e32d9c04fc0f301e2027a0a0c17d03b504467c48b2d007602246078141180e111c09e853102162b7c016821301c6006400989f90952019c51880b7019e39fc37486d715161bdc387871b0e121bc4257806b03223ccc71a80f7010e3dfc08381490aee19a426a84f882172b7c090840681132b7c00c810b011204a40968b830a6e3022044c10b022202245dd8adf005a084c07180190026133411b8c090a6e2e0c19a80670a9202dc06680d90a0a2a2c6038f850822200459680eb0a3e2d9c602806f0872368479b44118e221c1407c84f10a950cd600c85370426038c011813f17ea0ba407b87090e760cd42088301043d10460718bf50426350c74543359c1e2f5211bc10b15be038c7c880f90e121e3411b846509da300c2208410846f02240858adf02223e4429a801d0136395c07180f90e121cec2988213046e300c78683350c3e0a3430286a7003a026c00c8013181632a40b384eb132d32a65c181730176053c7b84237803a00640098023004a106c3a882368a6b084c07180b701b23cc460342379776084c4fc826703fe08dc0f68bd489db038c7c880f90e1a1f2c0888213003211d46038f31088a02fc05b80c9151614cc7068b830a0a04d459685090a1630347878c04899b042c0448bbb15be133468e86750426038c00c85370cfe350c5fa82e901ee3a1c19e44cd8cea042c0448bbb15be084c071801901f21c2c3b784cd181214dc33f8d4317ea0ba419e44cd81c62b7c07c870d0f9619d4012853b0a6a10ec2828c050bbe10ca085cadf13f2042c09084cc821728c42768adf01c6006400980f9195202dc06080c501722e0c6038a8b0282019c60481351c12042c6024e09965a1c0c38780e3003a3a04792410b803a00640098025094a10bc05781b5021532a651884ed01c62b7c0888213003a00640098023004a39f465484651c1214c42208c031c76106a704cadf146213b46548c091e0a301c0a081789953038c07c87090dea27e465444ed95be13b468ecf91181132a6043806d095d044601d8111165913b6278808917762b7c10980e3004a27e460584f71806106c23284ed0cea3a6433f8b2d17ea048417480f70e121c2c37a873b0ede080419c80091c5e021a276c46501122eec56f821301c627e474c8b2d0242152c09e813f17062fd40608e1e899b3a6459641118046009401f803d099a30145ea81110b9210ca266c03f007a30147c68bd481130224203cf891659027e4fc866281132b7c071801d004a027c60285b318060224220843f1812301c7a58c0d02822e0c20384cd02421104604801301c6009421f8c071e9630340a08b83080e322c27687150dfa01444fc84cf090e3ccc257cb67090b03cc7214407831210fc60380510242034c06c8a8b146201ac7b180510de21c14043840701f1050609e8f8e8113027c60285b318062b7c090803b005a084c00c80230282121403080b70daa1b9c38786f3195212bc5c184a901ba033c5188c07151602241338ead041932a600e80190026008c4fc867f1a3a3e541808d471eb20d42242c121007600b41098013191613b438a84850dd113b609e8b83027e12be08080e3004a12bc606851b08663c642e48a8b1a8a3e1408244af820206247a481050a0a0c046468d44890b04f45c180c90176301c545833f894a133a0a0c09f180a16cc6018adf024200ec080821301c600740098023181213d42d8833f041a12142578c8b028203e473e870919521e340b380990822302c2818d85132e119c2768c070ace3d3c2b14ca99462031405c8c07099b390454544af89ea048401d821301c602dc73e448580460834090803b0426038c73e8013004a27e405b8c8b02762e0c06080c9017628c46038a8b04f21294257847109990cfe56f809f180a16cc60184f5024200ec0168213003a004c17182d50416121417c87090f1a1ba420880b708ca322c04d813b1462)) (q (ReplayFast.packedGroup 6 0x3f1e2c786b09f8b0f243594fc38b2a05547174ba9954a2d240c28ba89f83113c0a283a90afa205a35bc3c90d6d30ae0a28c2a91170acc158888a9bfb03940908dfc8b9718dc2e54cff8d5a048467f46b78b361ada723c59d1c8d3efe01b80350b753ef61e38da69b771c7416884e71b763dc40ad82051a8d3eee1e38c608a4b115424040f5808e351c29280f48f671c1c3d94da782a6369a662ccc50cc53e9e16686651f4d3ee61688d4b1aad33161698cc485ef0e6417b4fb7981a198a7dac6650d163ece26a87549f4f13547d34fb19f1a2fea66ac56d19a9355e1688d569bc719cc6f14faf888e13027d6c09905793eae22587f69f5318d43fb4fa78ce6202a7d2c7470e613e8e02280470ba1182e305828e9f43085c3a387149f3f0ec46d14f8d9f1a30523d8c7b109813e760528f9b9a1a076a7ccc3d507d62ea26fecdfd02090d56073812906a93e5e65181da8eab16a43aa4f91804a009c696446f897a11ba7c7c5b3051d3e361eb8b8c9f1316a431787f69f0f009c20a8f0c9f0b0b6c01445598ab217d41ae4ba587be0fac5d24f838eea15642f8880e8eab19bc40745c3853a1d542e14f818c6e17322f9c6910fa21f5c4078ce90be60d82615c56b18553dfe0a288168f5710843d58812976f2edc53f819d16413df61fd8f629eeb051422788168f7f1efc0b24f71883616ea7b7cd8d1aee3ad27b1c41b1b193d662288480976b00940b24ba3890a05925a2c0d701352c5e6d18f4d0f9e1d4a53aca75162e06745d1421381d6084a550ca7b163a06745da4a5b95422d140c68a5a954306240c28aa09e9f13cc5644f4d89ae15f4227855a9e9315f43ac4f4183123cf60c68a5697fb2ff45498213030a2cd25ebc21517ad3cee23984790c191d7e2d48671042a1d7a615c4d7089a15625cacc2b17ee0f945ca4f378bf2180c23d4f358bbe17325d0ca9f174206145a14c698c3a16d463485b69e67106c7864f3187f2106a793c5b70b720fdc30e841a9e4b305457084f31825006622380189e4704e408b4cd589ae156264ec0df0589100620084ee8acb3354305856490b73274688852e90ab216c1d683af10a9216e42d83b111813c4623e8481006e114a3dfc02109dd196e33985a908423b9432d83090f7e144a634c20518d13c362dd8ec5041917163f585c49e0b0b5c1e183769df309641668ef5842a0dd6185829d016b1d5c3b140799aaa02d403c8374998b198416a8cc50ad13bae31284829bc3009c1ff8e868c9f0b446ac464b9bc218143274557889a15bc2ab4273855609543258272883b1ea43ab862d0142368c1518647041e107424b4eb385960e0475945f78c6a17da772c5a91e993b660908f409d9f04a479e4e6f81b239ba6ddc6991b7538fe3038e3e8767062c1d94ec382463dba758c1291e213a2e0958e8a8f5715f43d54d4b8d32352a6a6c0471a991ff630987fc9c770e6471d4d7f888a35fa099c44902651c5e0c88716813f02fc04f458b80de162a74ec06f1e6905060918140912702e44494e5d84a23972743c6371d8d108e21d84229a3b04ac68e471f80861c7a73cc12b1e45395e05f8f3a9cab04a407c4e178172385a360c2511cf107f611a81fc8d731b0435c4ded8d9237b2261c0cb0985392e1ce86a69a9309446a44e49848a3e32720c3411cb1204e31788129c0b02fc7024e0181963802400c12110011f9612687e49a9f07bc6a74e3f890a01fc0b2464f878a193a606c2d51819361630789b70c2a22c43088d851371367e2be8d9e83cb079c0f280669c77082c3fc8ec304be096c01482d505f938be22a85649c5b07bc1104cf9849a33e23afc80d0ebe0c2a390c7210835387e22280cb0da90bb61bd82ec9c1f128421a4e0983723582211c5070912108a0ffc1ed03fd368606984a70382345a6bfc48d098104ce11e81330dcd317e62f84c09a3b0ba407f4d09894e33da681c3f103c533f60bf8f0a99530fbc0f14c998bf218141464c7f8eb61cc2019c0d9006531be1278cea80fb01fc03e860c8b8f037426844a38b8e128c2184c678ff60882606c2d300512d9e06e817893f3037c26548e9894e1d7606984ca85db0b2c68c875d05d91c7e09a8d02861f0b341878cfd06b11c7634c8d7e88df112c23743b381761cbc37d81e10766029a38bcf3301d231ba14fc62d053d1bf61e18da68b7f080c0fc45bd8c3a120229dc0cf1a2d12d6272858f0ac1101e2ca86b4867f039463f4335824238fa109c137062e04520eac4b110423a5c64c8639096902267298544806711d404d400b880e23a400540199dd6176a005c00b0a0a0224032801900663022085c42f1e8e10ca084c46b01e301ac2de401981e2002c2848c0d0a16301401280890a0a10bc2508c07088a3c645458487066a00ec080821301c6064470186fb0e261b9c082802f1776092411f8d4480271874633400b95be004c604812701c63e4407c87030e1e004c604812700162e0c044806500c6038c083817b03d1004e0848bf5024a002c5c1810b02020224032806301c6007400c8013004607a40a7803302f62d9c6a381070e2a1bf429d81d5036a0cfc29741d582f6075438f8c0a8b7b02e4043453b82f606cc0db8a8b181a01bc29d410980162e0c044806301c604246008c83035206cc0bd81b7151616f447481068b7b2d9c0378c0d01c61c4438e81490a9e) (ReplayFast.packedGroup 6 0x1d2437f4e198a9e143470c4e51870a1a82711c1351ca1270e711808490e315bc438487b8ad615c443d494d933225340a2886a8edb270c4e64747824a0c1c822833b0e8e1db2828c12303b5413e7e485389d2301c4748504d80da030c0424d03818e340a823c0e7208d0aee126834b05760f2c797864ea09706b40f450498192076a477c80711dd411e09480f6a08b08bc1838216a087095c63b504181763d9c0514f9d9e163d9e37b872b03b13be63388631076a3be26f6cded13113c9e0d98c829bdb37b44ec4f0580c601940f44e8b85d23a2a6b5c0c720692f2617382e91791352e06089d78252076235cc6b913ad304e7e4861a9633260c35d8986878713746ec401585ae0f0c00a8b191a961bf60a98f04802b054c00a43dd8c3e177c2db403787ba304a00ac015006e0f0c16b83770bfe097437e8f0c9aa314f4340494789ca32f24a2c94512921b144a34035806a3d9a661ced30a3e009421740fb8486087a006c0fb001a080265ec043008e14ba052cd5101491fbe79a861f0bbe35aa3f3c5df1e4d1d960358f9c8dbf18d416683a50ce6085465d87e70fde319436f87651a56330c65e40b599ca02d41514fb783763c6a4e4c3a90afa067c2278259028a3f042ad83e513921f4a70ec6311c391ee63e686550f713cae19181bb064d34d67958426998b137c8174cbb8cde32ea4eac69708c23eda4c2c69709ca163c662430b8ce20c2a30dc98513aa186c69a4c5b84b2368c6938c5a9a6b261467889d49017195432686530cae202a66cccd903c50a763168d35042a190c14e503f8ade1a8270ec3b51a560854693829c84c30b74130837696732cb40c28a8a952f2a5c0c28b38903f105c280407980f2207a65dc62f197532fe12283288dcb18bc21085a90dca0d3c65f87a51c3a204a793c6370b963c9c2e6503d8b3635d2666c59b1999325e64b82248f9f1a443e74dcf89b205142ad47cf8afa05142278fa90eee1f4c392cdcf0cb2156a0cfc145089e067c39287cf18ca156c32c8c6aa0773e0c3e9453b834e14ea81cc3011a9d40de1e48cf2a06b04bc0f18cd9066d40ce2be8f489f5309647d44f499a6615b465745f38be6156a19cc76f06711cee39d876c8b8b040410785138b8a144a3d5c66f0f55273e8198f48930b273c36489849f1704a47c5442b88563b1a819cce31b3d40c662a8ceea05f116c2c98560a05b12ec6c4502b8a7a16825d1c07d174540a606d82c49bf337e419a502780ee0592812c59d18c5408e1e486b4a04307d4193452b89ba14f4295501f8b361ac2736c7a909311c4e38987451cd9407603580a2a0371464331501985be0dda80bc0d70589206e40d8d34a02b0e4c6c84ff589b215dc3dc4fd98aee36ba659cff5196626227c3cca301fd32ce6b18fd88dc30e646c68cb31b8a105c3704e7d81ca39f239ac22b0e693a7630e8f869aff02fc6bf409f80de027a2c5c1990b1536a605e8e9c8d8301043604cb38c3e0e646c6820b0526371420b808f1819073e0e780d103a50c2e166830b1a55317612c8cb31a5521466d486e4901f0ed442845e989ae15b40ef86a10bd217b440787d118b9404e32189f6a023092c17f500f89ca3afa806c3cb0d693c9e6a78f269f7f186c7df500780de401a805ce9902290d861db83609a570b346954e2181ca38821acc25906b1402612d821ea00f064470c50058c2622b277dc1271df53eae30b8faaa007180c24147f78d22095c30a87f6a00323f41cc88aa8e6b07b439a82009c9f16a47278d349f071fac69a4de9855637a2778c09108ae12026e5c61d08a600a420a847a9b4b02846e049af935e3f1a658c25918ed17562ea887c86c30b3434781451ffe3e0c1b04c7786b232c43504917803e3a1a472c4cf1cc917de1df85a90bed1ae635c8da513b1208e021804103950c2e10a87751a1e0c2a2a9c917078223120efc823103a203c3e6855283bb077402681de8cb718bc32d4809876a23923dece99023917162e287bc8db3319436c8dcb06b117de10a85f686c33bc41b045f18bea17c463b88089fff0edc16681450be53ff61dd88029ff71afc4c44ff99fa625ba7fbc3970d493fd635f8fec9fdf0f247e64fc99ac63f227f5c39d0d493f267e48fef130d36963628da4905305142b68c5b0ef233a436e88291fd53ea62278fa89fe71acc35a8ff18c7616827f7c6c51fdb3f244c14feb8d4217b466a4fe98c0a0a427f3c415080515a60ae84610ad1082610482fa896b115425a4dc798e6371a7f2c17302f201cc0b24fe3819e02ba6eec3bb1bb93f864ce89ad097a27427eecfdd11fd3e1616c8f849fb705542c846239fb63f1c0aa89ae8737188c1cd86a69fbf3f547e38367135f180c4d74fdd922212f44814fdb87963f522c8c59102993e7e17986629bd7358c1d049c98eae3e7a4d7c4e50b1e15a24d2c4b50c063f1a44bc69709ca3ad2441cb85165e061454647d5854e37aa2c2c5a90c6208543ea420984120814110457f916a0a9c470457b8af6220c2c2857f1349220e4e4857d135d073e0e981cf00ee02c243cc87912260e1c45b487987120e2c44b457b910621e42bd886c8dfb054c37e4fd98d721b1c4ec4fd79c9a07327eac58f0d693f4e2c98c629fa30f242034fcf8aea35d27e6c59b0d693f2e0a985a09f931b1c6b18fc89c9718847254fc98d9627426b7c3931add)))) (q (q (ReplayFast.packedGroup 6 0x4114358509f88063032317c413005102d610a8581084202d22e0c62f0b813dae34185e500cd39b66ba8cf319cb070c1e5477388a61dca204c13b01ba10223b1c61f0c1902d6050863519ca02d43b185f51cd920e60208838811304fc64d808899b310e47b5427984f207c60f8820c821f007408780ac813f122c04f87010849003609582e900192f2e74c8eba833305fc0cc4b0794ce2d640c28b0695f32f2c61a82e915f10f0600f8cd887730ee41e0422383ee088a451c10116c205f40c28a6e8d471a8c2fe8f7a87830f04451509d81a2019a832c5411ec93cce26480e099b30074170494b808a091403347cb85921f2a46ad09d1e66106c84f46298c5a18ac31488d49273238425e88d2915f08f40978cd90679226625e88ae911341944a54887910e191c3218b74910f2da43208b6c8e2f048438b48098c8630822a9c1b902dd0f0644483c111310ee61dc888687570eac4af880912710eae1d58552a13f07cc2dd4ee78ba63b9a84ec025004e0b8244fc0b10399223e03285448e8f07b43a34887913e0ed444743b9877a0ee4443509b88be1184014509986821a0a4e7c4bd139d41ae1e286b48e9b08e43a6434b80c20d2a1b8ca25030a28720b0c2df02c20dc27e7c21f048609143414f098496094417d49758d862c624b2c53d0c35258e4b289750ade258a4b2c56d0ae225922dfc25b0b7d3a2e0738e8a9db703947844d2188ea106a29cc0b91df9049e09385391a42419a3fec5a908421ff20cbc1970f0925ae7188edb022d234646882b30556231a468c96b054e23427d0c02d0252031c36a4713845a1c4c37d80a3000e00247d04fb9836e33ba053c48d014d3e6e05c8f9b1f5518ce1de86329f0b177c3414e2d8cb20d6a43ecfcf0aea318c4d490230afa21f26e2c23f1c590e461c882d11b8933f667e86ff042d36d6124834a875f0ebc1588db49dcf0cb43444147832604941828105028e204276ec29919f933ee1838dfc8a1f04dc0d7906a892719bc210862f0aee113c26c850f092520e641c8cfa930b20e44c249d5907227520f2c83903c91b8641c86e09b9720e46e54eb990723e1207ac83901e936ee41c8dba9d5720e47dc4d6f907235ba634c83918d11c7e41c871e9c7720e471d4c0d9072303267cc83919f1351e41c8edc98df20e46374d0790723b9a670c8391d71332641c8eaa8f7720e43dd468d90721a32647c8391a8d322e41c8ce0893720e424d4b5d90722d7262bc8391a0d1ffe41c87fe983320e462b44eb907213aa60bc8391991114e41c84528ea320e43a84a359072323a236c839191500a641c802880cf20e40334469946a11b460f8469183111b62368c16946b28e451b84671469425e116823917c542566038c0509162a2a03fc07f08c5365e1128d97048a1a223dec65d0f79417631b822099d720e46754105824a04122f4c68b0bd109ce3168272a0b300fc82c42b9817a0ae2658c2cb1961414606090508e8f08bc3a342bb81a20aea62dc3bb18b5216e330885a833f0eec0cf4ca9825e32a2819c66520653ea63478fa89e9319947a44e518c323942793c0cf1e4d1eae31787aa86170ed418540f7824203da6e8c0d31ba14076068905c99fb02ec67e4fab81724072760c1a71d81251e2c7894697fb05ec5fe42738c2a09ca0efc68f03bd20a633288289f331a2c7d54f8d9f323e32237c61308dd424e41c824f1a0d424672b8d0d20e503de07280f6a0b3032482c409390721064271875108a6024c241508f8d762132846c17f14c11afe35f861aa117137429e84fca11317e42fe84b2a10f062c0cd8b1aa10b2a9c0c28b4ea1070c0c1eb88bea10302ec382872d20e541fe28e8d9a9a17342c8274f1d826e3c7471c900a999720e47c28cca9b470b3c75e4499814218b424c84970bea191c6d1507d84da4132204c839081141ee7688e9707ee147c2f2861d0ff6042a82dc0bb20b541e609582e9066d41de1fa8437081941d601580c50dc541ce0c681daa0e300ac05c86d49ba31294057452989ba14a23f4c7e9092535ee41c86810d0a09446bd432586523744192506f85320a5c5f64a8795222a1c14a8aa4a0db189412f8093051d41ae18b900a842706ec10950699946078a833c127020d419625e894ea0c720e40338cf9049e1a0a692c83900863492830c0bf0916029a671c3051e0d32be332856d195e3352423cd9f19c63d32149c5f90c0a0a4a41cc847107132c63338cb09f070e0c6eb8e1d0eee190c7c14cb1870632c27dfc6c50c35212e0c5819b1625211e42586c9108d212e7df884a9c3b096470e505f8d96186a821cb9b07e22ffa65dc2151975305e2358c168eb315b43328617195e1d6273ec4911c2d34de0898328963f00ec73e4a7d807634da2abc6170aad06660cc8191163d295653e819514a93b7e330850089ff198427f4df79dbe1552186c30d0fa1270e30c90428f0b01ac05c89c320390fce1f987851bed1ec6078848b0f6139e67148e7885730a5c15c4f17832e3c2a727c17102e60a2c04d47cb8ce2393a25bc7cb209d0cc625b8800809f07b4028804f0e921cf43ed821b1e2e0cc42ed505d838a02b27d0cfa10209416e073817f1d61416621c86e8a0af10f43744f2f81a23cba82ac72b03b5414e1288e0c98ff078c63f82b88e9b0fac3a64e2182423882822c1b70d6539f60908e7c8dff) (q (ReplayFast.packedGroup 6 0x45a134c0d5027609a45e88249146a12a45f980411b522aaa08bc04305e604140b68c4305c613c457f826d16ea039c07e87030dee2864004813b055609a45e882490a1e1ae462384e309ba3c5c08b81ad155509b608282f302d2059c321826c8efb388c0d280eb0ef909b617184f10cd6230c323826c8efb368c08a426d8186310c628869f07ce09b41c7877d0efe1c1c37a8e3d01f9041617984f10c862ec417181051185288e5368a01830a2c324f3caff18a63db45a9494584920bf2474c64717a122fe0e09026811709ac045488d817a030c50d42f385e6222e1cc81939116064a417c1291f2e03fa407c1f90ea104161f8810487ff0ffc280476f80d637e23b4c18d030a2d5a362c18503162af2187c18503162d2a179c2f3061d1afe15982b1105d0bce06e82f280670044019430f82f20364179cd0509a1083e01f9056832722a415588ca828f1a5424284df100a057481784c9099e016c6454105825203fc6518d1e820303ac08c40098c860a9400481011736031c82184f115e204a417182b682030fb40828125047204041cc839d00120b8c2788193159e051c19a4193824a08e468f872f032636f2082c3ed047204041ce82e309e2041409580ff028f1c2c3b790af067904160048101047240541718ac1159e031c09782f3020a2b6c0a38ac70d7e2bec187820e8d7f04bc35f8f02841f083c1e54147818e08e4171830f15b6031c4f3823905c6051c57d83032069051e75e814685e7198417981710a023ba446142f385e62b5c1cc816b144609ac45441058012041417d46bf8ed60604766433781b21342187c301206904161718104841f031c0bd81c5041e294a0a3c1bb1959041611c8acf018e40e481a410180120b8c278810117362bc461880c702520f9415b410185f200240808147024a2e9411c866105c613c40bc8501020a3ba4187802d1bf60cd4183870916fe2fbc82c8bf2861f08e456d8acf060e35aa0a3c009028e05ca15bd06901fd083e14b8f9c828f00240a38178832f339435841938d8a22320a3c2e3047200245d28101028e04ac27880ff0e161dbc19e8709005a0be4167866109fa140408281931e363d0c0dd86b51965064e5908b4d20b23ba45a94105808e04120a3c2f9059e19847568ac1028e344427e414795b62e940dd8afb052a203a082c17902e61984039850107ee3032004c2e309e200240828af1020205b40b48a4116de30f406180e701fa1c2437a8f7908ca11ac2e38c3a82030be41678100820b0b8c2788197028e0c0416782f902da05a468283ed024a08e46fd833714462b1c58087670ed2030c074806d0e1e1bc4043810508d606540c88aff160623a4529414787da0b8c11c8197024a13c480a80090d7e05b40b4814703260cd4385876f067a0e74857419394462b1c58080e90326030c1e5817b036e38545814147828e0cd438486f5061e0cd4385876f0e121bd409282391bf60c1452182b704d62f341078c808d7f0404004466b8c8e291a187c2b307aa0ada107c33d19e632ca0a3cafb158e03a40a341978472002417184f1032e0c0416782fb05f208fc0b68169041e04ac07f8dfb1d121c2415986f5056e0c8418742b7948641345b8420f808a279c5608da303ca2f2a0cbc2390012083c80a819702020fb415b430f9452413458842b7873a0de427882b702560b8c07f870b0ede0e8c6fd833d0cea19ac4a286c5061e095c80046b98a6e13f215bc9e7158204d40d7900a832f08e4004819707da13c409582e301fe1c2c3b7833d196633cc64082fb05a6089a0cbcac115f6412c5298299020205b40b48a23158e065c0c9c26b1a9e2b5a080cd4f05fd002615b8101056e1ae45f384f115e20cd438186f705c60a945b18009186e064c80a83ca832706a40d98b6f1b522a6a004c309001237f4618819302d22dba35cc3ed09e20adc35c83350e161dbc09282a516c60b8c85646b987da1ae456d8e1b056d1ae615b810182020b3c1934009866a1c0c3768309052a37f410b819300122dbc0b38a4104da030c6fc43238d7e1ae215bc2b715e22b0419183ed117d0c8e15b8ac113ce0b3c7bf83229187191c57f48bf826a2b6c4f3904b14a60a5c4078afb035e046c8558114901f0c0c45f42b785c613c440788c3056e2802461c3ed101f396480a82e309e242c459f8be714020a548258a9b017a230c1db880f034a2dbc0738f0b1c8a03f2825c135019e412a858c2a516c60b8c278812b01fe1c2c3b790ada15a0cf2857c6c5130d42b63628feb130d42ae16a8ebc9cb30a945b182e309e2396450083ed1bf528065008c37167e04d40d7900b1eff06bc6d18bca9cb30a945b182e309e20e8c7448be7052a0adc72c88be856f0acc1e882b7186205b40b48a4116de3bf407386f30e0e03f2744c3d51bf704ac74480fe9993114c6644bdf8a92152c28284f117a720046fd8334968b11942788e9684ff09fc5a24b6396c62f4c11d822d17cd2f4e5b18bd304622ffa5b1c22f047a08e45ef4b058c1a157c5d147bd9cc641da291c5230f79098e131802894cb11347bf480f874a203a389c2970e25295619381ef0b750666532819914a929965328b05033a2d8a854c3ef07e22b72853c96f125a42941978902a14b26a44a788d3061624b2851cc8303d204f4342502b9ef640aa6fccdf9010942860c8833ea08b) (ReplayFast.packedGroup 6 0x3f438186f70e3602a40a485510a9e09cc51d81b10b3206dc2ce8549193e0ee451944fd80ca2aa4048807d001213c449c8177128a197c330877d09fa1404330817704520194031805f05c607a40bd81ab02a230341fb852f0a920d1c17f8247047e289455d88a795ca2b9c23588a695772ae40cb8a8114ae33ec54441978e1200ac05c8ab5032d2ae619a80ff02562caa55ac7030e121bdc37a8f77097a03c2343c3470d0d28965128a20952b2a3c3208a94832f2cc40908196947b19040848c26946f28f43208a36944b287451e8a37144a02fc5514aa9812205b435280910282035403e88d114371a0413448d1827a07a441d81e4828302440b6807d0d4a050224dc49b0182032451b449b945a03145c4411791a229c405c8a2c812302440bc839d0936045a4f7c9ef14362aa24bac97514f1286e06280bf14352aa651780b914f127be06080c90176287a4f1cbf907ae30422b9c54f0ae524e61ce849b80fa0502048c07d022e0244107c39d028309a41a386828123018c02f89450122126a08bc07d022e05e40b8839d0726050403b82690efe1a54341848505de201445f8165037e1ad20cbcc23041e306a0a0c11702f20e74514814104d2150415e80e1056d051e43086c91101050608b8179073a28a403e8c9d04d205043bf869518c61ac434184c90bf2180c1778e5309050506171800900fa05c40bc839d155209a40a0814714e22e3451689ef162602e403580f70e121a0c37a82ef1eaa02245c3414780fa35441c9839d00120b8c278877f028e426449c817b0d7d050603e8d5102f20e4c1ce817100120b8c4f1877f1076051c0a0909905de0bd433181970d7d2aa609c80eb1e8609a43bf8d511d3e1ad2551c447163d2a6658d819d175d25d68438ba6915f2a6452f8ce3154520c60c28189152520be52f8f6d155119e60978123157505065758a2115922b7406090a90cf222ba08bc11714523fac529854104d1045e004807d14523fac80b82e309e22a6c09f811702d60bbc4178887149609a43bf8a3f01ce35441a0869501fa198c38284e30e5a0464418888b0c8205045c4482f81b20ade41d8066822f28a454d813f065a002403e8feb202e0b8c2788173022e292c134877f147e35446f386950202121415b882f0d92318c35a8975135a29c45c4848d171d20be51f82b70d92270449b882f1102040c59683e9162520be364817b02a6070c417895d170a0e9c471411781b2045c0334a9b80fa3fac341826892eb25d44174a53808203340334a51958a2b9c5728a4f0b162ba2525ce051c022a3a521c1291f0e076215bca3f056e29065c4864117210ade09482b6947f2bac3208ae4945301f450cc6810d7125164a282f8927304a407f8ca3127127565388b13033a2e3a4bacf4117f91b1656486c5149d24e60ed88d1818202ec50e48a795d228845278e7d15c504ee56c8add15c22b2409d908291172ae4589905b14ad20c65c88aeb152a416c5b6411780b6341424d407d8d72045c03e420981b639a208bc399022e19fc6d9407d8d72422c03e8251068219fc7f58ea90a0608243bf883b03ca1afc1c985b318e11c2e23280f084131ae4845807d06820d2433f84fd09c6046428186611d523fac128832d0efe20ec8298d9506f20e4c17a86bf1192065c0b88e4d012e07342ba85df0e1625744c390a511c6270449b86df1399065e3308e6d02a208943a881f90c0a065c359407d8d72422c80a8831073a222c2a0807d02d2082433082cf0a021dfc41d88c9114e079c7b548a791a24032104c83100fa1ae4445839d202a422c78488050efe20ec34a81e520ca1afc19385df04111c2e36483391152095c4a143398d161b244b3898112f61ff44b7408d8e160c1c19c407d8d72222c2a08831073a179415e877f10761a5403388a70a02198427084e305f616c41028029199202340b8807d00ee18ec79948a78d2a150480a908b09f6105c7298eb505a6229c464900d11a2351c2d0483b90761b2442648a7981a3dac04688a691171a1435c483185fe0be433085b30a011ae67f582699f7e417c4c3413b95b20a6c527400980121ae409d867f04d10d4e4b3856f12f900ce06c803282771ae409d84dd1f2a09a6004888b022d04ee00486b904a209a409d8831059e0d4a134c0090d72094415284fd1cba04fc41882ef05e209a2474c07702dd09a6009850102f2105c474805b04d123a670680111f46326404d48319fd620c235cc88b0d71234681585a107f227522fdc5fb0c0e1202464c63b204a376a453c15102e120ce5668abf030a2942418cc8706451afe1e588a685571afc41982ab1061229e3598ff120191dbe5768a3f15321dbc59d478187ce350a3bfc9751bd91ae66d981928a1f261c1c288a8867b04ac7ab833c871f292c561818515690bce25e896e856b24e4467426d817a29e2134c08d1819045e27e85030cc23652082c105114a12f445341058556234425e88c881230b5433080911915002615284f100120bcc1368887020a190c171866b1186030c07380fd0e121bd477e907d04d623a417a864718850416321810502da0bcc13682a5110e002417184f11186039c07e87030e161bdc3c081170c8e31446218b530d3e0f9c134838e822f191c17184f105e6230c13682a5110e039c07e870b0f0204140b68c5118861a7c1f3838f056a))) (q (q (ReplayFast.packedGroup 6 0x150435985f90c0a2b340208e4d158d2b3635986050bf2150434a8acd1046072c0338e9902320d0c567c5e50d052b361cf854102da20ec5634abb873e3eec00481e71449178e2f18066950f0ad4524ca49150e2aec60a4acb9d323ae408c4ac780ce418c683828f04961a0a546c4bd214d29065d88a408e2735943894a7b9c7e12ca531cb1d033629ea13cc61d0b6e36e413c8f3a8ed31da45468a62958b2bac59b8c0f1db62ffa389cd4f05f504965a78c3917e22a9c0928712958706ec7964ac18796330416782051dc52afe039809a84cb0f2c13282d92041065e5b48ae5151e065c610445788ae16f2482c90511f504ee55a813a9537157c54d49e382be3f2a455cd1b1156278a55ec5d11d0e07dc64343d587aa2e0a317c4530c5e28aa131cec902c2098a55dc29b17b92ae62da85b71ada394a55bcc0d05f12ad652182eb05ce2ee2558cc4f03122d3a554c967130e15c44bb405d80ba1512436c28905fd21a643484bd10d91c4e1838712953705742ae909f0cc52a660bc8177152704f40d581e8951b062455946b996c61ae43734a898bce01942a34a8391462c3a53fc3fb0e4129ae09c81008b97172c7c0842f004e087a533c3db1869293e0f7905c949b0a0c6984351827e0d42477c13911dd1a362fc86051f3e0a3a143c24f028109de143827703de1a32524d06f150d22062288eea87cb0f944404901876a248a477c6951ec922962fc8fe88cf31d444524417878e074a107c679041d097e30f85bb051e394c20b825f1d724022456ce5308f922ae1f583db1865229640f802880233d6c0088164912b201c43c8986870f0e1c47a8895071624021c3c8a5130e0e1c45648a587120e3445244f989f2241447744f996822a7461f819b09f10e06403837b070222aa521cbbb17ea0ba456f4925954e2bf45228b73169e01bc6fc486190c2261c4be894312f6199c2bc81450aad226e1c683891135248600b866289f32bcc19f8b4085130a2427c491f95ca2da454790a1166124764928921123e124c48e460b8bfa182a51ecb69151e01bc5288c1f16d2306c5988bf9184204ac70c4a3b856a0ac447b4a3387920c92517c139069a044c2a44a2d8252336a515c0290ea2100a512c17102e602541d04915863e07dc1134905920a289457982e9178d24361748c38921305c41408172920b289417382e515a5239e30886152009237e241847b012e133a46dc905122a2434249890891af235c46d88e70926237a139cb7d145e2e9c1398a78945304bc6494a2597862bb41758c2c944300fc01e80391505277600f89dc92e3054c0a783a1040600a224dc49b12e1083e1078ab7024a2b2a44ec3011dae286a0ecc1d914862cec1748b229133226444e430f861e2ac224dc0c7093525c624d80cb018628ba4b4c021176904161588104863707dc18d82e0927724ec0be818316ad24ee588818916ed23de48d84bd123a25c44b988f71f0624f248dc8c712da246c49d88f51f0625a250eca7f1642066c5d54a1b943630cc5a3830717d5286e50d8b3b06062c9a50dc30506122f8a50cc30506122f924fdceff0b3a39324eec02302c9251641988d10f0a20bc0c28939831a2d42468ca9914f122be27184df1fc9229e57b833f168d1df61f5877c8deb29ac0c28b0a87cb1bd461683e517f1162e5ac8a71171a162c5c7488197122e5c1ef8b9e8d7300ec35c4785818e292a136c26d14951df60638c7e83b30cd438187050e1e1cb40ec80c9017622ba33cc1290cf10a16142828b0b6d1c6e09f8f5c84db032c13647078312414237bc353130d0cf611a82e906791bd61f083eb180d1ae601f803d16490116022824100cd1a1e13e82bc86c313641b0455197122da40be8b30871f2c1c0be888a812302441c744fd8d0a09a21dcc077037e05921b8cfbf110109ce14d878484df01ac72b420f825604a40908b14834f0dc45164197a102411a0a4c43f081903c60788ae48283010484e40fd808a019a048c09102fe05f45244091956e0644526407d81b60b0a004c07d1b5a01f450c80910012033c020813d00ce0504048813d0012033c03e81e9034e083c0bb40f197f22cc467d8bda8153065470c4009812202a400480f101ba01f42688e4b143503c606e813d09a2019c725883a801328a40488aa901fa05dc0048e2321161ae2004c009012202a4814807d155203f40bb8a3704de04f417184f1029205ec0f381ab035211b445380f1032d09be05c80c5151d065e55c81970e06295c5448a8d0e1e338a0cbcab9156a065c611823d17f10526004807d01222aa4054902901fa28dc09e81e9016e28fc54d80f1952a0b8c278806b02922cc460380f71bf21c2413786f5177a03c4178846913f6394a0a4ca3d0de61c1c19a8641166d03f604880a920522aa407e839d00fa286a07ec0fd03ce0e7446840fd82d20e7403e8009146e03f4134908b213237fa07ec39d00fa002417184f1110e28fc07380fd0e121bd40a38a95147a064459840a99552024402f806300ca13f40548177128a198416a81e909a2054464540a9812205a41c9839d06f22aa427e82bd00c601f400484f109a2397c2328cdd12ae02a434382688153121c032806303d205ec17180a91c2e299c5278a9101ce01b407e87030e3605242a78a930b3a1dfa054c48702f60b8c5158a1d144228e44ee80e700de) (ReplayFast.packedGroup 6 0x3e4c0478047198e0d944fd87df0b2a16740bd8575121a1abc0e483c9078e026463a888f058609b42a18a8f14f205cc1718379032617a407887130c7a23ba2f4c225191a17a2547c6830a850d96023836491df22b41f790a906aa2d92456c98712de25f47a489768e272c4c5c08b7919f62b222f4c7130ba10dc633285e886cb1f7c0b841eb998e0dc2023c08f008e29da0bacab515ba0b94568404782ea023c66e8ff303d6025c04c80090b4218ec66386952146011c0b983a106ca39ba023c1eb13f6023c66e81750b4207ac04b90a30a82114431d8cc7096623bc023906310e907ae004808f19ba05d42d08cc70d2a3fcc228817102ee20f42638d7303d622b2446c0c711192a0e57e864715cd29e653c817282eb023c0ba8a7695033cdc3594a77998e09a20dbc8791a8505d62ce808f001206dc0ba84cf02e64114411c60319a505d604b81e702e906de2a0859d14ee133c6638823036e0f1c53cc17101320e82411c6950d6617e43018e6508f63bc40b689fb1ca6104c4118acb039529de04b8a6d83ce05c252ec62504b60a3a3c2c5f9200509b63c2826c856f092c15b4a4b9cca1aca184c30706122fda523cc1f024a02f45534a01842a28023a3cb3317f629245ee8747177d2806540848b17b1097e12f8a4702fe2802523ca6d02fa297a51cc22f17d10bce1798966871f0e3c43a4a379a0215122eac5d50c351a8e1f886a2944b3f74323863d056a2224658898706f642544d64a238c8e261c4918d4511520e3447d41e58d063da469c408f83ca023c4c7c6a504d1079604781e502e525fe1f4897987c62e020f2c08f03ca25e241fc83f109a15bc4214979907a03540bb41e5811e07940db817292db222415a8fdd0c8e18f45488c1d1962122c4d6496381ae32dc02f906288cf132444482b51fba1bdc158837b18064254233898e83cb1acc04781730d4a20ec0f28acf0bf23c524a6c6af0c192496461864716e62d3c0c88aa691872a44599819116d504960928c1e90f7384c43ac60b028d19ae51b86430cd5219e4338bac811f358c047486b947e190c461408f811e09a242fc86b0d92217a42ac6c910a915ae4b1897912da15ac4bf48718c8e11a2430c9970e2f218438b428589920ac414248678c8e2e3237aca770dea05fc0be8a5c8c17118c512860a8d4729045c4867f07da2e5a305c60b0d46288a432ca41110e05fc49245cb910e05fc54a42bf857e21d44388864857f21ec433887b0ada21aa047cd63011e0afc7e9899718ea172c7f9883d02e23bfc34a8ea51505218632388609117198c34182ef1a711546158829e871f3c8409c8f5a857f172c0478c75111e222c1c78909057d0e3e6b1808f0b96222c264838f0cfe23bc0b88e13147225342a883f115522a0a2a8c551028d28e64348a258c8e118a4a6cb89175a2e5c1f68aa8871f023c2e5888b0992290444381711c260e3c492817f028d2496547864315550e3e70984c910d223bc351838e911731d441e45cb811e223c63a82c31116172c4fd81708b97222c04790250b2a05ec48681c907920f1c1d185cb0cfe358c1d184c906f2265c22c8647169e2a9c57e8bad16e630e407480bd07e204947c58d4f05d22f3a22cc4c908b22fec60f8b8d07de22244c389231f4e25ea2e5c88f0b96247c1ce8d38923f13244cb8717056a218451d8399020924360e588b982721512449c339130d222e04787de90c319046134717983e190c6284217979e243457e408f811e0af410b46a382fe05f43238a5e8c17191c12f4463960e0e3e1c7817f02fa295a1c7ca7103222c4a10bc463011e085c70581710517033c41e421788c6085c04788ef1fa63fcc243828b071d11665258b33171a3b0c573438f832613c46b18147160e0e3c445819114e10a2e00486951ac605b441e83a101ba0d8c729828b032628e45998b6b152211a4449428b8dee064c142c46904f71b244ce42778c520ad444483590eee1d5c323889084bf2c6c53c819116bd085e23185a10d46023c004902b0c06201435981eb86c60e82047c4630a82023c1408cef02e1023e231828503d63f4c7f9863b073e0e5400485410d2a28940b888ef011e0a2c13d860d08b20f2c41d8b5d1d721a0c4a5832683d73f4c7f9863b073e0e54004826709e20de434a816d107a018c02d80b701ba033c47783cb04ee0c043058925123e198c12f84e109c619fc18a88871172042c11684b3182e07ac1a982b1042e1d0c3788efd0c86291a1a9c353129a218447e427791de02dc02d80631fa63fcc31d84870d2a0f2c180860b1ca6097c33f888704ee1bdc3238ae716661c5c5484277910e191c23486c91299097e33184e30d060c9c12f85b1040609dc633460b80b63b7c7a982db05b21a0c60b85b309660f7441042858012118c2a086950b42137c280902b1ca60a146778908850b180c359839f072a182c5128171050a19fc563c83b1ed5182e0b6883d0c163d4c55dc5b30d052a0e0a388a39506228c8468b6088c700242318abb078e37aa55dd025157606d45634abb88c61acc2fc8cf10012150434a8acd03962aec74d4acd8d6617e467886030c0a05b404083a104c20ddc16f883b0cf12b1e72681709577377c1d044638012165481286951f762aec56381b707921abc0b8808f051609ec306846309c23e4200dc0671eb6006c6964ac7a04a)) (q (ReplayFast.packedGroup 6 0x27ec3318d4d080212ca0f9c69519e63fcc359855d0b26157c2fc86050cc610d465b816b051a16cc0f984031a8d025634a80470216005c09d825b02d61abc04a816700e619fc7a18485058a0594457855f0a0216bc132860c858b042c02380170276096c0b586a5012a15040b3867f1e860dac1e28d9112c620141c382c51d96083c32381b70dee23ec5fd8bc915cd0b1616283e503261bdc60f42c5836e288a12dc095008e005c09d854102ce042c33f8f430d2a3fcc35983250aba164c2af85f919e212144b1816b13c600244908cd3058a083a04ac10b008e005c0b58dd30a8219fc04a8ac6841f0f94482413b802e042c33f80471e8614c42ce81c3035616540e08cf30d660c9421a825b111e31d465b8225041e0c2455f816b1e6e16cc17f8193027623b448188bd1402243a184c5f902d61a9c04c8997150d096e0238f43021619fc00b859d038606ac2ca8cf3064a15044b1825b0d6605ac2fc86a70612208c359430980e614c404d81530012018c1628225041d096e2a0804703861acc2fc859d19e610d4085867f1e8606ac19281c10b2a005c34a853112c6096c7298cf1150205ac64c82f91b02092c527820f08ce0d944b6425b8d2a1acc24286030bf201cc0b58c990d4e07cc2d9883b1455088e2ae87be802f096c00b815d8c3a149200bc15d0fbe005c0bc41d99552219c1799084802f011c085869502ba096c2ae86631e8619fc0ec888f18ea1f7c00b836b0d5e164c2af805d0aea358c2ef843506120e8454d85af04461832184cd630abe164c2ba86950ec6088e1298339135a27344ae899d13821a443fe40178b26345c2ae8695090a19d467986b314960c9411185f91ac60b0c4f18179002e23540c98f9f077221545bd86c9126e0c2459743b995521d1a00bc6050bf20a3c346801685cf1a54242836b078a198c170cde109dd096e0ec8ff30b4218ec08580470d2a05743ef83fb0bbe12141dc82e682bb042c27c82e10d5e011c34a815d07f600242ae850102f207646b1881f0b5e0e84582825b1076351a27cc15d0216011c34a848505c20fec35781d90772177c17343fb86ce05e20aec1d902ba0e1e2f48cd2811b2b7c5fa8a43165a2f545dd82351a3a04ac046415d8216177c0ae434384f61bda173c3430b41057608580470d2a0b8424285411f72358c35781d90cfe3d0c760815d0b4205a41a18a9300c6016c173434392d22e8c219908885cf002434a836b078a056c72982250cf216fc1a18387032611a45fc8ae505ce23fa1c3c193180d0d0e438838703263514494415d8d2a1214402836b15260f2c02d815d05b219e2170c54103b2042c33f80470d2a3fcc3598a4b0aba17e4302866319e212140238f43064a1574280859319e60b844f18342864b33cc65f8324868735540bc837913de13c41a180090742227413388590ede25d41f78922868700241fd42e18b2635542788f43152633bc03181690012057c19282250b660a441628a1b09f10b1615a8365112a04146004273832604ec162420f943622ac48e41d9808e070c35985f9035607044f78cf30b2a16740bd810b0cfe3d0c7328cf103b2223c63a8997064a089416182e083b3011c0e186b30bf233c4732810b0c0a06ac0e089ef0cfe3d0c1078cf30b2a16740bd84f10a82054c1a1824f057a0c941128267001205e41bc868707f6286c3b78273114e0f640ec86f715f90fee15a8a8d06ca09ec47b436591120ad41d38900868703840048a9907420adc14742e1950e049205ac3bf0169042e0858a36858b06dc47d410b9a0a28dc341804706ca042c0b58073058a1a54242834307f6059400488af100a07947b4806305c10fee34a868306d60f141b68663001234e402f82490486203a1a1c0470d2a12141b2810b02d61a9434180731fe615742c9880513c6002441d83fb00c60d0c170ce8505c10fee2a0869507f6019c02d867889271a0c1b4cf691115042e08582c502f1042e341836906ca011c34a8367090a042c2ae8f690795042e34186af0b420ee471f89690966042c21983151cd90da6162817906d228da1fdc6830cc604fc74643698d06011c1b28ff30d661a5424288050a8217e4678860506d20bbc1d0815d1076341c0318e8d0cf10d961b2859d008e070c6798435038216540bd82c51e860fec663816b01320af41368a410e2e064c51f802d0252076c396872f0e0a341444785450eda04fc1928ac5044a175c35c43fb86ca011c0e18a4a86cb011c1b281c30d6617e42ca8493111e32dc1fd449383861acc2ca86950a82258c38b80090bf233c434182b317c2025441f8b5c86cb011c0e186b30bf216541b2888f18ea0b0c1fdccf110c10e3e4aa895312b2124c4a743658d06011c0e186b30c0a17e40e082c519e2054c004817907420d943438e8286cb038441d8d06858b011c1628365008e06ac0b486af0d2a00243418a930516018c0f28d3909c215743258315021629ec2d042c5808e0b141b2cc7515250b1602381ab0d6618142fc86950d0638440b4800902ce0a44159c5f91e2a2ae2048c3fb09dd023e54485e70496004a023c08f008e223c63a838f1e7e133c3ef90251fa6129c1b2847719e23ba404c82c5028e024423188a30dea22cc27b82b312ed17a622a8d98871f011c63a888f058617a441e808f198e0d944fd838e8e270d8c33145e9808e) (ReplayFast.packedGroup 6 0x83c6a786f7024904162a0801100361ad44b18d7518c610d473883c707463934358817b0d52358c0d4816d00123d7c082867f107602542548a3d049632640c9410580221ac42fc902317c103c631d88e4813b054c1d0814f02a225c452e8028804307943218769176d006e00886b10bf233c4134809d00221ac43018d7518c610d40bb802105f2198434182ff0b66100c00d82650416379c6a78d910d6a041417183cb057a05ec3ef816f02a2132455b82ab01e2066441a84bd106d088633f834705ea29fc445402180221ad435881050042318c00d8c7511c907ee0c9894f11a626a470e892c820b1a5409c82848043008404ec67f044100860bb801b0fbe0e6400882bd073a0e4c1bc86b10bf21ad41d18c631aea223c63a8ac102f6408c112802104e605544cb819308b10086811817b0992239c15e82e31aea073444f809d00423dc40fd8105032603c2082c62911120ad41298277020a2244166875311321d3c138429189123362142ce991d3d09ce0df8d5482eb23ec0c9817484cb180c2fc826508fd05de0088c63003609940bb41e583ca27520bbc0110d6239940bb4117911a045a132cc75099d05de0bb801b04bf37d42a241e590623cf459a419992fe350a0bbc19900221ac411081770d6a2b0c33f801b0c0618142fc8d7518c610d41d18cf102f20d9c1d0828f0496080c12f8d55201a3b8c33085610992265c43381e5012a2ac212fc17702f2004435885f919e21ad40cc8367074218141478d750442092c5618c63149e006c1bc867f074605ec81181bf02aa13244cb8459093628ec0924221803628da106c18302fe2aca0f9c4c910c1079615f81e503e631346278491154d07ce25e885e83cb218c429885710ba21bc3098cb0833305c40bbc01b0fbd04ee0cc825f0c8224ea046cd271121006e0088c630d6207cc004801a80bf222415a825306ba0bcc3bb86c90eae1fac49b829d1399006e04680110d6217e400d86b51586017c6788c630d2a12143018179099235544f784f107460d9c1d08ced02ca099c0348147012a2344419813b105e37e449c40958c7a099413984bd0d9226b2046c0110d62180c00d86b51586017c67681690bf233c42a084f10c0a35d433a8695107a33bc0318291012a2774110820d0326023433f82b2811b2254046409580221ac430285f90522180c6768c630d6a13246ba869520d60dac69c8e530ba6051c0c9846905860206364896680bf006c0aa80110d6217e46788c630d6a06a41e39023028615046ba862907461a54298817906f2017c15286870fda1a0c2e985bb1ca60b1c040838f06b61ddc3f186490c22184c4cf88d711b6246c694892a81032a3431e826480bf004435a86b10bf233c41e383a118c6132400d81a9037e408c2a08605051e038415b805e803700242a080110d6a006c28084e31d3e138476f86b10bf233c47af8c630992180c30281e502e205dc41e828b01b60de402d808100520b4c35f8a550cfe1c5c4438353050a0252169c6b10bf233c463184c91ab2051c0c984690686230a0f2c54100221ad435885f919e2181481183c702e205dc0f383a100be20ec8318eef00cd017e3418d3900be341a00dc00900221ac434a8e5309f617e467886050d6a006c0b88177107a036c1b183a100c60a3c2d981e480370044358869509f617e42a086b520460f1c5f085e514da006a162cb3917050a2634a86af05110b0e4c8899513321eac4cf42898cc60dac5d142738dee261c4a188cb196223ea132c27b0dee261c4a188c7196223d2129c88904b20ad20bac1751485070e0f8860c836f303417e413b944e061450f40119ac600441344089988a421c55340479a86011c1f38978808f0fbc1f48a96802f21c435184688023011c00880171ce2164c738863b0d66409434a833708ee39bc1b68ba28023005c0088c75099e18ec2c9902509a2011c34a80890c3a2e8a044c6b306ce022204ac8e311ba15bc467408996ce2a62008c017008e025400b813b0112011c0e182530b4212746b185e5193a1a5424285df0d5e19fc2a084f10cea3d0c1328ba302ca004400485b1003e03741d081b70442064c4a1808d100e0e0447e426586da183430e84d101ba0fea129cff30d66164c26484190f09070e00b80470b3a070c26486b303e718741294089808e005c04481f304ca131c549817884cb33d40bc4089811204ec0238367001237aa044c089002e1a0c2a080470d2a3fcc359855d0b26198c26484cf1cbe1e14746805b0826351a044c0170d06150402386950b3a070c26484cf1cbe33cc359805b1c1e12140448e8d02a218ba044c0890f09096e06f824f058504ee0238017012a011c00b825b0d2a168431d849d0db604ea12dc59d03861324359862504a7180c20c88de83e72d9c268413b8c3e2e8a085c25914c902562ae85930a0210642644017802e025463a804703e62afc09d810b0d2a151424287df111e0174039867f1e863154129825b0aba057c33183cb05b2372a129ccc702d601cc34a8cf31fe61acc192855d1dfe3cdc3318dcb044a16cc169827283e704ec00b804702161a5404a8545090a1f7c447805d0cfe15d40f986af02d6026412d855d0b26157c0af8663051221b418d8df51ba6362c74b85d10ec6083c12988891fba224c1bd8d4284b71abc34a848500e616840b2836b05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0a58169010e17ec732851501c21acc38980870086052c28d8515198e14fc0f4805b08fa17ec22b86831936069c1d08c0d07f23f9a0d3c47d1cf618947c741978c421dfa0b2c5a50af606da0a5c043010e399422b85fb198e05c4242816506ce052a043cd630276358c1078d6303f6358c0438177934a1dfa0a5c6b30efd021e021853f1d5e05c46b181171c7e021a08bc171044a0d9c28a80f0810f14f4021853f1d5e05c40a18d6306f209c404384830f0a183c31286b30d620e8c2ba8147115a1b2445b86c9137225744d689c71e9a1dec6c14087808614fc757817113ba133c02d89690d2a121401480690d063d8408b84651ac614142d985af029641b428a851d19360a240a38193034e1b14441808710961bcc76c8a56829725a434185b30b5e3e14218814b07420bec66082d510b5052e836828f02ca1824242413b83f639c2078c6b50efd038628a8c6d0b49010e02180e101e23c9c09d8fcd02ed04ee021813f0a9603c40cb804281e3010c09d853d01c200247798a2f069a090c0a580f102e1052e26e804102a207040df852f19960cac1fb8ede8277010c6ad80e1008604fc0bd85050cfe3f6c09d8717039605ac03880cd14a607ac443809b068e331c1d0835704ee06dc2a7814b12fa1c8c36187830b11072e520886b02521c5c7ed817b093619ac0b88153037e3f340ed872d0de2072c1ce877e8397358c4cb83a108ca099c6e4413b81c23d84069813b09a1038602180e10a7a00241a681cb204605da0e5c59b02ed0386021813f0a96010c070819782da19fc0cb87171fb6358c4cb8e650509065e2e38cf50277331c0fd40e18086356c0708197008604fc33f871702d63f6c0f581cb027621840f9809700ce0d1c1d0869906c6085a09dc1cb0d26331c678839d072e17e480f8221039a04ec80d42218a2a326c7b48f530782393a10bd01b19360732070c043027e152c0b8819701c2010c09f867f0e2e05540a98d6310c207cc23e85fb00ce2d7404782210741065e0cb8e711a2605ac2cc81cb039a146428f827f0539065e021813f0a96065c0d4821702e2054c0aa8043027e152c0cb867f07461dfc34a90231aea409480f87f5123e397c3c28a7f0925085e2cd8043027e152c0cb877e841f13240fdcd130efd065e33f869319e2331c2fc85fd09a2132403185990972145c1b48d2281e309a466382aa8087010c29e826901e2010e021805f9ac609a2021c21702da14fc6b1821700be16440bd850504e21aa434a859b1f9a408c6ba9025203e0f1c7268fd71ce217e4301826d0a32147c02188670cc6245454181750252076c39587310e821d6c2c6820f03260fc4323909704ce2a9c15c8bf0808739c4021826d06f2265c0f5819308f6025c53c8a5100ce0b8c55d82fb0452245451081970b162e220cbc02d025207ec08884bf032d0aae1cf8e0a853b071409d866282ef05dc4b2426584ca285a142d01f0efd09fe3008607097104ee1b1813a84ef166c3bf40f18a7a33c42fc901f01e1085e6b182691ac6017c29f817103ce2b1a0e8c21703a107ce420884d0ada210a0e8cafd1c422d3a0e5c1cb0a3a074202fcd6300be06fc0d4cfcd0efd017e6b1805e81e305dc30d405f80be027629e826880bf05ac60982710b361ac42fc8fcd03760d9c0d483a3134a40946ba9023028605ec1bc853f19e2027426481f3132e03844a5805f148d02760a8859b0d6217e46788fcd037640946ba80f10f0a016c653852f0cc2139c647809d040a0bea139cd15130d09c66b1877e84cb191c4fe425f840e2362129cd2f0961089634c8dbe841f2a442488c1c841b0c141818b28840f23742b688e283d7361c04c899683cb312c3218c1483a7423c42741b79852202462941998b46169c22d8f7a82ef1b2c7fd4175984a191c627414f8bc2208209dc1d1039a0c741e6412595ea2bbc1728ad4820b426c7bd408f840e3a0a039c0d31ac10086010814680bb0e1470e401b9482221c43285cb0c8a0832008c01b0272004434a82850d69011e14082bc8037053c0088d750036023c6828542803704940a7801b008e041402e801118c6035c0088d75131a27e473b813b00e62afc13f8e82829f006c0238df512c5011e008801b008e04140a7805d1aea39dc77f8020829f0044631804700ba07ac0238e730996006c02e8e13002235d4023810504da150c73b886909e229042ea89e6808f006c0088c631ce2004435885f918c6006c7268105024a182c010816b0cfe1a9c02381e50c8e064c4a2809909e20762092c01100ba1ac42fc8cf1028d041602e801b01aa20f202ec10514ee041400d8fad0022006c6318e7100221ac40a7801b18c639340e681770cfe01cc30181051e6e02640b58cd300ba16cc20a8125036e05d20bbc0110d62180c0828cd3146d053e3ef80110036041406a8c630d62180c2678cd2820b006c08290251c990416008801b020a053c63a81cd02d62afc0aa8d870a8600440e9841704be004435890231932353c6ba8c63086a0e8c0bd899709a2218433f85b3148e3634512414f8fbe0416008801b020a318c72641258f020662082c105002204940e6801b1ce62afc0b58dd304d10496082801b02da263a082c0110d62318c00d8e4d020a07342a086b512c639c413686030bf20f1c1d1902302f633c4676816b00122f8433f809507ca) (q (ReplayFast.packedGroup 6 0x1f521a3c25908390d0e15e864f03650bf622382fc845708ac2b243398262342a107c66f0a25078e06481e2825f04bc107400d846a003219bc2351d1507ae0f586d48657037c67c4329870a270a192c50f12850c8e2d083c70b3d0c7634c836d12990226044831d14e6064458a431d82fe05f452c431b847208cc5e04017802e00420b1c26302c600a2185c30b0d4d0c3e23a8e968617010434243098922380a182c23d14710c0e26e8500841b28641068b3c85ff1374296428185021f94733901685fb191426242fb8bbe16d217cc2f313050bd67898ca70a510b9e031834a85cb04d474d41c3849618740e142d58c3e2f82169c61911e10b0e12c83a70aa10afe14d8dc085731a4416586691c0d09de2ef82771ae1082e10583dc856f199433388f88127189404942b58cde39042e28c9e856738b42ac42ab83ca26d214ec44f196a3fd2147c6670aad0a2e05f8c5f1c050a264bb86c3136d0a167708942850732cc30d427f9dce1d7a13dc30b07da387213bcd691da909b619782c9075a1d7a0a6c193029907ee319882d03f509a62bb89aa84cb260c4df89ab12b624d447086df1395094e219882107fd08ae67085668447364c75740f381e6088a112c061099d07b60f68c48844318446db4217831a021a0e6c1cd173a0f545c9420f84721df20fecd0d1c0502160428a63175107ee1de8c6a83db2ab40c58bb283a7373447d41d1847617720ccc4df0332158a0e6c1cd07a20f3c5c041cd972a0f7c5c241b39bea1fb20d4c77f0d7905362bf898281630534058894302a30e0c47d414d92ba244c1bd898681630dfc1c488f2813b1adc0898637146502567c68b991f1a299c7d84089961229a40c28b5a810b02140c38185154902165a4818b14c1016e488900f1b6e32c2020c08500b60e5c00b853d1fbe26dc4e88ccd06f2344c1ca8040810b016c29e801712b6260c4db80851a2626ac04489a51389022626b808910fe2724470408989ae0de40448669073a2442042c0170a7a26dc4c1895b00b60de44e88095010a271204ac4d70cca344c4d5808910fe40cc2f78fc08113344c4d586910b36408c7e6903d11c224d41d189cb04b234ac10a82cd0ce217ac2474085934a016a03fc155029901ee1d3835880b7005c023cd630d79010645a89ab10fe271430c90328037006c4ad83bd11c1006e4b08885077623aa00bc01b002e0e7c15e401b83f6027400d805b0036083c3018fc70efd006e02380170082074c00d851d132e01ec0a385a50d2a0af44c68399072a228c4b4807f149a1abc04482f3056a0ec404a401b8082005c03d8047132e1dfc4c686b5028e073400d4047808e12d43bf40478082011a03dc13d19dd011e0e980171bea0af467782831ae60e54303860317462422020c04703a6021400b80d1008205ec2828df50d0e0af4058804519f20e641ca815100f632544cb8909035a06cc0e883291fba0d9457c4085808e074c00b8fdb132e06a47ed82bd072a0e6414082670d0e37d41d1877f0b3635d41e48c7d0fda025461c8aa7148a2fc45e7806b017207b404286f30e7207f457e404783a6005c3bf901f008e3992107c4e50ac1074e00b8e75198e074a00dcaa100362d540c28aae83a7005c72d8d1301be0c8c0e9853f20c507fe21c8330813f10e404f41bf80de06fa0fbc3f5086e109a0f9c1f71f9d07ae3c9842683d31cac396870f0de238ac08341e58562387200bc01700bd07662728c6c839b1a5409c8e991d4604520e5c0bb20e506fe0649090827710e409d40878252021a061ca5b14e9022e061808a836f15f46d240a7817e029a0d3c03920e1067e11a9078832f08ac71341778afa067a0bac67f0e35059611581fe829b251c4c2414b872636ea07ac02301e904ee06287b0822f0dec1f9408781821d92021c72f19510086441884b14ae061c538401b8312063453040179ac607ec6b18177002e19fc0108d630086021c0b68e1302d6006c28e8874810f008400b867f0a7a358c430853f1cca11f42fd80870d621acc28a8c9b1ed21fd417783631f221c82043c043002e19fc0b280219ac604ec6b18177008614fc75782711a263d8472f8043002e1a540438d630cfe045c0a584930a2a00820a5c14703ca052c321884b1521052e1878a1c822f010c00b8695010e358c33f811700421a540438d130cfe14f41bc85750a2a124c12f81470296220c1d883bb1285052e158863f1159021e29f901b0626402a00bc01702d6065c021801702da021c29e814d0296358c4cb886703f6384c0a3817503060634537414b832e010c00b816d010e331c0a5865d0cc2146443d8eff04a5052e6638197029a010c00b816d010e14fc65e81fb198e384c00d81470c16025c033814b0cc6402c07082cf14f1006e38b81b7110e006c43b4197802e05ac0218087002e14746b1816d04e2344c43d414b8d32197c7848a78802f005c078cd6302ed016e2c7877e802f358c0fd808700b614f46b1899704ca010c00b80f102d2219c0a3877f02ea1ad40c681891aaa3a9453040f18a7a265c132814b1d4a03c200bc05b010e14f46b189970086145428e814b02d208944cb814704ca25a420d801703b2390c45f4017802e09ea0a5c171051624940a3405b810e016c29284b5032d016e043805b08a216f2070cdd92015016e66380871cca016c358877e80b7) (ReplayFast.packedGroup 6 0x1c143c586fb1e8a395420689ed000e01440dc8f3913c1043e1188175142103fe27889e5060201242d685ab0b520b8c6ea831913ea03fc38187090dda1e3410d80570819003627889e5060201244ed85ad021e284424789f7001a1e440268a0509f616cc71c8ea113e60c6c4ff8a0305d2080439d8810801b043c50884f113ca276c386873f025627b47118519025a28142d98e3913e600344ff412d81d606947478a071c4614142d585a9009a10dc69a410f821e13c44f28129140a01343c487910e1a04ac3c989ed00a6388a095c0491c6904a618089db0b5a16a427d8e3913fe08f4090c21b023f27d418f8662821f13c44f2804913b61d0c3a587050e6e1e2c3ce804d140a13ec71c89ff001a27cc2d98a1100a6388c02ace3513d9014e2d585a90a0a147c503843d084d01362d5840f029211942e38a08809301244f8812913c901260268049021e012e0d283d4809313e44f689e5024227a40968a0b01ce0134025804900aa014c08f89db0b5a16ac2d4812b073206b40f389e1073e01bc50886ad0fe63f242ed412b93da279409089e9025a282c073804b0092014c2d685ab06a2277c06a812b0fe21bb4366806f13c206b427384eb13e904ae0268d491422015402985a902550d4602689ed13ca04b45058d491422039c025804900aa014c2d685ab0b5201b435687f30257176c2ec867506a20934809404d809a282c09689e4809b0134087c9e902422792026c301009a014c2d685a9021e05ec0d281af035a27b450189e100de14044fa821b0dfe3ce2087c3010096012402985ad0b5616a408789e10a1e038c07589ed13ca01bc09586ad13fe1d0c18c821b13e9143e180805500a616b42d585a91d763a3c2828a07084e1e6c3a4821b0a1d043e02a80530b5616a4067810f1d763a3c2828a07084e1e6c3a484eb0a1f27d4280c31909f327fc09589e489d716b42d4821b060202b400e8d1089cf0c6474a80fa89b740f413d89ca841f02d408185810842083a17fcd3d194e0bfa19ac4f3066913461dd844f0afa05143e786550c9a194c32b85f286d315b41b444cf8da63c02262c5791b9d130627182df0cc50fee272856907f512fe26e8ea10a5510ae31c842a897b18142ff80d31029105609c849287f710541fd439f882a0e7a1b1c41506c5058e20a8162865710541954409882a102225cc4150bc508ae20a822a820b105408244b1882a3c42131c41504c512a620a877289431054664449d882a414a049c4150125126e20a8d7a89271054675448f882a424a23fc4150dc1052e20a814a88f710547554477882a35ba23ac41518d1119e20a8e3a88b7105429b4459882a31ba22bc4150f75114e20a8e0c886b105462b4433882a1ffa218c4151831107620a84ea883710542294417882a1d42014c4150051019e03384159092358c41d43538ade0d4a209c15f1ebd017602e898088073df46c643ff8d8e248a0e1c451001202640e143fb981a198a0e1cd050386004a04aca491d8202521fcc6691f6505562ca815487eb18ac22584bd09290fce7b486848133026420c8880857f096415f43ef89ae27221f3c3791ba602c21f2c14318f50d860a284d9059a0edc1b0869d1bed0f7e29e801087bb163c00841479ac6051a1acc63106b10f560758d8e87a31ef407c43cf8a323ad21d9c3b30b1902a603680a8826304c4224811083fb02ec0fe81ca837f04a40df43cd88d613043d980f8821338dc0844313894235a212ec313203501f604c825d072a33443fc824700fa05e21e0c2df02ae35621bac215054e09541ba43bd8ae236c21cec67107390ee649183c913110e860c583db053241021cfc06704a240420a3c14710fd0e7631882150b850e6e4cb88a286c319cc1b043999d3234421bdcd1306f50e5e0a2857d089e1c921bdc0110d090c2e4c680d1015a12b400f8ec685a734ec7b242ab81ca13dc07c4217891a085a151c68b05a502361d3808d00f506de0db89511fee0a8c4dc41b7872e25dc609830b136e0aac1bd8907073606dc4dc42ab91620df4155430b86160e5e14489ba861726dc1bd89071d6e0c2c1c78fc91b9a186a1c7c51500210c2e4db837b120e0a8c4dc8c130682373435880110bf20c2a1c3cdc519810afe33782be86f726dc4bb828913760dec36489b886f725dc1bd8873070e1de436e838f1342318c6898fd30aea26c44d984d9028a156c2268cc713250e3e439838f136d0dee4bb837b05961a446c28c13204a331c46c89a1132601ec12c844b0eee3e244da8637136e3f14155438f870e1ddc3ab88d901420b0a1c3c3a91d66361c45842ab91b224c43f382aa854725dc0dbc6c9136d068e1bf8d331e921f5c2f78ce9105505de3488c5c824715f422786350142377412c83bb028a316c0bb87770ef2205c06387570f521c9c26d82a3036e367c0d1822d0872048c53e42bf884216a434884d9089e203477285110f4a0afc2f5415582aa3d7a1c0ce471c6210ca1aec3a506b90db62d48850853f02843ab87a91b3e191c14f427f859209fc3e54369828a199416583830d4232bc40e85f51b8d0d9678e868486c7323c38e435d86fe3e9a1adc0d31a2d0d662d4825910350d4e0a2877081c3137434c8d3f0a5604dc070434d87ea109a0efc1df0d410d2e225846f097a1e7c3d18494841f196410741639d92058a160cd530582))) (q (q (ReplayFast.packedGroup 6 0xce38f824713e600140198d9b1cc206bc3ef89e50cea280c27883d90679010e00381d70085011611a81211c523472021cee902f100ce06f8139082a11640228229048e28444fa804f13e500be1268164801b01248274007800e27fc02a800d005e14144f88a09141611140648a0b13e2012482787c5008500be02a89f11412032402485ad0b562794016803313c200e404180e301d627b4037817f005d020e01989e1007200144f2802d00aa27c4504800d14161114064800713fe012408e817b1972012409986e7142208d4038c5b313e500ce04189df000a279402a89f11412003450584450192001c4ff8071203a280c043811d0066281c1fb8d690702058c1d5408787ae00b4002802301d632944f689f5030200f41178a2c8107001402a8a090106021c4f08553195a05ba043c9f1000a279406b811d02f6021c243848b1ad2281a06bc083046d02de2d685ab0232046c071817b005f1b3482a400d80aa27c400389ff141200144ed8139001a2844127828708a6278406b89df1d3616ac282851d0a3e283c503826f0e02161a006c1390192001402485ad0b5608f4223802f13e6091c033814101ae27844ef8039005639fc035800d0d9a038c08c402f847a0014017800d14d627b44f28e790241015600389ff000a16a402a8a0b091e10d407f8a11060a091c4fa89f3009e366c0d781ad13ca280c4f082e905361cd2027c02f0b52014c006804f0f35015606d8135000e27fc5048049088a011403389f50452093c123803d142227cc08f802f0fc21f6c02c9075017e277c74889e0800f09340038d248067282c50480c902f6071c50785070671001e06b89df01a2278406d89f1016e04dc504800513ca085c50787ed13b60b8c78e817b037a0d544f640058092001c4fa8129026e0c5c5018055140a0014114822d13ee114c06d80d101ae27c44f089df03160a6c7cd400593ca00b40948137000e27d401e800514160c0402485ad0b5616a410d874b0dda1d243ce8033049204b44fb81651412111473f86e313be02dc06480bf08da27c44f08a07035a384c243842482cb037c692412d825200cc12483010b5a16a400389f504361bb439589e5005a0c5c501803d000a282c0248e1f14121c7c69289f101b2034c1ed89df13c2062c6a54033860216b42d4800713ea086c3a1873700aa28140948137000a282c4f9816504ce04b422284491412284422c825113ee00cc13589de825b0c042d685a9000e27d410d81290e961f843a489e5005a01545028137007a001450580490dc602dc24e8a110cee176a02ac9e5000a282c2208129062e280c00389f5060201242d685a909ea043c3c787910e921c3410d821d045a0a6c4fb89e101a2382402a4129800e27d40028a0b060216b42d489ff045e086c3a1878b13ca04a4502812b8882043a094c9ff000e27d411783010b5a16a410d87430e6e279409089f3000a282c3a587e1023e03ba090c5ad09d901462208050823f16a433e823d0892176a087c5ab09ea1032028c40d09ea2792003cc1306321a14002c139000a001c08789f5063227fc028823d046a146450889f303de16cc2a385b105f6319a087c007000a276c117810f04ba27fa087c22f046227fc6f88a10800f001c00288b8800f043c18085ad0b52001c4fa821b0e961e742d585050a3a044c28f8a0f140e161c2148a09090e12444f08e1306b605ba087c3010b5a16a400389f504361d2c3ce85ab021e141428e81130a3e283c503858708522824243849119ee2782087c3010b5a16a400389f504361d0c01e89e5005a16ac71189ed01ce1ab4034806f1d262782003c9e506020c6419089ff1baa280c00389f1021e0f6471189ed01ce00b44ed85ad0b562f2c0d6833713c227cc01c806f1d9608fc366826708b61bbc29c89de821f0c7c28c89db0cc503fe1208434801b147c503803f0092014c21e8410800f0c84501831913fe00144f2813906020f5c087800d140a001c28e8a0f031e275c395872f0f261dac0cf89f300a603ba003c3d70272047c0038546801b04e4087831913fe0c8450183d7000a2794016830101fe047c514800d0cea00fc7688a06823f05ec0c08def13d900360878049001a336c2218a10821f03240638a0913ee090424940ff93ca00b4024851d0226147c5078a07031e00fc21b8cdb018202ec4ef8eff13c100364a58547016e001e33a8a28800b279418089db09e200344f8800509f638e475089ff140601441eb8dfb05d227cc003812901df16cc50840078e861bb4382872b1e8a27b47a18a0f031e0772002c00d13e213c44f283010b5a16a450280ff000a0c6400389f5021e086c3a187050f16395483b80e31d1e281a002c9ff140a0014028800d13e213c418089db0b5a16a47508a0307ae048409c80490e861bb43c5876720ee0cec50386750a3e1522028c9db045e047a002c00d13e213c409c80490b5603bc28c8f2302f6001c4ff80050452015c11c840d13ee1e2c249872d20922822002c51901de3c8c00384e10cc200344f884f113ca00b409c80490b560144206878b0f221c347a28e5513da00140dc86d701762782028c3010b5a10fc221843714122844503845904a613344fb85c913c227d4795829719fa27b2003c0ff02f600344f884f113ca0c042d685ab0b520c5c18c8a0313ea043c10d87430e8a) (ReplayFast.packedGroup 6 0x1bc05b401d82720014003810113da27c44f2811901c60094001817b00022814024801d140e330c24381fd13c207145018161005d007602483d109e21512003c00302f627c40008a050b5616a4282851d0a3e283c5038437069a1e543c3878b0df61f742058465000e27b400e89e1038a280c01e86ab0b1900f6503848709121d74504401d81760c22003c001140a10dc2d4834d0f0e1f74001817b13e201240dc81bb13c2280c24883b2800727c4002800314163c6c83f89ed141e060c0a34003800a27940008a050092110427a810f0f161e443e1870d0a663d142828cad13d9000600180050002363c0768dff13b613a43314001800e27dc02489f100021cc468140018006000450480050b561e6400e8d9b20fe141428f8a0f0b0e281a00ec799000a000c4f289f1005a0004504800713ee01242d585a91416111400e8a0700ca109c4ff850518b100760008a09141611143da801d000e27dc01e85051ad2121c261403d941627944f680339e3e283200ec00500062794016800713ee000450480cb0092012c6af8f1b195a27c44ff8a0b0a0a08e4222800d0f921f1c39e87db20b21ba4090811f140e00f44f98a1113ea07bc7244003800e27dc0008a0901960014024817b0006012c0dc81bb037a27c44f08a03141e0a641ed8f67014d000e0bd800713ee000450480cb009227b40018a0f0362071c0e489f113c2280c1ed8f671db9000e4f680011412000c505844502f6001c4fb80050092276c00e8a07006606bc0d68a0313c20a6424680a705161bec23287c51d2e13c4299850505c900ce4f6801d140e000450480031416001c00289f1006607144f081bf13c900ce1fb8a09088a05ec4fb80cb0092280c13183db03c21cbc3e2904f0a0a35a4017c381075500760008a090006282c22280490b56108c28387930f82413a001c01d13da000c4f2401d82f60004504800713ee00142d58f4301d63edc53581b9141e3b4c501850513c2281c14c85870e024182001c02d003a27c409c817b000e27dc0008a0901960124073802f000601bc03689e113be07145298a0304520f6c66d8eb1087213c483d8a06805f039c00e89f1005a04e40bd800713ee000450480cb000a01242d685ab005e27848248eb10e5613c4366803f007a281c4fa8cc320f602ac07e402f8002282400389f7009206fc1d08a0f0392280a00ec17b0002282400389f7000a16b42d585a9009606bc0d881ad13da280c50789e1013e0a6401c806f140e029c76986f901c6020c3564001800e27dc00289db0002282c00e89f10e3e012c11489ed073205ec0d781ad1406278414c80bd00de028c37d87390e8a00cc4fa8243047e27fc02789f2803b0004505800513b60e644f2817b003a281c01f800713ee031c0008a0b02720014024802d03b61cac3c986ed005e13c479f8a0f008a046408080b7004a27b4690806d13bd011609c85ab0b52141402984270852284402b8491006627844fa8245107100be024817b03b61cb4382872b0f2604e400285ab0b523ac47a280e313da04647a181b90a0a283c4f08491085100760008a0b000a276c74c8ed28003001c4fb8049005e27c4063801d010600044f28055026e27fc11c83eb00c60194503830f09e2011476789f3089203ba032c0c7007e10ec3a64063800e27dc017801d0106000402a813713fe08e44f880c7009201944f08071140e00fc03185071a12283a038c06513c200bc041800111d23742032c9df000e27dc017801d0106000402a813713fe08e44f88005018e012401c80d7023a14140318a0707ee149c507818d028d018e2d585a9087607aa02ac00500ce31e406c816e800300045088449000e27dc11d817b003a00bc4f880c700ca281c1fb8055021a019c06989e1007204c202ac049099a278401c8110800300bc4f8800713ee00144ed8063000227d402a8a07010601941198070810700b44f24065807e05ec06380490b5616a437486d50e621e4c2138507141e27940e48a0307b6275a02ac3f7094616bc02a4001845a0002031c17b000e27dc01789f1018e001402489db00ae10ec50383f7094616bc02a89f500661bb482a40559c9217240fa83fd0c1900ce2d685a900a9007600389f7005e27c406380490b5a16a40318065045200740bd8033142209444a589ff13ea0fac0f0872b0dda015610c8295052e280c0e289e0806705ec11480c70092112400089f5048627fc1f5811f0f2e3b32000c17b018e01242d685a9000227840e28a03052a0f6c10c8fa503c1000601e85ad0b520a5c10c86ed0e8a1b5437d800101450076114806500c600bc4f8800713ee00142d685ab18f2045408d89ed003a038c07689e5006600b44ff849d146a28444fa8449007a02b47d089e1008701bc366402f800e27dc00280490b5a16ac09a871f0096037411489ed005e37fc6c7801d01c603b44f2802d006627fc24e8a35142227d4224803d015a278405e806f103100ce4f2801d0b5200cc508824b129627cc4fa82e90e6a0a5c05689e08067007428289db0b5616a4224811f0fe21e4c21380f5140d00be002804b13da08a409a800713ee16b42d481af035a280c4f080bd05323c5c37d87450f2e08644fa8243129627fc08f8a10800f001c01789ff008627c409a871f08b208a41238a1113e600cc505811f0fe61cdc027c12113c9)) (q (ReplayFast.packedGroup 6 0x1cac39687310f261c3c39b87b505223bdc50385050059003e015800f0382051c006ca0d0056003c00189f1000227a40c38a031e5e27dc006800313e2277c504846b01920014502804907e2078c39687310de21ed404582fd01de27ca006c00f005601dc0668e811412000c4f88005140a00ac0038a0b13ca00044f480e5019201248248eb10e561cb439884f10e1e1cdc3da8ef70a0a0034503802d9ad23a5c24384650f6e3ebc02b8a110b6637c401f402b800627c4504800113d227840c289e501ca00c403589df000227a4072800313e227840c28a09019200145028007141601244ed90491d621cac39684f10f261c3c3828ef701ee1414171802d140e00ac2a1402d887200e2015cd6910423a5c71281d509563d1c23c87fb04f1003e0018172801b282400189f10092412439587930b5616a421c802f0849000e0028a05000e282c504800113d200ec02485ad0b5604f400689ed01d2000c4ef802b018a01b435686cd0e061bbc00789e1019e019c11486d713ca10e47bc8e35168a281a007c00113d203a40c88030800727940028a05000e282c506845b01aa00044f4800d13da03a401d80490b5a16ac016800f09e203e426787030e1a01a403787d913c200742828003141e14342b98a0708ca026c0a7808e8007035400180ac803b00044f4803b009216b4074802d0b56133c03789e101f21c0c3c980690b522f4c719817b141e3f8c2578019890e10a4503400f800a2814506800d001e3cc46bb86a50ace265a007c02d000a28140038a0b141a116c11480d5001a27b409e8a09000227a401d80490b5211e4239800f003a00cc3ef854b03b2146c33a86a70eda35cc25c85cf1166081c50889f705520062019c00113d2012450781950a9e2004803871913c21e0c29a802f890e3932007c0d5003a00044f4803b009216b4074802d0b56133c03789e100d23a045e9400d8086003450684f1000227a44f280e514120124084800e801b001c505800d003b14143ef400d800227a40028a0513ca03940168a09007616b42d5800d10021c44356801d140e3a5c30e816713be3d64035853b13c100762d585a903fd0036506800d000227a4507819d001f3b044f0400d800e282c50485ab0b521f7c0b3851b13be281c062846b087204ec21389e10f2614ec3d78f72800f00044f4800f000e27c40418a09088a00044f4803b0b5a16ac00e802f13da00cc4f0800d0f821b3403580428067282400389f1003a00bc4f689e50092059c29d89df090e2834062844509e60f32017c9e5088a00ca00ec01d000e27c4504800113d200bc4f0819113da283402489e509e60424021c16713bd007600389f1141200744f2402f800227a4284802f141d00c605f8005140a00044f4803b009216b42d586ad006a1c44243848b020e281c2828d68803b0014502800113d200ec01680e50062283c00e85050a1600bc50389e11ad202fc243803500d601bc4ef816713d900d62d685ab0149007600089e9088a0072018c00113d203942228005140a16ac2d485091df62004093833109e21c545038e970f6a11946bf89e10cf619dc4ff86c11421001e5048445000227a406489e5000e283c28481890061001e016803513be001c02184f31419010e0008ec313d100c600089e9003b20040188718800f00044f4817b030a00744f0879d1c26001c2568a06806b00044f4802d006a010c0c289e1005e00c2021c00113d20394016803b009216b42d581db0e561c3c366880100d600bc4f0403580921ccc00e81da8063012425b402f800a281400089e90a0a142c7878a06800f16ac2d4850b084d00160028a0b0b5600bc0284005805e16ac0038a09006227c4002840b08ca171a002c007141200c44f8813d01ba019c11489e5088610dc0028a11140e1d0c20480350e6e00fe4ff812113e500c60038a09006200f6000803d13d100c64f28007141200c400089e90076012401f89ff027e0cac5ef89f70cea19fc0638a110c86110c0e8403f93ca00bc00089e90b56283427b840d20ee0cfc5e98443140e0c041838505142232344fa400793ca00bc2d58007029100f60be8185031227b44f08da1141d00be01789e4807316ac2d4848b084900be3c8870d000227a402482ab141900964ed8239045a08ec11989ff13ea28444f98d4903de37c417884170cc5007600089e9007601240be8185030e27b44f08a031e5e27dc0638059047208b411d823313fe27d450889f303de0c546b3400f81ca2792002c00113d216a4220843f088610dc5058a091422281c09e80dd1296102401a89f513fe065c4f94003800227a401d85ad0b5606ac0da89ed13c203a4021400193ca0014001804b13da000450280310b5a16ac073801d035a278401c806f0d9a1e240958a0b009a13c43ef8001140a16ac01880050006012c4f680e7003a06b44f080390b5a01bc36687890256282c007879d0b52141428f81f7140d00760028003009627b40738001140a01242d48dff0a0a00743ca81f7140e147c50584f51cd604aa00ec003000228143c5804d000f13dc506400393ca000c00e89ed037a283c0dc89e1000228140038a0b088227c4024810f0f161cb40e5401d800228140038a0b088227c44f284f5021e398c7a24007800627c40008a05006200140248139000e04044f6801d141e071c4f080390176) (ReplayFast.packedGroup 6 0x546da828d00410216359860500820dbc33086b50b3618ec1b98d551d92328400a8fd50bf233cc342852d0366329c0a08ccf1e260394042814680831ad42cd86b30c7618140208395057a008434241418a5a329c786413f9faa34fc0838084827b327c6e683cf05a504e609b80a5074e02da09bc6c911c20e9c4ad401b87463ca400d4135850a257a099c00102ed04c614489bc825f259c07c80a8825b0534605412b915203e404d410d81f2043405b40958bbe1a02025c6730dd500a60af8028800f051c076804b000e292404a4129816e03241f780a4803306cc6fa80190d0a258c0bc412582b60d8a07cc0f907120e2c3648911072222d207cc6c906fe256a04ac0bb113622ea026c095000e013445d40f78706199c16582be81c7059c0b488a480cb019445240b389b23dd2010c01519420b9c0598c83004201866af90191ab900de1d68bd6802b0f1416b8de5057a00543258ddf0d6a04a4666816902ae057c7a183c300c2051c07b81ed020e038c07c82a7006e2e2a07bc2bd029a06dc07b8f4f171903de278812b1e4a041c1d880f680c30b5c1e28e09024a01844b5412b982a062c5484015878a1ad41e282d71bca0af409480151c6204943258ddf02d200860a68021028d04a61e28ddf0d66054c0af8ff0824f0ffc06341259afa35541bb412183a6186a08fc2150c62083a08dc9430d9202da08cc147138a15f44d5408f811e02da088c9c504d226fa05ac9ab1396238405a89be80ab1a5c0bc80550aba05c2087c6310ce23bd2086c37f011d04266b1839a820f358c13941019ac60c9207fcd631fc102c66b180b081fb358c37b40f99ac6097a07bcd63040d03d66b1856a81df358c53c40ed9ac62aa2075cd6309f903a66b18b1881cf358c43c40e59ac6265a071cd631165037e6b1895681bb358c49340d79ac62462069cd631265033e6b188cc819b358c4e840cb9ac6261a064cd63138d031e6b18936818b358c48940c19ac6262a05fcd63139902f66b189d88177358c46040b99ac624ba05bcd6312b902be6b189c08157358c4a440a99ac62672053cd63135902966b188e28147358c4b9409f9ac6269a04dcd63116d00a6218826104560ddc22f846105be00a2047cd63116e0df44c3404d809a0492012c4d90c6a15dc012864d0cae077a045c44f1b56209440e87b90545021e6b181a880b300446e6400d801a33da02bc1cd00ae01641eb83eb1801020e177868480ef40b424a4073900a0b6c16c8104807b004c74e803c80c71a3c0314071877601a2037c25504b22282036c0a1011901ae2bc86730d160d8434d806280d301a43bb87d3072d01a612c829e80cb370c1494063859a0edc26c85f1098a13647ff4031885a00c202cc32d06f20f840e64057839a2e541e983db17e901561778662806b0dfc01a405384aa0e72028c4f3036d013e5458647153901365e48bc505d630ba025cc411686066c54f4049883218746698e71090500f6765803c808b35e4001404388421fa465d403f8c22134201ec42f0ba100ee3498695035100e612b812e806b185c226835280671a5c1fd40318c6e2af2017c62b069500b6013842a80571a6426040258d1e0a7200fc54100cd00761df83b711890066342848f0d05001e1068006801f148478c400d897a127a003cbed041a2d241838c34800b131c03340038c3a10647628d0508a2120c66f80d90bce019c2a085028003000c4f280051416001c006803d13e22834279800113be059c00e89ec8003001450589e5141a13cc001800d007a27c406e800f000e00044f480e5010600ec02485ad0b5616a419a84cf0e0601a4035879313c2374400c80ae801f05ec006c00113d2279407280051416001c8338711000227a44f28705000a282c19a8a0c800b00140068178800b007c00789e1000a281c00689df000600044f480490a7633dc4f681b5141a02a4507401f8006003c4f08005140e00344ef800113d227940728083007616b42d585a9090e129c507850d08521e543ce86ad0e3201b440089ed02f601ca007c005140e00344ef800113d227940728083000600ec2d685ab0b5202e403586d10d5a1d243ca801f090e00d4214800f084a00f40818a1100ae27c410d813d01ba252c4fa401f8b5616b400089e913ca0394041803b001a277c03586ad0e221be43668005140e000c024802b005a20047838fab0a0a107c18081a7045208444fa821f1a9e007c4f98025046a27dc19589fe805b000c00089e901062794072800d13be00ec2d585ad00d61b3c379803d13e21c2c7a8402b800227a44f280e5010600ec00689df00d602e40018035007a00ba002c00d13be00044f489e501ca020c0018005140a00ec2d685ab07ee3d2c507802b085e141401689e100d6067467f402d8062001450283f7001a277c0018f4b141e00ac2178505000227a406984cb08ca00b40bd819506b627b2018c00d13be000c0028a0507ee3d2c507802b018200be67a89f0805b279400089e9009220040f487110e0e1bc44f88f790a7627b2015c00113d227940728083000600ec24384a513c202e4035819d0069003e2d585a9087a1092006c003000a3ba450240078a0a000c0028a05000227a4284850b141e0c4c50340038106282400189f10192001c5058005140a00044f480490b5600340078a0f13ca039475881db09e2)))) (q (q (ReplayFast.packedGroup 6 0x26ba018c031138a24d400f8697008e163c7ea84bf182500c64e289bf003e00c4019c155010d00c600f8935010e260c0a3803112b6331406680f909be3adc019891113560b2c1f888e10c6a01b2019c8e1198a033407c89ab00e616041f2403185ae201200fc00d036d006e0068130802b05141b48383059617bc2f6835f0ef63352006c01f006200f400682bd029a3092006c087003601240668c13010e003400f801512b6238400d86651fa2051c1dd898301f200c412c8635014200cc16382cb12220d0417b403d801a00c400d801512b6238412c8087003e304c06686650b2a164c0a389ab077618d4050898301f200cc16382cb12220d0401e82f7116900f607c82c08067033419488b50db231dc3d285ed00ee0882006c0310036021c00a895b003e03343328935001a163c03c89be801b256c4708935076a03341668329116a096434a8033028e3f4c4d580a1007a3624312800d155d00f612c80cd0d16266c11085f71aea272a019c033019900c600d801512b6238412c8087003e0334332803d126a0b341da8031028e00ce7e18221130603e463b403192b6238449a83b50aea0964066868b1fa626ac2c089bf09ca3afc4cd8221196217dc48889cb006200ca01ec01512b6021c470801b0aea3f440a3801f077600f44df858100933f4c4d5403d819a225c02d401b810e005401e85750092408c0668015007a15d44e2895b11c209640a38119003601d2024c57511c2256c49a804918c60462024c0cd204a04444c180f909b500f600a895b003e033401e89bf009224d403cc35d130501264e2801512b6238412c8087019a01240a383bb00eb20a4033c0f91305012660983c9000d00f64e288e1010e00544ad801f1826033433280071a260e8c4d58c850fae1b7467488271bae394448888b5007a24d41a082cf05ed00f600a895b019a068c4c14015810e13c46098015000e24d41e38147007a057c23b89af1fa6244416487e7016900f60668c13000e260c07c83c7003e271401e891107260b44033857500921d644cd4067828e2384631811900f226aa024c0cd130603e403e82bd025900f626b80cd09e2304c4c188e1002a24d4332868b04da00f200fc01f074603342b689c50ae2266c609869f010e3f0c7e984b5028e26ac4df8581009200544ad88e100ea019c4e5407589aa304c2d4866f057224446e690990a62174c2e040678c6e3e1418a8f34809303342b689c50ae2266c04384b5137e3f4c4d584f11f8624d40a38c1311c2047c01ec7e71395007e6098007010d000e00180138026080c0498ea68007341400180db00ce004c1258419007a012430184550a06335c00f809708fa33d40bc817100ea054c6f540758b421ac404340498006012201ec00301b6019c20c861d05f600f2001c0670026341412584190c3a1144001809919a6120c753863903e21974238403d850618dc01e406780260814682824b0832187475385030cba138c20b841b19a6120c06c8075003e019c66b8c910449026604c804881b7106418140d1800e304a042c2cf06820e1c19340658bbe35c479a82771ad23b2c2dc40378726115a016ce4d00ca03444524029805a13bc38e402181a239a2003c029000e00dc01089bf0d9225ea01bc0290d6618ec4d586c912dd0086014802106ae001c359863b0c4e1ad42ba8cf30cea00dc47089cb04ca10840428407138a136407b82b512210216014867519e61ad40038021006e260c07c8357026e272c21086b30c76099447086270aea1a540a3813d0142244416586671bae02343bb87750ef20ab41f883ed055e1ea43f58fb50e4e068417684971546204a01bc6910aea004430886c91196260412c84210dca113c4be8595028e0eec08f89230242375c3bb87570f521262014c0210d220d5c00386b30c76180c35a857519e6029412c80af019a032c05380bf00221ff436f81390152031c6e680c501620b2c401877507f201240db402180421ad40148595028e001c359863b19e6029401b8061815e029c08f80be806f008405b8015018d00a601080071fe6001c67980cd016e032c05f80a500223eec15880151b2e0af401b80c68043008401480608043001c359863b0c0a1ad42ba8cf31fe601840a98da718c21bf41308377057a053411382c7004223844e58935006e260a010c68b00221b2447d897d12de248c465898112f6199c26c865b04fd001e003802100c3046c4ad40218d6a166c0a380211faa1414359863b19e62714470803f930603344e589ab108a03e413d81228043001c7ea86b50b361acc31d803f001206dc01080579196013636480a4804300840a3403f8d6a166c0a38fd50d6618ec02680c5117a240c01f890a809b1ad42cd814719e61acc31d8fd5009a018402b81b7000e0082034c0bf19ce031a010c3bb0041015e02686b30c7633cc02b4061814a23743088369036e015e1ef82fe809b1ad42cd8695008314741b2402182360084465896f00d225f2010c6c90252029a003c0150d6a001c28e859b0d6618140308684800f3f5435a859b0d6618ec30285f90d2a0054650804106e63b247e784851aaa00847828cf52146059c69c82e701b6422c25880e301ca3c342d9804d000d008635986050082328400a8019010a14fc35a859b0d6618ec02083731aaa18142fc802100ae04fc0a340219942) (q (ReplayFast.packedGroup 6 0x8401a8deb0d9200fc22880051ae500d636480a5018a02dc064862d05620b2c0a2811701622cb40c2808c8043318c2ba84d31a2609440ba800b0c761a540a382bd0042082465b80350d9200dc009803f87ce029405b80c9021602a201bc0f302dd00d60a38a4d04fa09d4228845d1c7e07e420b81088063318c2cb80110d0100be6898058805b000c36480c6805303e40a84025828e05e470980c28047029405080a6803f4094138401b8746001a00cc271028e002c1e480190d92006c31b819300ae046c454805d1245006e364861100164094358901f0b2a25ec02b811b12de22a4491800912fa19cc0378385020e009200cc05f0792002c8128019203e004405780a50236032c05380c70d021b7c2ef80be80330f2400586370196046c04780bf014a07940634017800e017a007c617207d002e005800f009a000a007c8cb0017304c00383c5078e002c6318d75001e051c00b896f1302248c08f897a802f304c00383c7001e051c00586b10c0a17e46ba8c63078a0e8c001896f1302248c0508215002e0a84152814d072a33440168c9709920bcc54240178ba616dc5f08205024a355a007c00b0d6218142fc8d751826318c00383c5078e0e8c001801f028e029c0638027017e018438e83af05ea13a42e98d570296056c23a400d8f4a367a005c00d1826001c3578575078a0f1c001814700160ac40a68923001e26bc2c9897b12de047c3f78980801f001c1e289230c9e23ec16483c7028e25f46ac82dd05be12a44b380fd0046344c4b780a1139e00bc0db840507be13fa005cc13000e00341e283a30006003c491800b11f61c74327838f0d0222a42e980530bbe2602005cc13000e0f140078923001a1abc1d1800305c60b2400588a904aa005c4d7859307ba00c40328980802f032c454838d000e0f1449182c90cce0b8c2ba897d002e25ec19186731b5e0dc44b38045036d005e689801b2116041a005cc13000e0f14007892305920b8c00583c7028e00342ba8003072a01f44b3801712fa03f40118d13003213241798c1e8047032c00383a3002225ec3428cab065a1d843e84017800e0f1449183c7028e000c4d7859307ba04744bd84c905e61a1408183431661002e1e0800f1826001c35783c500060af4454800b005223ea005c2550046248c065800707460b241c6800b002e00c44c085df0d1203ec2e64031873a3b9c0874029800e0f1449183a30e3a00241c786810fce174c0298980801f304c00383c50746000c00f80c7001e0f0415e809b0052002c073871d00120e3c34087e70ba6014c05f4029800e0f141d1801707260254013401f8d92000a007cc13000e0f1c0a3800d0d5e0f141d18003018e007c062832f004e003c6fa8fb906860c2c08a8088801f001c1d183c5004e0f1c34c800f00820b4a013c0c7018a0cbc164862d017e01a402485d305aa026a007c007078e051c35783c50d32003c34c866303e63cd2007c661071e378434282e72146118c056800f122d007e6098007078a031c00683a300061c74327838f01361a0412a85d3073a02fc23d871d001200dc170400d9826000c00680290562007c0048026803f304c00383c7000600a436481470562007a013c007078e051c001871d071e1a141a486810aba0f142918699090a0d9c357832309de10046f98091004e0c74018861d006a12cc111825b17420fa45c6403585763bfc6d08469025e302a018c4a101c900a6609800d00061c741c786810ba6157400383c50d3212140a1857500620c8c0048029020e248c4bd897d130240ec77640319826001c1e38147001a000c38e855d09a60dac0a1857507461a646898ebd020e25f44b781b70aaa211c3e982f90eae01f46f488a8801b304c00383c70006051c1e283a3001a1b2415880c7018a0cbc164801f00221a042e985df00d1007e0af80c91826001c1b5814307461a646898ebd014e06dc4238b1701fe095403e809a801b057c6098007078e051c1b581430aea1a640068d131d7a041c4be896f036e006c423807d05f1006e4be80cb11f625bc04588a8801b057c6098007078a000c0088007074625ec4be80cb124623ec26c868f0cce09fc04a8980800700340db80471826001c01883c5006a422c2ba801f126a0e8c066801b130626fc07c81030006266c655830d1b5d00d600f817b008e304c0038031078a24d44708c6301c235d44df89ab023e272a018c95b008e304c0038695003e05ec1ab803109ba14f41f983ca8063011c0188c630aea007c00d80cd130600d4001899a8063007c0bd8c13008e1a541698357000e0e8c00d854d0b4200c46ba900d010a238412c803f016202cc4d54035875200d2025c69106b101263388374806704340804031803e006c2bc857d134500ae166804a803f007c0a3800d1826021c2cd9025207a0bd40db401f828e021c066801b003e266c2b789bf09b21534812811119121f5c674802b00ce36ba015c0cd0ca2199c34e89111f7a260c4ad807b11c1007e0068003036d006e00d8fed0c35006e00f89c50036021c015880500620dac003403185ba041200dc031003600cc180803d8796001a00dc13513a6006c019803d137e051c2c180310cda0b344e28199028607ec4704033801a06dc01989c4807b2714018801f010e163c2098c130602021c2c7801f0a56163c7ea900d0376) (ReplayFast.packedGroup 5 0x2c08d80cb0c563e6412c88ca802f03c4074898900223aa2006c00d002e0c0401680ca802f00341e48016801b003400e80b7015e031c01190250b2a029c05280cb0dbe35d405f4023816e031c1668691001a02bc00e8025007e184c0a383b70206010426480a7089618ac2c0804313d6008c1fa8a5f0f4e1e943d6898d0e52343c1a78b310342378c12c80388087004462c80ea80833f4c00ec0c9001a007405785790aee051c81280a6803b003405780c700ae00fc006801d028e409407f844d002218b402f80a70086025405f401d889a02dc1db86730206018c02f830d09890036006801d1fde0c0401680ce803b02dc0068d13099203fc0658301005a011415883a70b360f240898c110866073a006cd13099203fc01f86130c46037c0258041028e0f2c024801d016e284c052862d04b20d3c053800d0191010605280b7008e0ac402080c71df240f405f4047808e0372025c44b089a027a024c0d3009202e2020c0410195012606b84d10175011e0689025007e184c05580a30896407c06782590d220e8c31b80c10b0a190c0254041865a0104016902501fe1324022c02d018e02dc05283c9013a0ac41d38c11048234da020c03f06020ccc19780c5016e186c0208147008a188c0644045865e031400481b7074a051461587d719d20f8c6ce404180120e94348803f0c2605ec812807f014a03fc26480a701ca0964158844b188a161400c820b017d00fe0548081000500d623f8402800b001449140318032001a017c00b04e1009601784b5097600bc01280310aba00d40b984bb005e000c0088c1302ba035424d40379b9a0f2a01acc130aba16540a3800300223f4c0058697006a001c34282d30d5e00dc6f580551c260a04305403788aa189420e403582da0572018c003004a165401784bb1b1200c48188fd318da059c23e8d690a7605a4232800b006612ec323804f146204ec60240318006017c0178003002212ec0188d8900161a5c6f580830cc500c60178c6d02b212ec6c480250b2a000c7e9800b0066191c008805f000e00c474f82131a82315456f8c0900a2302a018c647028e0af41628e1302f1009601784bb1826000c00880311f8636247178fd300161a5c340803502ce00cc1698024806b115424085af08f900c6717816b1cca1ac2017cfd3000603fc36482f2800b0014093861a805b304c002c0030d92000c005811b005a000c0028147018e029401182c30ea6319468c80c5112e0162016c003000a051c05380c9001602dc03880a4804340cc0db4005800600b4018800706f60e8c0178fd300161a540a3832d062e09441a28311062a3da463184d30aea))) (q (q (ReplayFast.packedGroup 4 0x6dc3508f49104a207463988cb1f5234ac2d4887d12450056065800f003a005c004801512de017c01886110041005e00b80cb070a04aa00bc0cb005200562338004801f007c065800f0d76262460983571a260164464400f828e032c47d8015000a06dc138803b0c76070a002c0cb007e00740028009002e008c0148025204a23ec0a381450ade199c147800f0aea20743e68c7305660e8c7944025803a001400480cb004600a400b803f004a051c47d896f0cce003c7ec881d12f631cc7f788cb1a56248a012c14512de15f414788fa804700740058942802f005c4be4005802e25f40118147000a06dc26b80cb0cca005c07a82f30992285401f844d003a002c308868b1286304c4b7862b0d52001c1dc88cb059a3ea412c802b06da25ec81e8980804700140db82f3099200fc226801701ea007400580cb0c2205ec011814516e625a400a8caf11f63d8c0194005803a344c02f8675003a40940a3800b0196004408d897b036e01ac00a81210009008e00e800b002e00fc462893f1282273c49e401d81d2262200bc2711ff2005c076803f019606dc138805f000e002c1d1811b00460ef4405801d1049008e01f801701da09c400580cb016200cc02f8697036e363410580351ede10144c086630c4611bc163897b1f6a1e8200ec03f04e2) (ReplayFast.packedGroup 3 0x1f9c05f400f800a05ec04d8033003218546f581328013015c0078009000a000402f8271000e0e8c1e48026801f003c1388009000a002c00686371cda4114077400f800a000481b86c30179002600481b6800b1b24000c02f04e200044be8005096a00440078ea9036d003e0028fc3028e12d4008811b01961a2c332805f1ff2001c4bd85810746135400988fb001e0b2c3bb87750eaa260431b83471195004e7e18036801f3f0c0a380b111f63ff446540018046003c4b78015002e00741ab862b089e004c1338deb00021fdc3bb805f11f6006c7594013803e001400988a8803f0074065854d002a0adc00b8611020e)) (q (ReplayFast.packedGroup 1 0xb4180803d00bd0016138800b02360014005800d1f86409400484f10002017c00380a701920f24052862b089e031c007801108ce0f9a008c0a504f6) (ReplayFast.packedGroup 0 0x600bc13880050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24873 : (runProg 6 (evenMask 217) (s24873,get4 s24873 0) p24873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h87 h96 h100 h110 h112 h114 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s24873 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u50 50),Z6528,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1703 65),Z7643,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2743 117)⟩,⟨⟨Z225,(R (R Z5040 u48 48) u112 112),Z225,Z225⟩,⟨Z1116,Z6959,Z1116,Z1116⟩,(R Z1974 u110 110),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z493,Z5361,Z493,Z493⟩,⟨Z1341,(R (R Z7168 u74 74) u110 110),Z1341,Z1341⟩,(R (R (R Z2187 u74 74) u110 110) u122 122),Z3390⟩,⟨⟨Z708,(R (R (R Z5633 u48 48) u96 96) u112 112),Z708,Z708⟩,⟨Z1505,Z7423,Z1505,Z1505⟩,Z2419,Z3603⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u87 87),(R Z6736 u74 74),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1782,Z7675,Z1782,Z1782⟩,(R u117 Z2787 117)⟩,⟨⟨Z301,(R Z5102 u96 96),Z301,Z301⟩,⟨Z1154,Z6998,Z1154,Z1154⟩,Z2008,Z3183⟩,⟨⟨(R u4 Z548 4),(R Z5435 u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,Z7200,Z1384,Z1384⟩,Z2226,Z3446⟩,⟨⟨Z730,(R (R Z5710 u48 48) u112 112),Z730,Z730⟩,⟨(R Z1548 u96 96),(R Z7449 u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R Z2449 u112 112),Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4564 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),Z6837,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z7737 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u4 Z345 4),(R Z5220 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z7051 u74 74),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,(R Z2052 u48 48),(R u64 Z3271 64)⟩,⟨⟨(R Z595 u74 74),(R Z5513 u96 96),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1424,Z7251,Z1424,Z1424⟩,Z2284,Z3498⟩,⟨⟨Z746,(R (R Z5800 u48 48) u112 112),Z746,Z746⟩,⟨Z1571,Z7512,Z1571,Z1571⟩,Z2634,Z3725⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z6913 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u117 Z1917 117),(R u121 Z2944 121)⟩,⟨⟨Z384,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z384,Z384⟩,⟨Z1282,(R Z7109 u74 74),Z1282,Z1282⟩,(R u121 Z2117 121),Z3341⟩,⟨⟨Z637,(R Z5583 u120 120),Z637,Z637⟩,⟨Z1473,(R Z7303 u110 110),Z1473,Z1473⟩,(R Z2342 u110 110),Z3575⟩,⟨⟨(R Z783 u48 48),Z6061,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1618,Z7579,Z1618,Z1618⟩,(R u114 Z2696 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z905 114),Z6545,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1734,Z7647,Z1734,Z1734⟩,(R u117 Z2750 117)⟩,⟨⟨Z251,(R Z5059 u87 87),Z251,Z251⟩,⟨Z1121,Z6971,Z1121,Z1121⟩,Z1982,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z517,Z5388,Z517,Z517⟩,⟨Z1358,Z7177,Z1358,Z1358⟩,Z2196,Z3417⟩,⟨⟨Z712,(R (R (R Z5637 u48 48) u96 96) u112 112),Z712,Z712⟩,⟨Z1513,Z7428,Z1513,Z1513⟩,(R Z2424 u48 48),Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z6762,Z970,Z970⟩,⟨Z1791,Z7685,Z1791,Z1791⟩,(R u53 Z2807 53)⟩,⟨⟨Z307,(R (R (R Z5120 u48 48) u96 96) u112 112),Z307,Z307⟩,⟨Z1185,Z7024,Z1185,Z1185⟩,Z2013,Z3211⟩,⟨⟨(R u4 Z557 4),(R (R Z5447 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1392 u123 123),(R Z7223 u110 110),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R Z2236 u123 123),Z3467⟩,⟨⟨Z734,(R (R Z5733 u48 48) u112 112),Z734,Z734⟩,⟨Z1556,(R Z7457 u110 110),Z1556,Z1556⟩,(R u57 (R u53 Z2518 53) 57),Z3684⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z6884 u74 74),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z7787 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2882⟩,⟨⟨(R u4 Z352 4),(R (R Z5236 u87 87) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z7070 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),(R u64 Z3279 64)⟩,⟨⟨(R Z621 u14 14),(R Z5519 u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1436,(R Z7261 u110 110),Z1436,Z1436⟩,(R (R Z2293 u100 100) u112 112),Z3505⟩,⟨⟨Z750,(R (R Z5822 u48 48) u112 112),Z750,Z750⟩,⟨Z1598,(R Z7527 u110 110),Z1598,Z1598⟩,Z2649,Z3730⟩⟩,⟨⟨⟨Z175,(R (R Z4995 u48 48) u112 112),Z175,Z175⟩,⟨Z1087,Z6921,Z1087,Z1087⟩,Z1937,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5308 u87 87) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z7115 u74 74),Z1302,Z1302⟩,(R u121 Z2125 121),Z3355⟩,⟨⟨(R u78 Z681 78),(R Z5593 u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1479,Z7337,Z1479,Z1479⟩,Z2347,Z3582⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6193,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u64 Z1622 64),Z7595,(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R u53 Z2722 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z6561,Z922,Z922⟩,⟨(R Z1738 u50 50),Z7654,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u78 Z263 78),Z5074,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1126,(R Z6978 u110 110),Z1126,Z1126⟩,Z1995,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z535,(R (R (R Z5399 u48 48) u112 112) u120 120),Z535,Z535⟩,⟨Z1368,Z7186,Z1368,Z1368⟩,Z2212,Z3424⟩,⟨⟨Z716,Z5661,Z716,Z716⟩,⟨Z1531,Z7432,Z1531,Z1531⟩,Z2440,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4140 u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z6819,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1814 u100 100),Z7695,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z330 u87 87),(R (R Z5150 u48 48) u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1191,(R Z7032 u110 110),Z1191,Z1191⟩,Z2025,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z5466 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1398,Z7232,Z1398,Z1398⟩,Z2242,Z3472⟩,⟨⟨Z738,(R (R Z5754 u48 48) u112 112),Z738,Z738⟩,⟨Z1561,Z7477,Z1561,Z1561⟩,(R u114 Z2599 114),Z3690⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4924 u87 87) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z6895 u74 74),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z7838 u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5254 u87 87) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R Z7083 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3321⟩,⟨⟨(R u78 Z627 78),(R (R Z5544 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1444,Z7280,Z1444,Z1444⟩,Z2304,Z3536⟩,⟨⟨Z755,(R (R (R Z5848 u48 48) u112 112) u120 120),Z755,Z755⟩,⟨Z1608,Z7555,Z1608,Z1608⟩,(R (R Z2665 u113 113) u123 123),Z3737⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5013,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1098,Z6934,Z1098,Z1098⟩,Z1954,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z430 65),(R Z5327 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R Z7126 u74 74),Z1316,Z1316⟩,Z2136,Z3373⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z5603 u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1496,Z7368,Z1496,Z1496⟩,Z2365,Z3589⟩,⟨⟨(R u65 Z843 65),Z6309,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1626 64),(R Z7619 u110 110),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u53 Z2731 53),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z6668,Z940,Z940⟩,⟨(R u114 Z1755 114),(R Z7663 u110 110),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u78 Z274 78),Z5088,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1137,Z6986,Z1137,Z1137⟩,Z2003,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z543,Z5429,Z543,Z543⟩,⟨Z1375,Z7194,Z1375,Z1375⟩,Z2219,Z3430⟩,⟨⟨Z720,Z5685,Z720,Z720⟩,⟨(R u78 Z1543 78),(R Z7440 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2445,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z6825 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z7719 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z335 4),(R Z5188 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1203,(R Z7041 u74 74),Z1203,Z1203⟩,Z2029,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z5493 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1418,Z7238,Z1418,Z1418⟩,(R Z2267 u48 48),Z3491⟩,⟨⟨Z742,(R (R Z5772 u48 48) u112 112),Z742,Z742⟩,⟨Z1566,Z7501,Z1566,Z1566⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4959 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z6906,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u117 Z1909 117),(R u57 Z2928 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5270 u48 48) u87 87) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R Z7095 u74 74),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2095 57),Z3331⟩,⟨⟨(R u78 Z632 78),(R (R Z5567 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,Z7295,Z1469,Z1469⟩,Z2320,Z3543⟩,⟨⟨(R Z779 u14 14),(R (R Z5852 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1613 64),Z7571,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R Z2689 u50 50),Z3749⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5029 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1108,Z6940,Z1108,Z1108⟩,Z1969,(R u64 Z3070 64)⟩,⟨⟨(R Z462 u14 14),(R Z5342 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z7141 u74 74) u110 110),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,Z2157,Z3384⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z5615 u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1500,Z7411,Z1500,Z1500⟩,Z2414,Z3595⟩,⟨⟨(R Z859 u113 113),Z6456,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1692 65),Z7637,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3809,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u114 Z897 114),Z6533,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1706 u113 113),Z7644,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u117 Z2744 117)⟩,⟨⟨Z228,(R (R Z5041 u48 48) u112 112),Z228,Z228⟩,⟨Z1117,Z6964,Z1117,Z1117⟩,(R Z1975 u110 110),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z512,(R (R Z5366 u48 48) u112 112),Z512,Z512⟩,⟨Z1346,(R Z7170 u74 74),Z1346,Z1346⟩,(R (R (R Z2188 u74 74) u110 110) u122 122),Z3412⟩,⟨⟨Z709,(R (R (R (R Z5634 u48 48) u96 96) u112 112) u120 120),Z709,Z709⟩,⟨Z1507,Z7424,Z1507,Z1507⟩,Z2420,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z6746 u74 74),Z967,Z967⟩,⟨Z1787,Z7676,Z1787,Z1787⟩,(R u117 Z2788 117)⟩,⟨⟨Z302,Z5114,Z302,Z302⟩,⟨Z1155,Z7003,Z1155,Z1155⟩,Z2009,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1389 u123 123),Z7209,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2228,Z3449⟩,⟨⟨Z731,(R Z5721 u120 120),Z731,Z731⟩,⟨Z1553,Z7450,Z1553,Z1553⟩,(R Z2450 u112 112),Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4624 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z6854,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z7757,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z5222 u87 87) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z7053 u74 74),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,(R Z2055 u48 48),(R u64 Z3273 64)⟩,⟨⟨Z599,(R (R (R Z5514 u48 48) u96 96) u112 112),Z599,Z599⟩,⟨Z1429,(R Z7253 u110 110),Z1429,Z1429⟩,(R (R Z2289 u100 100) u112 112),Z3500⟩,⟨⟨Z747,(R (R Z5818 u48 48) u112 112),Z747,Z747⟩,⟨Z1591,Z7516,Z1591,Z1591⟩,Z2635,Z3726⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4991,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z6915,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1919,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z387,(R (R (R Z5296 u48 48) u87 87) u112 112),Z387,Z387⟩,⟨Z1288,(R Z7111 u74 74),Z1288,Z1288⟩,(R u121 Z2119 121),Z3351⟩,⟨⟨Z639,(R Z5588 u96 96),Z639,Z639⟩,⟨Z1474,Z7304,Z1474,Z1474⟩,(R Z2344 u110 110),Z3577⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z6124 u74 74),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1619 64),Z7582,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2701,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z908 114),Z6549,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1735 u50 50),(R Z7648 u110 110),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5066 u48 48) u87 87) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1122,Z6972,Z1122,Z1122⟩,Z1984,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z523,(R (R Z5390 u48 48) u112 112),Z523,Z523⟩,⟨Z1363,Z7180,Z1363,Z1363⟩,Z2198,Z3418⟩,⟨⟨Z713,(R Z5645 u96 96),Z713,Z713⟩,⟨Z1515,Z7429,Z1515,Z1515⟩,(R Z2425 u48 48),Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z6767,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z7688,Z1803,Z1803⟩,(R u53 Z2809 53)⟩,⟨⟨Z316,(R Z5125 u96 96),Z316,Z316⟩,⟨Z1186,Z7025,Z1186,Z1186⟩,Z2020,(R u64 Z3221 64)⟩,⟨⟨(R u4 Z560 4),Z5452,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1393 u123 123),Z7227,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R Z2238 u123 123),Z3469⟩,⟨⟨Z735,(R (R (R Z5734 u48 48) u112 112) u120 120),Z735,Z735⟩,⟨Z1557,Z7459,Z1557,Z1557⟩,(R u57 (R u53 Z2524 53) 57),Z3686⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4666 u48 48) u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),(R Z6885 u74 74),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z7792 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z5240 u48 48) u87 87) u96 96) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z7071 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2078 u100 100) u112 112),(R u64 Z3282 64)⟩,⟨⟨(R Z622 u14 14),(R (R Z5525 u48 48) u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1441 u96 96),Z7263,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R (R Z2294 u100 100) u112 112),Z3506⟩,⟨⟨Z752,(R (R (R Z5843 u48 48) u112 112) u120 120),Z752,Z752⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z7535 u110 110),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,(R (R Z2660 u113 113) u123 123),Z3732⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5000,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,Z6924,Z1088,Z1088⟩,Z1939,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5309 u87 87) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R Z7116 u74 74),Z1305,Z1305⟩,(R u121 Z2126 121),Z3357⟩,⟨⟨(R u78 Z686 78),(R (R Z5594 u96 96) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1485,(R Z7339 u110 110),Z1485,Z1485⟩,Z2353,Z3583⟩,⟨⟨Z811,Z6209,Z811,Z811⟩,⟨Z1623,Z7599,Z1623,Z1623⟩,(R u53 Z2723 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z6577,Z926,Z926⟩,⟨Z1743,Z7655,Z1743,Z1743⟩,(R u53 Z2756 53)⟩,⟨⟨Z264,(R Z5075 u96 96),Z264,Z264⟩,⟨Z1127,Z6979,Z1127,Z1127⟩,Z1998,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z538,(R (R Z5401 u48 48) u112 112),Z538,Z538⟩,⟨Z1370,Z7190,Z1370,Z1370⟩,Z2215,Z3425⟩,⟨⟨Z717,(R (R Z5665 u48 48) u112 112),Z717,Z717⟩,⟨(R u78 Z1532 78),Z7434,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2441,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4204 u87 87) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z6820,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1815 u100 100),Z7699,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z332 u87 87),(R (R Z5165 u48 48) u112 112),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1197,Z7034,Z1197,Z1197⟩,Z2026,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u4 Z566 4),Z5486,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1401,(R Z7234 u110 110),Z1401,Z1401⟩,(R Z2264 u48 48),Z3475⟩,⟨⟨Z739,(R (R Z5761 u48 48) u112 112),Z739,Z739⟩,⟨Z1562,(R Z7479 u110 110),Z1562,Z1562⟩,(R u114 Z2602 114),Z3691⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4926 u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1023,(R Z6899 u74 74),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z7840,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z7089 u74 74),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2083,Z3323⟩,⟨⟨(R u78 Z628 78),(R (R Z5552 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1445 u96 96),Z7281,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2316,Z3538⟩,⟨⟨Z756,(R (R (R Z5849 u48 48) u112 112) u120 120),Z756,Z756⟩,⟨Z1609,Z7567,Z1609,Z1609⟩,Z2666,Z3738⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5014 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,Z6935,Z1100,Z1100⟩,Z1957,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5333 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R Z7131 u74 74),Z1319,Z1319⟩,Z2149,Z3375⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z5606 u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1497,(R Z7384 u110 110),Z1497,Z1497⟩,(R (R Z2370 u14 14) u48 48),Z3591⟩,⟨⟨(R u65 Z845 65),Z6361,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1627,Z7621,Z1627,Z1627⟩,(R u53 Z2732 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,Z6716,Z941,Z941⟩,⟨(R Z1760 u100 100),Z7667,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨Z277,(R Z5089 u96 96),Z277,Z277⟩,⟨Z1146,Z6990,Z1146,Z1146⟩,Z2004,(R u64 Z3170 64)⟩,⟨⟨Z544,(R Z5431 u96 96),Z544,Z544⟩,⟨Z1378,Z7196,Z1378,Z1378⟩,Z2220,Z3441⟩,⟨⟨Z722,(R (R (R Z5689 u48 48) u112 112) u120 120),Z722,Z722⟩,⟨Z1544,Z7442,Z1544,Z1544⟩,Z2446,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z6826,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z7721,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u4 Z339 4),(R Z5193 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z7042 u74 74),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2030,(R u64 Z3266 64)⟩,⟨⟨(R u68 Z589 68),(R Z5509 u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1419,Z7242,Z1419,Z1419⟩,(R Z2268 u48 48),Z3493⟩,⟨⟨Z743,(R (R Z5773 u48 48) u112 112),Z743,Z743⟩,⟨Z1567,Z7502,Z1567,Z1567⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4964,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),Z6907,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u117 Z1911 117),(R u57 Z2929 57)⟩,⟨⟨(R u68 Z377 68),(R Z5283 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),(R Z7105 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2102 57),Z3335⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1470,Z7296,Z1470,Z1470⟩,Z2321,Z3548⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5914,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1614,Z7572,Z1614,Z1614⟩,(R Z2690 u50 50),Z3750⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5034,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1110,(R Z6942 u110 110),Z1110,Z1110⟩,(R Z1971 u110 110),(R u64 Z3071 64)⟩,⟨⟨Z464,(R (R (R Z5345 u48 48) u96 96) u112 112),Z464,Z464⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z7143 u74 74),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,Z2164,Z3385⟩,⟨⟨Z705,(R (R (R Z5618 u48 48) u96 96) u112 112),Z705,Z705⟩,⟨Z1501,Z7414,Z1501,Z1501⟩,Z2415,Z3596⟩,⟨⟨Z864,Z6472,Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z7639 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2739 117),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z899 114),Z6537,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1712,Z7645,Z1712,Z1712⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z249 u14 14),(R Z5053 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1119,Z6965,Z1119,Z1119⟩,(R Z1976 u110 110),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z514,Z5371,Z514,Z514⟩,⟨Z1347,Z7173,Z1347,Z1347⟩,Z2189,Z3413⟩,⟨⟨Z710,(R (R (R Z5635 u48 48) u96 96) u112 112),Z710,Z710⟩,⟨Z1509,Z7425,Z1509,Z1509⟩,Z2421,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u87 87),Z6752,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1788,(R Z7682 u110 110),Z1788,Z1788⟩,(R u117 Z2789 117)⟩,⟨⟨Z303,(R Z5115 u96 96),Z303,Z303⟩,⟨Z1182,(R Z7005 u110 110),Z1182,Z1182⟩,Z2010,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z5438 u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1390 u123 123),Z7220,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2230,Z3462⟩,⟨⟨Z732,(R (R Z5725 u48 48) u112 112),Z732,Z732⟩,⟨Z1554,Z7451,Z1554,Z1554⟩,(R Z2451 u112 112),Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z6870 u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R Z7783 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2878⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z7056 u74 74),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R Z2056 u48 48),(R u64 Z3275 64)⟩,⟨⟨Z615,(R (R Z5517 u96 96) u120 120),Z615,Z615⟩,⟨Z1430,Z7254,Z1430,Z1430⟩,(R (R Z2290 u100 100) u112 112),Z3501⟩,⟨⟨Z748,(R (R (R Z5819 u48 48) u112 112) u120 120),Z748,Z748⟩,⟨Z1592,(R Z7518 u110 110),Z1592,Z1592⟩,Z2639,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4992,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u87 87),Z6917,(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z1924,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z7112 u74 74),Z1299,Z1299⟩,(R u121 Z2121 121),Z3352⟩,⟨⟨Z651,(R Z5590 u96 96),Z651,Z651⟩,⟨Z1475,Z7332,Z1475,Z1475⟩,(R Z2345 u110 110),Z3579⟩,⟨⟨(R u78 Z785 78),(R Z6129 u74 74),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1620,(R Z7584 u110 110),Z1620,Z1620⟩,(R u114 Z2707 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R Z6553 u110 110),Z911,Z911⟩,⟨(R Z1736 u50 50),Z7649,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u78 Z256 78),(R Z5071 u87 87),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1124,Z6973,Z1124,Z1124⟩,Z1986,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z526,Z5395,Z526,Z526⟩,⟨Z1364,Z7182,Z1364,Z1364⟩,Z2207,Z3420⟩,⟨⟨Z714,(R (R Z5648 u96 96) u120 120),Z714,Z714⟩,⟨Z1518,(R Z7430 u110 110),Z1518,Z1518⟩,(R Z2426 u48 48),Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z6781,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z7691,Z1805,Z1805⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z328 u87 87),Z5136,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1187,(R Z7027 u110 110),Z1187,Z1187⟩,Z2021,Z3237⟩,⟨⟨(R u4 Z561 4),(R (R Z5457 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z7228,Z1394,Z1394⟩,(R Z2239 u123 123),Z3470⟩,⟨⟨Z736,(R (R Z5736 u48 48) u112 112),Z736,Z736⟩,⟨Z1558,(R Z7475 u110 110),Z1558,Z1558⟩,(R u57 (R u53 Z2525 53) 57),Z3688⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4668 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z6886 u74 74),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z7819 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5245 u87 87) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z7076 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2079 u100 100) u120 120),Z3317⟩,⟨⟨(R Z623 u14 14),Z5530,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1442 u96 96),Z7276,(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2295,Z3527⟩,⟨⟨Z753,(R (R Z5845 u48 48) u112 112),Z753,Z753⟩,⟨(R (R Z1601 u87 87) u96 96),Z7537,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R (R Z2661 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5005 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,Z6926,Z1090,Z1090⟩,Z1942,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5320 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,(R Z7122 u74 74),Z1311,Z1311⟩,(R u121 Z2128 121),Z3359⟩,⟨⟨(R u78 Z692 78),(R Z5596 u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,Z7341,Z1487,Z1487⟩,Z2354,Z3585⟩,⟨⟨(R u1 Z814 1),Z6253,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1624 64),(R Z7601 u110 110),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u53 Z2724 53),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z6657 u110 110),Z935,Z935⟩,⟨(R u114 Z1744 114),(R Z7656 u110 110),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u78 Z268 78),Z5076,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1134,Z6980,Z1134,Z1134⟩,Z2001,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z540,Z5410,Z540,Z540⟩,⟨Z1372,Z7191,Z1372,Z1372⟩,Z2216,Z3427⟩,⟨⟨Z718,Z5678,Z718,Z718⟩,⟨(R u78 Z1534 78),Z7435,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2443,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4424 u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z6821,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1816 u100 100),(R Z7701 u110 110),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z333 u87 87),(R (R (R Z5174 u48 48) u112 112) u120 120),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1198,(R Z7037 u74 74),Z1198,Z1198⟩,Z2027,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5490 u48 48) u112 112) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1409,Z7235,Z1409,Z1409⟩,(R Z2265 u48 48),Z3488⟩,⟨⟨Z740,(R (R Z5769 u48 48) u112 112),Z740,Z740⟩,⟨Z1564,(R Z7483 u110 110),Z1564,Z1564⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3692⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4935 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),Z6902,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u117 Z1905 117),(R u57 Z2926 57)⟩,⟨⟨(R u68 Z371 68),(R Z5263 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z7091 u74 74) u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2086 57),Z3325⟩,⟨⟨(R u78 Z629 78),(R (R Z5559 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1446 u96 96),(R Z7287 u110 110),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2318,Z3539⟩,⟨⟨Z757,(R (R Z5850 u48 48) u112 112),Z757,Z757⟩,⟨Z1611,Z7568,Z1611,Z1611⟩,Z2671,Z3739⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5019,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1104,Z6936,Z1104,Z1104⟩,Z1963,Z3052⟩,⟨⟨(R Z436 u74 74),(R Z5340 u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1325,(R (R Z7133 u74 74) u110 110),Z1325,Z1325⟩,Z2151,Z3376⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5609 u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1498,Z7386,Z1498,Z1498⟩,Z2401,Z3593⟩,⟨⟨(R u65 Z849 65),Z6409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z7633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z6719,Z943,Z943⟩,⟨Z1765,(R Z7669 u110 110),Z1765,Z1765⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z281,Z5090,Z281,Z281⟩,⟨Z1151,Z6995,Z1151,Z1151⟩,Z2005,(R u64 Z3171 64)⟩,⟨⟨Z545,(R Z5432 u96 96),Z545,Z545⟩,⟨Z1379,(R Z7198 u110 110),Z1379,Z1379⟩,Z2222,Z3443⟩,⟨⟨Z723,(R (R Z5691 u48 48) u112 112),Z723,Z723⟩,⟨(R u78 Z1545 78),Z7444,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2447,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4466 u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z6827,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R Z7728 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u64 Z2873 64)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z7044 u74 74),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,Z2033,(R u64 Z3268 64)⟩,⟨⟨(R u68 Z590 68),(R Z5510 u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1420,(R Z7244 u110 110),Z1420,Z1420⟩,Z2271,Z3495⟩,⟨⟨Z744,(R Z5785 u120 120),Z744,Z744⟩,⟨Z1568,Z7506,Z1568,Z1568⟩,Z2613,Z3721⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4968,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z6909,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u117 Z1913 117),(R u121 Z2940 121)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z7107 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2112 121),Z3337⟩,⟨⟨(R u78 Z634 78),(R (R Z5570 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1471,Z7299,Z1471,Z1471⟩,Z2334,Z3563⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z5981,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1616 64),(R Z7574 u110 110),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R Z2692 u50 50),Z3753⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5037 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,Z6943,Z1113,Z1113⟩,(R Z1972 u110 110),Z3072⟩,⟨⟨(R Z465 u14 14),(R Z5350 u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z7159 u74 74) u110 110),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3386⟩,⟨⟨Z706,(R (R (R Z5625 u48 48) u96 96) u112 112),Z706,Z706⟩,⟨Z1502,Z7417,Z1502,Z1502⟩,Z2416,Z3601⟩,⟨⟨Z885,(R Z6480 u110 110),Z885,Z885⟩,⟨(R u65 Z1698 65),Z7640,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2740 117),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z903 114),Z6541,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1723,Z7646,Z1723,Z1723⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z250 u14 14),(R Z5058 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1120,(R Z6967 u110 110),Z1120,Z1120⟩,Z1977,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z515,(R (R Z5375 u48 48) u112 112),Z515,Z515⟩,⟨Z1349,Z7176,Z1349,Z1349⟩,Z2194,Z3415⟩,⟨⟨Z711,(R (R (R Z5636 u48 48) u96 96) u112 112),Z711,Z711⟩,⟨Z1511,Z7426,Z1511,Z1511⟩,(R Z2423 u48 48),Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u87 87),Z6758,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1789,(R Z7683 u110 110),Z1789,Z1789⟩,Z2806⟩,⟨⟨Z306,(R Z5116 u96 96),Z306,Z306⟩,⟨Z1184,(R Z7023 u110 110),Z1184,Z1184⟩,Z2012,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u4 Z555 4),(R Z5441 u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1391 u123 123),Z7221,(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2233,Z3465⟩,⟨⟨Z733,Z5730,Z733,Z733⟩,⟨Z1555,Z7455,Z1555,Z1555⟩,(R Z2452 u112 112),Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z6872,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z7785,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z5235 u87 87) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z7066 u74 74),Z1235,Z1235⟩,Z2060,(R u64 Z3277 64)⟩,⟨⟨(R Z620 u14 14),(R Z5518 u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1435,Z7259,Z1435,Z1435⟩,(R Z2292 u100 100),Z3503⟩,⟨⟨Z749,(R (R Z5821 u48 48) u112 112),Z749,Z749⟩,⟨Z1595,Z7525,Z1595,Z1595⟩,Z2645,Z3729⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4994,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1076,Z6920,Z1076,Z1076⟩,Z1935,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z392 1),(R Z5305 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R (R Z7114 u74 74) u110 110),Z1300,Z1300⟩,(R u121 Z2123 121),Z3353⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1476,Z7333,Z1476,Z1476⟩,(R Z2346 u110 110),Z3581⟩,⟨⟨(R u78 Z786 78),(R Z6164 u74 74),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u64 Z1621 64),Z7586,(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R (R Z2717 u100 100) u120 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z6557,Z917,Z917⟩,⟨(R Z1737 u50 50),Z7650,(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2753⟩,⟨⟨(R u78 Z262 78),(R Z5072 u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1125,Z6976,Z1125,Z1125⟩,Z1990,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z531,(R (R Z5398 u48 48) u112 112),Z531,Z531⟩,⟨Z1367,(R Z7184 u110 110),Z1367,Z1367⟩,Z2210,Z3422⟩,⟨⟨Z715,(R (R Z5656 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1526 u14 14),Z7431,(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2439,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4124 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z6787,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u100 100),(R Z7693 u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u53 Z2818 53)⟩,⟨⟨Z329,(R (R Z5141 u48 48) u112 112),Z329,Z329⟩,⟨Z1190,(R Z7031 u110 110),Z1190,Z1190⟩,Z2022,Z3257⟩,⟨⟨(R u4 Z563 4),Z5462,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1395,Z7229,Z1395,Z1395⟩,(R Z2241 u123 123),Z3471⟩,⟨⟨Z737,(R (R Z5737 u48 48) u112 112),Z737,Z737⟩,⟨Z1559,Z7476,Z1559,Z1559⟩,(R u114 Z2598 114),Z3689⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4672 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z6889 u74 74),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R Z7837 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),(R Z7080 u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3319⟩,⟨⟨(R u78 Z626 78),(R (R Z5535 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1443 u96 96),(R Z7279 u110 110),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2299,Z3528⟩,⟨⟨Z754,(R (R (R Z5847 u48 48) u112 112) u120 120),Z754,Z754⟩,⟨Z1607,(R Z7553 u110 110),Z1607,Z1607⟩,(R (R Z2663 u113 113) u123 123),Z3735⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5010,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R Z6928 u110 110),Z1093,Z1093⟩,Z1945,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z428 65),Z5325,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1315,(R (R Z7124 u74 74) u110 110),Z1315,Z1315⟩,Z2131,Z3372⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1495,Z7351,Z1495,Z1495⟩,Z2356,Z3586⟩,⟨⟨(R u65 Z840 65),Z6304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1625 64),Z7616,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u53 Z2725 53),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R Z6660 u110 110),Z938,Z938⟩,⟨(R u114 Z1746 114),Z7661,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z269 78),(R (R Z5081 u48 48) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1135,Z6982,Z1135,Z1135⟩,Z2002,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z541,(R (R Z5424 u48 48) u112 112),Z541,Z541⟩,⟨Z1373,Z7192,Z1373,Z1373⟩,Z2217,Z3428⟩,⟨⟨Z719,(R (R Z5680 u48 48) u112 112),Z719,Z719⟩,⟨(R u78 Z1536 78),Z7438,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2444,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4428 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z6823,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z7703,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2843 117)⟩,⟨⟨Z334,(R (R Z5176 u48 48) u112 112),Z334,Z334⟩,⟨Z1202,(R Z7038 u74 74),Z1202,Z1202⟩,Z2028,(R Z3263 u123 123)⟩,⟨⟨(R u68 Z580 68),(R (R Z5492 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1415,Z7236,Z1415,Z1415⟩,Z2266,Z3489⟩,⟨⟨Z741,(R (R (R Z5770 u48 48) u112 112) u120 120),Z741,Z741⟩,⟨Z1565,Z7486,Z1565,Z1565⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3696⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4941,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),Z6905,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u117 Z1907 117),(R u57 Z2927 57)⟩,⟨⟨(R u68 Z372 68),(R Z5266 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),(R Z7093 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2089 57),Z3327⟩,⟨⟨(R u78 Z631 78),Z5564,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z7290,Z1447,Z1447⟩,Z2319,Z3540⟩,⟨⟨Z758,(R (R Z5851 u48 48) u112 112),Z758,Z758⟩,⟨Z1612,Z7569,Z1612,Z1612⟩,Z2672,Z3741⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5022 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1107,Z6938,Z1107,Z1107⟩,Z1966,(R u64 Z3069 64)⟩,⟨⟨(R Z461 u14 14),(R Z5341 u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u122 122),(R Z7139 u74 74),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2154,Z3382⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R (R Z5610 u48 48) u96 96) u112 112),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1499,Z7395,Z1499,Z1499⟩,Z2412,Z3594⟩,⟨⟨(R u65 Z851 65),Z6453,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z7634,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u87 87),Z6725,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1770,(R Z7674 u110 110),Z1770,Z1770⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z290,Z5101,Z290,Z290⟩,⟨Z1153,(R Z6997 u110 110),Z1153,Z1153⟩,Z2007,(R u64 Z3174 64)⟩,⟨⟨Z546,(R Z5434 u96 96),Z546,Z546⟩,⟨Z1381,Z7199,Z1381,Z1381⟩,Z2224,Z3445⟩,⟨⟨Z729,Z5700,Z729,Z729⟩,⟨(R u78 Z1546 78),Z7447,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R Z2448 u112 112),Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4488 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z6833,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z7735,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u64 Z2874 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5209 u87 87) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z7047 u74 74),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,Z2036,(R u64 Z3269 64)⟩,⟨⟨(R u68 Z592 68),(R Z5511 u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1423,Z7246,Z1423,Z1423⟩,Z2278,Z3496⟩,⟨⟨Z745,(R (R (R Z5798 u48 48) u112 112) u120 120),Z745,Z745⟩,⟨Z1570,(R Z7508 u110 110),Z1570,Z1570⟩,Z2623,Z3722⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4979 u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z6911,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u117 Z1914 117),(R u121 Z2941 121)⟩,⟨⟨(R u68 Z379 68),(R Z5290 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z7108 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2115 121),Z3339⟩,⟨⟨(R u78 Z635 78),(R (R Z5571 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1472,Z7301,Z1472,Z1472⟩,Z2336,Z3574⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z5989,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1617,Z7576,Z1617,Z1617⟩,(R u114 Z2694 114),Z3754⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,Z6944,Z1114,Z1114⟩,Z1973,Z3098⟩,⟨⟨(R Z466 u14 14),(R (R Z5356 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z7161 u74 74),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,(R (R Z2186 u74 74) u122 122),Z3388⟩,⟨⟨Z707,(R Z5630 u96 96),Z707,Z707⟩,⟨Z1504,Z7421,Z1504,Z1504⟩,Z2417,Z3602⟩,⟨⟨(R Z887 u50 50),Z6493,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1700 65),Z7641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2741 117),Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24873 ok24873)
