import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s22032 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 963883580558852174) (lf 155655) (lf 155655)) (node (lf 105015105904783) (lf 124804502634516) (lf 105015105904783) (lf 105015105904783)) (node (lf 1008925627905540248) (lf 1153040265822011472) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178773)) (node (node (lf 9887580933094851559428) (lf 102266661716026) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980091061) (lf 990873291411587086) (lf 16980091061) (lf 16980091061)) (lf 108203214782563847118798918) (lf 3490139)) (node (node (lf 1253525) (lf 1008908577555562554) (lf 1253525) (lf 1253525)) (node (lf 7047094345) (lf 1153024868766679062) (lf 7047094345) (lf 7047094345)) (lf 8523735087) (lf 139646432673799)) (node (node (lf 127004935774371) (lf 15435874388) (lf 127004935774371) (lf 127004935774371)) (node (lf 8781587041621250719886) (lf 7305766433879904206896) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2072827) (lf 15301640199))) (node (node (node (lf 1597603) (lf 837768498414829614) (lf 1597603) (lf 1597603)) (node (lf 483379) (lf 138003474776124) (lf 483379) (lf 483379)) (lf 16913244364) (lf 3490077)) (node (node (lf 1187857) (lf 117659824472148) (lf 1187857) (lf 1187857)) (node (lf 140200551768223) (lf 855762000834707470) (lf 140200551768223) (lf 140200551768223)) (lf 1049465172316979368) (lf 3539303)) (node (node (lf 33537051025421) (lf 117661435084876) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107521091) (lf 990883187821690906) (lf 6107521091) (lf 6107521091)) (lf 974965) (lf 95666437783598)) (node (node (lf 3154468875) (lf 14362214486) (lf 3154468875) (lf 3154468875)) (node (lf 114912858317001) (lf 855787289602146364) (lf 114912858317001) (lf 114912858317001)) (lf 9445872513900345131196) (lf 11677319196))) (node (node (node (lf 1368199) (lf 7896125293534955274286) (lf 1368199) (lf 1368199)) (node (lf 9002857884217955877012) (lf 1044959922079203408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 193520556818520) (lf 3375425)) (node (node (lf 14027202705) (lf 1474650) (lf 14027202705) (lf 14027202705)) (node (lf 1613893) (lf 1153049057485979662) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 3539315)) (node (node (lf 15100797081) (lf 8265105228598277226574) (lf 15100797081) (lf 15100797081)) (node (lf 121510062301381) (lf 1153035864151556122) (lf 121510062301381) (lf 121510062301381)) (lf 2056439) (lf 1474695)) (node (node (lf 12685025445) (lf 1144052852273938522) (lf 12685025445) (lf 12685025445)) (node (lf 6107586627) (lf 7674728344649111994430) (lf 6107586627) (lf 6107586627)) (lf 141304359002337) (lf 123151745450012))) (node (node (node (lf 1384601) (lf 1008901980485795886) (lf 1384601) (lf 1384601)) (node (lf 103916399648939) (lf 7674638245168773726220) (lf 103916399648939) (lf 103916399648939)) (lf 1892579) (lf 3178833)) (node (node (lf 46731190509587) (lf 112162668904506) (lf 46731190509587) (lf 46731190509587)) (node (lf 127007486173379) (lf 1153029266679037972) (lf 127007486173379) (lf 127007486173379)) (lf 8389501005) (lf 3473791)) (node (node (lf 12013854883) (lf 126457662455886) (lf 12013854883) (lf 12013854883)) (node (lf 44535523106831) (lf 990888686185218086) (lf 44535523106831) (lf 44535523106831)) (lf 16980549813) (lf 139647037456468)) (node (node (lf 26941189349391) (lf 1022431474018287628) (lf 26941189349391) (lf 26941189349391)) (node (lf 118211661586583) (lf 936856480941473860) (lf 118211661586583) (lf 118211661586583)) (lf 3514795) (lf 15435874332)))) (node (node (node (node (lf 548883) (lf 1294420) (lf 548883) (lf 548883)) (node (lf 8781505959783715651750) (lf 124809334931478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159866572952) (lf 1153049061915164752) (lf 123159866572952) (lf 123159866572952)) (lf 3326229)) (node (node (lf 13758505101) (lf 1144016572014116922) (lf 13758505101) (lf 13758505101)) (node (lf 4228341807) (lf 675618015739559950) (lf 4228341807) (lf 4228341807)) (lf 128108608413863) (lf 3375457)) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (node (lf 14564270279) (lf 891795195900248086) (lf 14564270279) (lf 14564270279)) (lf 16040911023) (lf 117658348478550)) (node (node (lf 1035920284480454790) (lf 17046683732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 1153029268558086192) (lf 1712209) (lf 1712209)) (lf 1711436586065756268) (lf 1135033558861054054))) (node (node (node (lf 303109) (lf 963869287981432878) (lf 303109) (lf 303109)) (node (lf 12148170899) (lf 138003474792510) (lf 12148170899) (lf 12148170899)) (lf 69825498701915) (lf 3326245)) (node (node (lf 3288473613) (lf 1474644) (lf 3288473613) (lf 3288473613)) (node (lf 516157) (lf 882783598598979598) (lf 516157) (lf 516157)) (lf 893027) (lf 3539307)) (node (node (lf 10478020865789331144716) (lf 123158993305676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13893198019) (lf 1153018271965249562) (lf 13893198019) (lf 13893198019)) (lf 974947) (lf 95666572230702)) (node (node (lf 1400995) (lf 139652339056726) (lf 1400995) (lf 1400995)) (node (lf 123709085556937) (lf 882808887366418492) (lf 123709085556937) (lf 123709085556937)) (lf 14093884496544902529118) (lf 12482723868))) (node (node (node (lf 1188989885118201860) (lf 7896134300734210031662) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 319511) (lf 140752723837016) (lf 319511) (lf 319511)) (lf 141302345474257) (lf 3547567)) (node (node (lf 1812127763) (lf 1144037462735044704) (lf 1812127763) (lf 1812127763)) (node (lf 125907840311491) (lf 7674638249566820237332) (lf 125907840311491) (lf 125907840311491)) (lf 1958059) (lf 3219847)) (node (node (lf 15033680024) (lf 117661569302606) (lf 15033680024) (lf 15033680024)) (node (lf 130306155323533) (lf 1044956070164627482) (lf 130306155323533) (lf 130306155323533)) (lf 2056419) (lf 13690830853)) (node (node (lf 15906349233) (lf 138553498501216) (lf 15906349233) (lf 15906349233)) (node (lf 117661905731730) (lf 7969930293024530235454) (lf 117661905731730) (lf 117661905731730)) (lf 141304291885280) (lf 117653784674332))) (node (node (node (lf 1006739467) (lf 123156980039726) (lf 1006739467) (lf 1006739467)) (node (lf 9224227824150620029082) (lf 1153024868095590412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731139018789) (lf 3424597)) (node (node (lf 83572884127876) (lf 113262180548666) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486430125394151096454) (lf 936830092662407188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484301) (lf 95666437472284)) (node (node (lf 160535408844804) (lf 138552290541646) (lf 160535408844804) (lf 160535408844804)) (node (lf 100949364644900102929465414) (lf 8560136018197622521894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523800663) (lf 14362386518)) (node (node (lf 34637770711055) (lf 140754333827084) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108004270019068054) (lf 1153049061109858372) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211529) (lf 1144052852273938460)))) (node (node (node (node (lf 1335429) (lf 10604118106) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 1022435873004388378) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844703002650) (lf 1153049062452035672) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277079)) (node (node (lf 9961593089371192508422) (lf 13691682892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8523341871) (lf 1153011674090078222) (lf 8523341871) (lf 8523341871)) (lf 9076843046387410583718) (lf 3514795)) (node (node (lf 10404224881745549475850) (lf 1144016568390123578) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15638012101) (lf 1153035863883120662) (lf 15638012101) (lf 15638012101)) (lf 62129856913489) (lf 1294469)) (node (node (lf 11879653543) (lf 14362034262) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 990910677089189936) (lf 62128917192783) (lf 62128917192783)) (lf 14020088513050675347516) (lf 16912523388))) (node (node (node (lf 1351813) (lf 1135006073821823022) (lf 1351813) (lf 1351813)) (node (lf 103915996995749) (lf 1022435875957178438) (lf 103915996995749) (lf 103915996995749)) (lf 52232909938767) (lf 3522863)) (node (node (lf 1187983) (lf 1008923976355545174) (lf 1187983) (lf 1187983)) (node (lf 1597507) (lf 1153030365788028942) (lf 1597507) (lf 1597507)) (lf 909355) (lf 3441009)) (node (node (lf 12819095707) (lf 126457528238156) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 990896381961420826) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 112162266251271)) (node (node (lf 12550791339) (lf 15301640282) (lf 12550791339) (lf 12550791339)) (node (lf 941365585509941392) (lf 936852082894962748) (lf 941365585509941392) (lf 941365585509941392)) (lf 115457101795695841518534718) (lf 13690830876))) (node (node (node (lf 1646727) (lf 9298086850338686091310) (lf 1646727) (lf 1646727)) (node (lf 34638710399003) (lf 17181671523) (lf 34638710399003) (lf 34638710399003)) (lf 15101272273) (lf 3227975)) (node (node (lf 14161191059) (lf 1135033562015170662) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878448541828) (lf 990895282047123476) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1663147) (lf 3441021)) (node (node (lf 1335331) (lf 1026933971449757774) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 7010555471708161441828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859763) (lf 13825515598)) (node (node (lf 15906349197) (lf 139653278580836) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 990910678028714046) (lf 1761367) (lf 1761367)) (lf 3187075) (lf 125351037190172))) (node (node (node (lf 10403029131) (lf 126455514972206) (lf 10403029131) (lf 10403029131)) (node (lf 1548349) (lf 990900779068473356) (lf 1548349) (lf 1548349)) (lf 130307766132933) (lf 3211609)) (node (node (lf 118208171548823) (lf 12482936890) (lf 118208171548823) (lf 118208171548823)) (node (lf 1646665) (lf 140747421237268) (lf 1646665) (lf 1646665)) (lf 7584211047) (lf 102263507337244)) (node (node (lf 15369281699) (lf 14362001492) (lf 15369281699) (lf 15369281699)) (node (lf 114912858300559) (lf 1153025969352065062) (lf 114912858300559) (lf 114912858300559)) (lf 974935) (lf 737285)) (node (node (lf 91277957943850287122137102) (lf 124809334865934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1777753) (lf 1153035867104346182) (lf 1777753) (lf 1777753)) (lf 3326217) (lf 1035923582410866734)))) (node (node (node (node (lf 1335435) (lf 126454441312358) (lf 1335435) (lf 1335435)) (node (lf 11879702697) (lf 124809335046180) (lf 11879702697) (lf 11879702697)) (node (lf 139103322218701) (lf 140753058463838) (lf 139103322218701) (lf 139103322218701)) (lf 3244315)) (node (node (lf 113811198828687) (lf 113261777993806) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341871) (lf 990888684574605326) (lf 8523341871) (lf 8523341871)) (lf 62129454227529) (lf 3359079)) (node (node (lf 86871821664394) (lf 113263388508236) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663051) (lf 140747555454998) (lf 1663051) (lf 1663051)) (lf 13577312605488510992432) (lf 139648581034110)) (node (node (lf 15637815465) (lf 9371954913417183887446) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418129) (lf 140749300285488) (lf 62127843418129) (lf 62127843418129)) (lf 141304224653501) (lf 1144052852743716988))) (node (node (node (lf 319495) (lf 837765194242801710) (lf 319495) (lf 319495)) (node (lf 846776247694688404) (lf 140752723689542) (lf 846776247694688404) (lf 846776247694688404)) (lf 12913288357932668993614) (lf 3473723)) (node (node (lf 11879456909) (lf 1135024765922148438) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 1153040261392826382) (lf 13624729795) (lf 13624729795)) (lf 1958125) (lf 3391859)) (node (node (lf 87421577519247) (lf 963883575726997582) (lf 87421577519247) (lf 87421577519247)) (node (lf 12249124496039062568972) (lf 990900780007997466) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056437) (lf 117659824472071)) (node (node (lf 12685025451) (lf 138546787516506) (lf 12685025451) (lf 12685025451)) (node (lf 1728595) (lf 1153040264479834172) (lf 1728595) (lf 1728595)) (lf 9445881521099734106302) (lf 1008919572671741980))) (node (node (node (lf 1646725) (lf 11677630510) (lf 1646725) (lf 1646725)) (node (lf 94905178124558541550600218) (lf 140753059471464) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1859683) (lf 3457357)) (node (node (lf 12013756563) (lf 16912908412) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 7969849205141493235732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389533805) (lf 3359103)) (node (node (lf 11208532131) (lf 1144027563506221134) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898083468) (lf 120957285679140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566565) (lf 8926396500)) (node (node (lf 1062952877965000844) (lf 16912449648) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 52232641372183) (lf 140750239809598) (lf 52232641372183) (lf 52232641372183)) (lf 3260675) (lf 15033171996))) (node (node (node (lf 11476885643) (lf 139649654702126) (lf 11476885643) (lf 11476885643)) (node (lf 8389107741) (lf 120955675066380) (lf 8389107741) (lf 8389107741)) (lf 8707908163813707907236) (lf 3359067)) (node (node (lf 963857191877664902) (lf 963872582355566650) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 7047028807) (lf 1153012774138593302) (lf 7047028807) (lf 7047028807)) (lf 8523735143) (lf 229381)) (node (node (lf 1368103) (lf 139646433181780) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 1153040263003439142) (lf 113813078204559) (lf 113813078204559)) (lf 1024123) (lf 15033475168)) (node (node (lf 105015240155303) (lf 1022425976996937748) (lf 105015240155303) (lf 105015240155303)) (node (lf 1549287205854937160) (lf 140752253927494) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3211535) (lf 927843788423544890))))) (node (node (node (node (node (lf 548871) (lf 113260301779022) (lf 548871) (lf 548871)) (node (lf 105015105872015) (lf 140752723279892) (lf 105015105872015) (lf 105015105872015)) (node (lf 123159866687640) (lf 120960238469200) (lf 123159866687640) (lf 123159866687640)) (lf 3195157)) (node (node (lf 81000833945388945089052676) (lf 102266661896250) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 138551150198964) (lf 666610816484802574) (lf 138551150198964) (lf 138551150198964)) (lf 108203214782563847118798886) (lf 3539291)) (node (node (lf 14563877013) (lf 102262098313274) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 990896381692985366) (lf 7047159881) (lf 7047159881)) (lf 7449731119) (lf 95668115193861)) (node (node (lf 127005338443943) (lf 917588) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071971074416656526) (lf 990896383437815856) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2089211) (lf 1135032459349426276))) (node (node (node (lf 7158066364012550996100) (lf 918833291707645998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959840787) (lf 140754334220348) (lf 3959840787) (lf 3959840787)) (lf 138553499295948) (lf 3522845)) (node (node (lf 1140973581) (lf 12080332884) (lf 1140973581) (lf 1140973581)) (node (lf 139650796044462) (lf 1153025967741452302) (lf 139650796044462) (lf 139650796044462)) (lf 128108541313192) (lf 3359083)) (node (node (lf 33537050976269) (lf 9371909871923351961676) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893214411) (lf 1153012774407028762) (lf 13893214411) (lf 13893214411)) (lf 958563) (lf 963865986829303854)) (node (node (lf 3959775267) (lf 1135024762163953750) (lf 3959775267) (lf 3959775267)) (node (lf 123709085573325) (lf 8560145037491505184828) (lf 123709085573325) (lf 123709085573325)) (lf 9445872513899808129212) (lf 1474588))) (node (node (node (lf 1630343) (lf 918829987535618094) (lf 1630343) (lf 1630343)) (node (lf 1098981675319459988) (lf 140752723771472) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 193520556818512) (lf 3408193)) (node (node (lf 1204243) (lf 138550545711194) (lf 1204243) (lf 1204243)) (node (lf 55531042086981) (lf 990874391325884436) (lf 55531042086981) (lf 55531042086981)) (lf 1958115) (lf 3252619)) (node (node (lf 15100797073) (lf 8412679181188222074958) (lf 15100797073) (lf 15100797073)) (node (lf 130306155323589) (lf 990910675612794906) (lf 130306155323589) (lf 130306155323589)) (lf 2023651) (lf 12482723845)) (node (node (lf 11879620749) (lf 125359358771296) (lf 11879620749) (lf 11879620749)) (node (lf 6107586579) (lf 990899682912272446) (lf 6107586579) (lf 6107586579)) (lf 141304291885280) (lf 125351037141020))) (node (node (node (lf 1646745) (lf 11677679662) (lf 1646745) (lf 1646745)) (node (lf 103916399648923) (lf 990888684440387596) (lf 103916399648923) (lf 103916399648923)) (lf 1859779) (lf 3244369)) (node (node (lf 1243008891726479364) (lf 7896134307331279798330) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 127008023044291) (lf 990900779605344276) (lf 127008023044291) (lf 127008023044291)) (lf 16980484325) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 9298194954321929224270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 52232238784527) (lf 8560081975002093977638) (lf 52232238784527) (lf 52232238784527)) (lf 16443547829) (lf 1035945571099918422)) (node (node (lf 34637904994343) (lf 1022435872064864268) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804116066455) (lf 120959433162820) (lf 135804116066455) (lf 135804116066455)) (lf 3547567) (lf 917532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658348109910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 124804636852246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232909905947) (lf 120960775340120) (lf 52232909905947) (lf 52232909905947)) (lf 3162391)) (node (node (lf 918813498284261508) (lf 963882482523619404) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523341883) (lf 1153003977508569102) (lf 8523341883) (lf 8523341883)) (lf 135805189808295) (lf 3408225)) (node (node (lf 50029725442067) (lf 125356808634426) (lf 50029725442067) (lf 50029725442067)) (node (lf 15638012103) (lf 1153030366324899862) (lf 15638012103) (lf 15638012103)) (lf 17114718415) (lf 10604306522)) (node (node (lf 1035923583082487942) (lf 1008923970718351446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412365) (lf 1153030368069730352) (lf 53331750412365) (lf 53331750412365)) (lf 14020088513050675347516) (lf 138547391594608))) (node (node (node (lf 565253) (lf 98967724179502) (lf 565253) (lf 565253)) (node (lf 12550824099) (lf 124809335308356) (lf 12550824099) (lf 12550824099)) (lf 53332690001999) (lf 3408175)) (node (node (lf 5435957261) (lf 138550545711188) (lf 5435957261) (lf 5435957261)) (node (lf 516145) (lf 1153029266276384782) (lf 516145) (lf 516145)) (lf 893003) (lf 3285391)) (node (node (lf 1279055281468375052) (lf 1026932872743518284) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13893197963) (lf 7674692296060883664922) (lf 13893197963) (lf 13893197963)) (lf 974931) (lf 1135002771930857477)) (node (node (lf 1532075) (lf 9372081014206750490710) (lf 1532075) (lf 1532075)) (node (lf 123709085556881) (lf 1153029269363392572) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544902529086) (lf 1144016568389681180))) (node (node (node (lf 1187975) (lf 927837186790375470) (lf 1187975) (lf 1187975)) (node (lf 4228276263) (lf 15235514462) (lf 4228276263) (lf 4228276263)) (lf 15101305041) (lf 3227973)) (node (node (lf 10134659219) (lf 125356406079588) (lf 10134659219) (lf 10134659219)) (node (lf 918844288368394372) (lf 990888684977258516) (lf 918844288368394372) (lf 918844288368394372)) (lf 1859787) (lf 3375485)) (node (node (lf 15033680016) (lf 9298122896727891165262) (lf 15033680016) (lf 15033680016)) (node (lf 121509793800333) (lf 140752253567002) (lf 121509793800333) (lf 121509793800333)) (lf 2056403) (lf 13691297868)) (node (node (lf 12684927117) (lf 139653010145376) (lf 12684927117) (lf 12684927117)) (node (lf 48933972254741) (lf 990906279982137406) (lf 48933972254741) (lf 48933972254741)) (lf 17249059040) (lf 14362001436))) (node (node (node (lf 1812045835) (lf 9371954891426951331886) (lf 1812045835) (lf 1812045835)) (node (lf 9224227824150619963546) (lf 990896381021896716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076773038304280644) (lf 3490133)) (node (node (lf 98966046916740) (lf 9298086856935755857978) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 990910675210141716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2072813) (lf 12080685084)) (node (node (lf 11342749859) (lf 139651802185806) (lf 11342749859) (lf 11342749859)) (node (lf 100949364644900102929465358) (lf 1153024869840420902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1040503) (lf 14362001415)) (node (node (lf 91276186993368266130636814) (lf 1022398488803180558) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076770979996205891734) (lf 7969930297422576746566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913) (lf 927837191353778222)))) (node (node (node (node (lf 1138823) (lf 1294426) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 124809334964250) (lf 1450033) (lf 1450033)) (node (lf 12765696389844702937114) (lf 127558113624158) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293463)) (node (node (lf 81605370723237347941498886) (lf 1144026467618766924) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228341807) (lf 990883187016384526) (lf 4228341807) (lf 4228341807)) (lf 9076870067985174806694) (lf 3375461)) (node (node (lf 10404368996933625331722) (lf 138550948364346) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14564335817) (lf 1153040261929697302) (lf 14564335817) (lf 14564335817)) (lf 62129722695761) (lf 1294471)) (node (node (lf 15637749927) (lf 1135024762163773526) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 1153040263674527792) (lf 62127843434513) (lf 62127843434513)) (lf 141304224719069) (lf 17046683653))) (node (node (node (lf 1613957) (lf 1144013273076580398) (lf 1613957) (lf 1613957)) (node (lf 103915996995733) (lf 124809335324742) (lf 103915996995733) (lf 103915996995733)) (lf 69825364451415) (lf 3359035)) (node (node (lf 11879456911) (lf 1035945574119817302) (lf 11879456911) (lf 11879456911)) (node (lf 4765294659) (lf 990906276760911886) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3457393)) (node (node (lf 10671546511) (lf 13691125836) (lf 10671546511) (lf 10671546511)) (node (lf 12249124497688531386436) (lf 1153025968546758682) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 679987) (lf 12080283653)) (node (node (lf 12550758563) (lf 1144039658134208602) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322190992) (lf 1153035866433257532) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 141304358953151) (lf 1144026463994478620))) (node (node (node (lf 1187973) (lf 9371873826633658515502) (lf 1187973) (lf 1187973)) (node (lf 33539064422427) (lf 17181728988) (lf 33539064422427) (lf 33539064422427)) (lf 17248821465) (lf 3260743)) (node (node (lf 10403111059) (lf 1144040761269928038) (lf 10403111059) (lf 10403111059)) (node (lf 1630279) (lf 846758100114833428) (lf 1630279) (lf 1630279)) (lf 9224444023323630321834) (lf 3473789)) (node (node (lf 2617548835) (lf 113257214591054) (lf 2617548835) (lf 2617548835)) (node (lf 8707800064226900869260) (lf 1153024869706203172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1728691) (lf 13825531982)) (node (node (lf 846773498378748044) (lf 15435956326) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 52232775721031) (lf 1153040264614051902) (lf 52232775721031) (lf 52232775721031)) (lf 3195139) (lf 7516930076))) (node (node (node (lf 11476770955) (lf 9298194936729743179822) (lf 11476770955) (lf 11476770955)) (node (lf 4094124061) (lf 990906276626694156) (lf 4094124061) (lf 4094124061)) (lf 128108474179749) (lf 3227993)) (node (node (lf 118208171532435) (lf 1144016568389894202) (lf 118208171532435) (lf 118208171532435)) (node (lf 4899528773) (lf 990876590483390486) (lf 4899528773) (lf 4899528773)) (lf 8523751535) (lf 112155286536197)) (node (node (lf 12148088997) (lf 126450683035732) (lf 12148088997) (lf 12148088997)) (node (lf 131405666967751) (lf 891803991993270310) (lf 131405666967751) (lf 131405666967751)) (lf 17114783975) (lf 1106010)) (node (node (lf 91277957943849737030778894) (lf 124804099981326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348821) (lf 972886377472131142) (lf 53332287348821) (lf 53332287348821)) (lf 3195149) (lf 95668115734574)))) (node (node (node (node (lf 1597579) (lf 1294448) (lf 1597579) (lf 1597579)) (node (lf 11879702673) (lf 140752723427366) (lf 11879702673) (lf 11879702673)) (lf 15034196172) (lf 3277083)) (node (node (lf 6420178585566483398790) (lf 13825900622) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015911243935) (lf 1153018271159943182) (lf 105015911243935) (lf 105015911243935)) (lf 128108608659625) (lf 3408231)) (node (node (lf 102264984453258) (lf 9371873843126332932172) (lf 102264984453258) (lf 102264984453258)) (node (lf 5302231115) (lf 1153049058022850582) (lf 5302231115) (lf 5302231115)) (lf 111225344864161882050265136) (lf 98967724531758)) (node (node (lf 1400875) (lf 125358687682646) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 7674701321951836094524) (lf 62128917192777) (lf 62128917192777)) (lf 141304224522429) (lf 102265185058844))) (node (node (node (lf 581639) (lf 8412553062806469427246) (lf 581639) (lf 581639)) (node (lf 1098981675319574692) (lf 1022435876628267088) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1843297) (lf 3506491)) (node (node (lf 14026940557) (lf 1144031965176905814) (lf 14026940557) (lf 14026940557)) (node (lf 14161600707) (lf 120955809284110) (lf 14161600707) (lf 14161600707)) (lf 1941731) (lf 3424627)) (node (node (lf 105014032031887) (lf 13825114190) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912724082829) (lf 891797394923503642) (lf 114912724082829) (lf 114912724082829)) (lf 2007267) (lf 1474565)) (node (node (lf 12684976293) (lf 139646433362010) (lf 12684976293) (lf 12684976293)) (node (lf 5839167571) (lf 140752253845564) (lf 5839167571) (lf 5839167571)) (lf 1153061709118619838) (lf 113257214492700))) (node (node (node (lf 1253521) (lf 963865983809404974) (lf 1253521) (lf 1253521)) (node (lf 94905178115550791936065562) (lf 990869992742436876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 827491) (lf 3490125)) (node (node (lf 14161240211) (lf 17047126142) (lf 14161240211) (lf 14161240211)) (node (lf 118211393167559) (lf 990896381558767636) (lf 118211393167559) (lf 118211393167559)) (lf 7584194637) (lf 3383707)) (node (node (lf 11476967587) (lf 123159127523406) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 140752253648932) (lf 1695823) (lf 1695823)) (lf 8389566549) (lf 688133)) (node (node (lf 1062952877562298508) (lf 17046683760) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 103367511432038939215151174) (lf 1153049060707205182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479) (lf 1144037459110920220))) (node (node (node (lf 13624369291) (lf 927843789899939898) (lf 13624369291) (lf 13624369291)) (node (lf 12685107381) (lf 1044956069225103372) (lf 12685107381) (lf 12685107381)) (lf 9003074083391570215076) (lf 3391835)) (node (node (lf 10268893333) (lf 117660227125306) (lf 10268893333) (lf 10268893333)) (node (lf 5436416069) (lf 1153018271696814102) (lf 5436416069) (lf 5436416069)) (lf 7449927759) (lf 229383)) (node (node (lf 3154436131) (lf 15033172052) (lf 3154436131) (lf 3154436131)) (node (lf 131405532684431) (lf 140752253665318) (lf 131405532684431) (lf 131405532684431)) (lf 1040507) (lf 15033491552)) (node (node (lf 97318524477583) (lf 1022431474555158548) (lf 97318524477583) (lf 97318524477583)) (node (lf 1549291054346977352) (lf 140750776680518) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3244303) (lf 12483543098))))) (node (node (node (node (node (lf 155659) (lf 13825720398) (lf 155659) (lf 155659)) (node (lf 131404458746023) (lf 1022425977131155478) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311374549144) (lf 140752254009424) (lf 119311374549144) (lf 119311374549144)) (lf 3227925)) (node (node (lf 9887797105876965343236) (lf 12483723322) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564735) (lf 1153002877996924942) (lf 1564735) (lf 1564735)) (lf 108203214782563297027211302) (lf 3244383)) (node (node (lf 1777817) (lf 12482986042) (lf 1777817) (lf 1777817)) (node (lf 13490512069) (lf 1153025968278323222) (lf 13490512069) (lf 13490512069)) (lf 17114718439) (lf 113260301967438)) (node (node (lf 127005338427555) (lf 139646433362004) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071971074416623758) (lf 855780692532379696) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2056379) (lf 126452897808486))) (node (node (node (lf 106501) (lf 927840490962403374) (lf 106501) (lf 106501)) (node (lf 12550840499) (lf 120959030550590) (lf 12550840499) (lf 12550840499)) (lf 53332690034775) (lf 3195173)) (node (node (lf 3288473615) (lf 126455917625428) (lf 3288473615) (lf 3288473615)) (node (lf 139650796044446) (lf 7305793436785970806798) (lf 139650796044446) (lf 139650796044446)) (lf 128108407095464) (lf 3391851)) (node (node (lf 1279055281468424212) (lf 13690945612) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 13758980291) (lf 7674638252865355120666) (lf 13758980291) (lf 13758980291)) (lf 958547) (lf 95666437832750)) (node (node (lf 3959775243) (lf 1144031961552912470) (lf 3959775243) (lf 3959775243)) (node (lf 123709085573321) (lf 1153025970828460092) (lf 123709085573321) (lf 123709085573321)) (lf 9335178535360133824700) (lf 927843783054671900))) (node (node (node (lf 598023) (lf 112161863598126) (lf 598023) (lf 598023)) (node (lf 516135) (lf 124809335472216) (lf 516135) (lf 516135)) (lf 141302345474265) (lf 3473729)) (node (node (lf 1543675923) (lf 139650057355354) (lf 1543675923) (lf 1543675923)) (node (lf 97926090784102505085681668) (lf 990876590349172756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056431) (lf 3449251)) (node (node (lf 10604445840) (lf 8486466157483194499150) (lf 10604445840) (lf 10604445840)) (node (lf 114912724033677) (lf 1153040262198132762) (lf 114912724033677) (lf 114912724033677)) (lf 2023635) (lf 12483338298)) (node (node (lf 15906250917) (lf 126458870415456) (lf 15906250917) (lf 15906250917)) (node (lf 14430134467) (lf 1153029269497610302) (lf 14430134467) (lf 14430134467)) (lf 17249059068) (lf 688156))) (node (node (node (lf 1646761) (lf 1135002771931217966) (lf 1646761) (lf 1646761)) (node (lf 105015911276699) (lf 1153018271025725452) (lf 105015911276699) (lf 105015911276699)) (lf 1859747) (lf 3260753)) (node (node (lf 10182981046450943836164) (lf 927843783860142138) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 127008023109831) (lf 891794096388620308) (lf 127008023109831) (lf 127008023109831)) (lf 15906676941) (lf 3539327)) (node (node (lf 1351717) (lf 13825343566) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 1153018272770555942) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 117656804786262)) (node (node (lf 26941189316623) (lf 124809334849548) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108004270019068102) (lf 140752253911108) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3383707) (lf 16912449564)))) (node (node (node (node (lf 1138821) (lf 117658348290134) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 1022425977399590938) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232909840411) (lf 140752254074968) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 1171471) (lf 112162266366028) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 990876589946519566) (lf 516143) (lf 516143)) (lf 9076870068535266394310) (lf 3473761)) (node (node (lf 50029725442059) (lf 126456320278586) (lf 50029725442059) (lf 50029725442059)) (node (lf 14027399365) (lf 990906277297782806) (lf 14027399365) (lf 14027399365)) (lf 17114718383) (lf 126454441500774)) (node (node (lf 1035923583015338118) (lf 1026938369496268886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 990906279042613296) (lf 62127843434573) (lf 62127843434573)) (lf 1711436586065756220) (lf 139647037456496))) (node (node (node (lf 1155205) (lf 98967724359726) (lf 1155205) (lf 1155205)) (node (lf 12550824083) (lf 140752723673156) (lf 12550824083) (lf 12550824083)) (lf 69825498701911) (lf 3440943)) (node (node (lf 5436219409) (lf 139650057355348) (lf 5436219409) (lf 5436219409)) (node (lf 499761) (lf 7969885230639977381902) (lf 499761) (lf 499761)) (lf 892971) (lf 3375473)) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 927853687049044106) (lf 1153024869035114522) (lf 927853687049044106) (lf 927853687049044106)) (lf 974899) (lf 1135002772535476270)) (node (node (lf 1400971) (lf 15033172058) (lf 1400971) (lf 1400971)) (node (lf 1008921229322191048) (lf 1153030368875036732) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 14093884496544902398014) (lf 927853678659469340))) (node (node (node (lf 1253511) (lf 8265069182209072152622) (lf 1253511) (lf 1253511)) (node (lf 4228177943) (lf 16846127198) (lf 4228177943) (lf 4228177943)) (lf 17248821469) (lf 3260741)) (node (node (lf 10403094675) (lf 15302295652) (lf 10403094675) (lf 10403094675)) (node (lf 8412634141899923931268) (lf 1153018271562596372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859755) (lf 3391869)) (node (node (lf 123155906756752) (lf 9371909873022863589454) (lf 123155906756752) (lf 123155906756752)) (node (lf 130306960629901) (lf 140747823890458) (lf 130306960629901) (lf 130306960629901)) (lf 2056371) (lf 963883579015348302)) (node (node (lf 15906349221) (lf 15301738596) (lf 15906349221) (lf 15906349221)) (node (lf 12544308436063486623812) (lf 936853182406590526) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249042656) (lf 1144031961552699420))) (node (node (node (lf 1812062219) (lf 125356003328046) (lf 1812062219) (lf 1812062219)) (node (lf 9224218816401005428890) (lf 1153025967607234572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 107598678076773038304280612) (lf 3424599)) (node (node (lf 98966248267908) (lf 963872580610719802) (lf 98966248267908) (lf 98966248267908)) (node (lf 8486466157489772093574) (lf 120956211937300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941709) (lf 12079824903)) (node (node (lf 125905424130211) (lf 9372081009808703979598) (lf 125905424130211) (lf 125905424130211)) (node (lf 100949364644899552838074382) (lf 990896382766727206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986798679) (lf 1144031962157006934)) (node (node (lf 91277957943850287122169894) (lf 1022399588314824718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108004270018969750) (lf 990906280519008326) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3260681) (lf 963865988372807726)))) (node (node (node (node (lf 1204359) (lf 15033679968) (lf 1204359) (lf 1204359)) (node (lf 7583703087) (lf 138003474497562) (lf 7583703087) (lf 7583703087)) (node (lf 12765696388194831515674) (lf 17181671518) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326231)) (node (node (lf 9961593105863934074886) (lf 113261777944654) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8523341883) (lf 1153012773601722382) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3457381)) (node (node (lf 102815008776339) (lf 139650460008506) (lf 102815008776339) (lf 102815008776339)) (node (lf 15638077641) (lf 120956346155030) (lf 15638077641) (lf 15638077641)) (lf 62129454063665) (lf 138549069406332)) (node (node (lf 11879653541) (lf 1144031961552732246) (lf 11879653541) (lf 11879653541)) (node (lf 62127843418185) (lf 120958090985520) (lf 62127843418185) (lf 62127843418185)) (lf 141304224719037) (lf 17046741118))) (node (node (node (lf 122887) (lf 7600896323561772761134) (lf 122887) (lf 122887)) (node (lf 103915996881045) (lf 124807858077766) (lf 103915996881045) (lf 103915996881045)) (lf 69825364451407) (lf 3391803)) (node (node (lf 14026940559) (lf 117659824685142) (lf 14026940559) (lf 14026940559)) (node (lf 13356277955) (lf 1153035863346249742) (lf 13356277955) (lf 13356277955)) (lf 614443) (lf 3482023)) (node (node (lf 12819095703) (lf 138552156323916) (lf 12819095703) (lf 12819095703)) (node (lf 100344827885064449117683724) (lf 990899680496353306) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 111830139851395718072385586) (lf 12080283655)) (node (node (lf 12550758539) (lf 15435874394) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229322158224) (lf 990910677894496316) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141304358887615) (lf 963883575726948380))) (node (node (node (lf 1253509) (lf 963865983540953134) (lf 1253509) (lf 1253509)) (node (lf 94905178124558541550665770) (lf 17181925596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 17248821457) (lf 3342663)) (node (node (lf 12013723795) (lf 1474672) (lf 12013723795) (lf 12013723795)) (node (lf 47834057990211) (lf 1153024868632461332) (lf 47834057990211) (lf 47834057990211)) (lf 1941613) (lf 3506557)) (node (node (lf 2885984291) (lf 13825163342) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 990896382632509476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9224480056518695862450) (lf 1144027564110495822)) (node (node (lf 1062952877965000868) (lf 138553901154406) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232775720983) (lf 120959030509630) (lf 52232775720983) (lf 52232775720983)) (lf 3219847) (lf 737308))) (node (node (node (lf 13624254603) (lf 11677859886) (lf 13624254603) (lf 13624254603)) (node (lf 8389107771) (lf 1153035863212032012) (lf 8389107771) (lf 8389107771)) (lf 9003074085041039229124) (lf 3277145)) (node (node (lf 711652314142883974) (lf 963872580879171642) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5436416071) (lf 1153006177068728342) (lf 5436416071) (lf 5436416071)) (lf 7584211023) (lf 112155286536199)) (node (node (lf 15369412773) (lf 737364) (lf 15369412773) (lf 15369412773)) (node (lf 114912858267791) (lf 990906278371524646) (lf 114912858267791) (lf 114912858267791)) (lf 17114783959) (lf 139646433181701)) (node (node (lf 105015240155307) (lf 140752723230734) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287348809) (lf 1153040265150922822) (lf 53332287348809) (lf 53332287348809)) (lf 3244301) (lf 11678236718)))) (node (node (node (node (lf 1335443) (lf 16912728188) (lf 1335443) (lf 1335443)) (node (lf 97318457376912) (lf 140752723509296) (lf 97318457376912) (lf 97318457376912)) (lf 16913268957) (lf 3375389)) (node (node (lf 7600770206283894702214) (lf 1135020367875637326) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200551866543) (lf 1153024868229808142) (lf 140200551866543) (lf 140200551866543)) (lf 128108541542600) (lf 3424615)) (node (node (lf 15944730714125) (lf 13690896460) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107537483) (lf 990882088310046746) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510795824) (lf 837765197128482862)) (node (node (lf 3154468899) (lf 9371972927815693402198) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192721) (lf 7969849227131725791292) (lf 62128917192721) (lf 62128917192721)) (lf 139104127525053) (lf 1294364))) (node (node (node (lf 1171591) (lf 837765195719196718) (lf 1171591) (lf 1171591)) (node (lf 1098981675319574676) (lf 124809335406672) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 53332690018385) (lf 3522875)) (node (node (lf 1450129) (lf 123157382692954) (lf 1450129) (lf 1450129)) (node (lf 14161633475) (lf 140752253468686) (lf 14161633475) (lf 14161633475)) (lf 2056429) (lf 3473779)) (node (node (lf 105014031999119) (lf 1144027563506171982) (lf 105014031999119) (lf 105014031999119)) (node (lf 112713566560397) (lf 990906277566218266) (lf 112713566560397) (lf 112713566560397)) (lf 2007251) (lf 1474693)) (node (node (lf 11476967565) (lf 16912449626) (lf 11476967565) (lf 11476967565)) (node (lf 6107603027) (lf 140750105591868) (lf 6107603027) (lf 6107603027)) (lf 1153061709118554302) (lf 13825064988))) (node (node (node (lf 1384593) (lf 117659421818926) (lf 1384593) (lf 1384593)) (node (lf 94905178124557991190806554) (lf 990874390789013516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 843875) (lf 3457359)) (node (node (lf 7748434236364146507923) (lf 1144052855897833596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023060679) (lf 1153025968144105492) (lf 127008023060679) (lf 127008023060679)) (lf 8389501029) (lf 3408255)) (node (node (lf 12013838499) (lf 9371954909019137376334) (lf 12013838499) (lf 12013838499)) (node (lf 44535523139599) (lf 140748494979108) (lf 44535523139599) (lf 44535523139599)) (lf 7852564565) (lf 1089620)) (node (node (lf 1062952877964951692) (lf 139654889193596) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 103367511432038389123694614) (lf 7674737355146901635140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3449251) (lf 15301640220))) (node (node (node (lf 7453250302387237781643) (lf 102266661666874) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 139100906021045) (lf 140752253452300) (lf 139100906021045) (lf 139100906021045)) (lf 1892455) (lf 3440987)) (node (node (lf 1253527) (lf 9298122885732774887482) (lf 1253527) (lf 1253527)) (node (lf 5973286981) (lf 846759199626461206) (lf 5973286981) (lf 5973286981)) (lf 7449927727) (lf 1105948)) (node (node (lf 6912598055) (lf 15301640276) (lf 6912598055) (lf 6912598055)) (node (lf 1071971074416656582) (lf 140748629196838) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1007707) (lf 15301640197)) (node (node (lf 131404458762415) (lf 1022435872601735188) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709622509769) (lf 990910679236673616) (lf 123709622509769) (lf 123709622509769)) (lf 3260687) (lf 1135009371282964538))))) (node (node (node (node (node (lf 548875) (lf 1144027565653999694) (lf 548875) (lf 548875)) (node (lf 7010555477762724118670) (lf 1022435872735952918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1008925627905540248) (lf 140751447769168) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277077)) (node (node (lf 13758472331) (lf 1135009372759359546) (lf 13758472331) (lf 13758472331)) (node (lf 516155) (lf 7305586271203111387150) (lf 516155) (lf 516155)) (lf 131407277777095) (lf 3318163)) (node (node (lf 1269787) (lf 1135009369000984634) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 7674737329858134196246) (lf 14027399367) (lf 14027399367)) (lf 16040911055) (lf 10604306516)) (node (node (lf 783718705347707014) (lf 16912449620) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071970524325265550) (lf 1153025970023153712) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2072701) (lf 15435874309))) (node (node (node (lf 172037) (lf 98967724130350) (lf 172037) (lf 172037)) (node (lf 12148170915) (lf 124809335259198) (lf 12148170915) (lf 12148170915)) (lf 53332690034767) (lf 3309861)) (node (node (lf 5435957263) (lf 12080513108) (lf 5435957263) (lf 5435957263)) (node (lf 139650795946142) (lf 7674728318260832927758) (lf 139650795946142) (lf 139650795946142)) (lf 909421) (lf 3457387)) (node (node (lf 1279055281468424204) (lf 1144026463994593356) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 13758980235) (lf 990888685379911706) (lf 13758980235) (lf 13758980235)) (lf 958515) (lf 1026916381478387758)) (node (node (lf 1433771) (lf 138552827412566) (lf 1433771) (lf 1433771)) (node (lf 123709085573265) (lf 990899682778054716) (lf 123709085573265) (lf 123709085573265)) (lf 2089087) (lf 102262098051100))) (node (node (node (lf 598033) (lf 927837186387722286) (lf 598033) (lf 598033)) (node (lf 516119) (lf 124809066037336) (lf 516119) (lf 516119)) (lf 15101305049) (lf 3522881)) (node (node (lf 1812111379) (lf 15033860192) (lf 1812111379) (lf 1812111379)) (node (lf 97926681115941660810297348) (lf 1153006176934510612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958091) (lf 3187075)) (node (node (lf 123155906756752) (lf 963883577471844430) (lf 123155906756752) (lf 123155906756752)) (node (lf 121510062301325) (lf 120956614590490) (lf 121510062301325) (lf 121510062301325)) (lf 2023603) (lf 12482723847)) (node (node (lf 12685025421) (lf 15033303136) (lf 12685025421) (lf 12685025421)) (node (lf 14430134419) (lf 891817186132803646) (lf 14430134419) (lf 14430134419)) (lf 141304291885280) (lf 139646433132572))) (node (node (node (lf 7379454317793767374980) (lf 1144009971320176686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9224227824150620029098) (lf 7674692288364302270476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876069) (lf 3342673)) (node (node (lf 1243039678052057092) (lf 927843785336537146) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7896134315035445444742) (lf 990906277163565076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941733) (lf 1089543)) (node (node (lf 160531180961796) (lf 1135020364117442638) (lf 160531180961796) (lf 160531180961796)) (node (lf 52232104501263) (lf 846767995719483430) (lf 52232104501263) (lf 52232104501263)) (lf 8523800679) (lf 14362001413)) (node (node (lf 34637904994319) (lf 124803965763596) (lf 34637904994319) (lf 34637904994319)) (node (lf 972895731106496662) (lf 140750642462788) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178761) (lf 17046683676)))) (node (node (node (node (lf 1204357) (lf 14362591318) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 1022431474957811738) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12765696389844703002698) (lf 140751984640088) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227927)) (node (node (lf 9961448974183116652550) (lf 112162266546252) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1040447) (lf 1153006176531857422) (lf 1040447) (lf 1040447)) (lf 9076870068535266394278) (lf 3490145)) (node (node (lf 50031738724379) (lf 12483166266) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564270277) (lf 936831192174034966) (lf 14564270277) (lf 14564270277)) (lf 16040714415) (lf 10604306544)) (node (node (lf 11342766245) (lf 117655261102166) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434569) (lf 1153035865627951152) (lf 62127843434569) (lf 62127843434569)) (lf 1711436586065690684) (lf 16912449541))) (node (node (node (lf 1220741) (lf 12081020974) (lf 1220741) (lf 1220741)) (node (lf 837768498751226002) (lf 1022431477910601798) (lf 837768498751226002) (lf 837768498751226002)) (lf 69825498701903) (lf 3457327)) (node (node (lf 9731956877) (lf 117659824504918) (lf 9731956877) (lf 9731956877)) (node (lf 175926021685296) (lf 990900779202691086) (lf 175926021685296) (lf 175926021685296)) (lf 909387) (lf 3408241)) (node (node (lf 10671579279) (lf 1035940071998275660) (lf 10671579279) (lf 10671579279)) (node (lf 1679437) (lf 7969849208440028119066) (lf 1679437) (lf 1679437)) (lf 811091) (lf 112162266251269)) (node (node (lf 11745452195) (lf 1144037459110920282) (lf 11745452195) (lf 11745452195)) (node (lf 8265082710607389065360) (lf 7969930291925018607676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 14093884496544365527102) (lf 112156226453532))) (node (node (node (lf 1384583) (lf 113261375242286) (lf 1384583) (lf 1384583)) (node (lf 1531963) (lf 127558584336488) (lf 1531963) (lf 1531963)) (lf 141302345441489) (lf 3211591)) (node (node (lf 12013707411) (lf 15436513382) (lf 12013707411) (lf 12013707411)) (node (lf 1026930679425286276) (lf 7674692292762348781588) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056395) (lf 3416479)) (node (node (lf 15033630864) (lf 1008919572671840334) (lf 15033630864) (lf 15033630864)) (node (lf 8707854109071898132676) (lf 1153049058291286042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859795) (lf 113258758275150)) (node (node (lf 15906152589) (lf 138553766936676) (lf 15906152589) (lf 15906152589)) (node (lf 12544308434414017740820) (lf 1153035866567475262) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162371) (lf 123151745499164))) (node (node (node (lf 9597722763) (lf 1035923579323858990) (lf 9597722763) (lf 9597722763)) (node (lf 9224227823600260169882) (lf 990899679556829196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 107598678076771388835266596) (lf 3178841)) (node (node (lf 1252047976952643590) (lf 102262098264122) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8486466157489704943750) (lf 140752253517844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 12080701468)) (node (node (lf 12148056227) (lf 117653784674388) (lf 12148056227) (lf 12148056227)) (node (lf 114912858300615) (lf 855775194974240806) (lf 114912858300615) (lf 114912858300615)) (lf 974951) (lf 9060614234)) (node (node (lf 91277957943850287122169870) (lf 1022435872199081998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108003719927611542) (lf 936857580453101638) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449) (lf 95668115554350)))) (node (node (node (node (lf 1204363) (lf 15302115428) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 124804905287706) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825607806998102042) (lf 140753059414120) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162395)) (node (node (lf 113810124955787) (lf 963883582035247182) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216705583) (lf 7010555459613533536270) (lf 69823216705583) (lf 69823216705583)) (lf 62129454243941) (lf 3506533)) (node (node (lf 102815008776331) (lf 9372080998813587701818) (lf 102815008776331) (lf 102815008776331)) (node (lf 15638143177) (lf 140752253534230) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510992464) (lf 139648581017726)) (node (node (lf 15637749925) (lf 123159664394326) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 140752253747248) (lf 62128917192781) (lf 62128917192781)) (lf 141304224653533) (lf 17046683655))) (node (node (node (lf 188423) (lf 7896044228741662457902) (lf 188423) (lf 188423)) (node (lf 134702322458773) (lf 1044959921408114758) (lf 134702322458773) (lf 134702322458773)) (lf 69825364418639) (lf 3440955)) (node (node (lf 1187981) (lf 14362771542) (lf 1187981) (lf 1187981)) (node (lf 13624713411) (lf 972855591146553358) (lf 13624713411) (lf 13624713411)) (lf 109412288176133264657432618) (lf 3359091)) (node (node (lf 12819095695) (lf 139651667968076) (lf 12819095695) (lf 12819095695)) (node (lf 12249124497688531386380) (lf 1153029267081691162) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023669) (lf 117659824472069)) (node (node (lf 11879669925) (lf 917594) (lf 11879669925) (lf 11879669925)) (node (lf 1008921229187940496) (lf 972880879913992252) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1153061709118619886) (lf 113255738097692))) (node (node (node (lf 1384581) (lf 95663552102446) (lf 1384581) (lf 1384581)) (node (lf 94905178124558541550665754) (lf 17181728862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1153045214430691536) (lf 3375437)) (node (node (lf 14161207443) (lf 139650057355376) (lf 14161207443) (lf 14161207443)) (node (lf 56630687948871) (lf 7674701299961603538964) (lf 56630687948871) (lf 56630687948871)) (lf 7584194661) (lf 3539325)) (node (node (lf 3422855203) (lf 1135020364117262414) (lf 3422855203) (lf 3422855203)) (node (lf 8707854107422429315212) (lf 1153025969217847332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157) (lf 125353251864660)) (node (node (lf 1062946280492531852) (lf 139653412798566) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48934106488855) (lf 140752253861950) (lf 48934106488855) (lf 48934106488855)) (lf 3227907) (lf 139646433181724))) (node (node (node (lf 10403045515) (lf 138550143057966) (lf 10403045515) (lf 10403045515)) (node (lf 68723570860061) (lf 990910674673270796) (lf 68723570860061) (lf 68723570860061)) (lf 9003074085041039229092) (lf 3342681)) (node (node (lf 963853893275631750) (lf 8265105217603160948794) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973286983) (lf 990883187553255446) (lf 5973286983) (lf 5973286983)) (lf 7584210991) (lf 113254932381701)) (node (node (lf 8412526037914533249156) (lf 138546787336276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405666967695) (lf 1153035864956862502) (lf 131405666967695) (lf 131405666967695)) (lf 16577781975) (lf 139646433181703)) (node (node (lf 97318524510351) (lf 140754333843470) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691792317210438565960) (lf 120959567380550) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162383) (lf 1474718)))) (node (node (node (node (lf 1597587) (lf 17046945918) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 140754334122032) (lf 1466419) (lf 1466419)) (lf 138553499295948) (lf 3440925)) (node (node (lf 7600842263877932630150) (lf 1144027567130394702) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 140200551866527) (lf 990896381156114446) (lf 140200551866527) (lf 140200551866527)) (lf 128108541542568) (lf 3457383)) (node (node (lf 33537051025429) (lf 1135019264605585484) (lf 33537051025429) (lf 33537051025429)) (node (lf 6107553867) (lf 6936723453919357091866) (lf 6107553867) (lf 6107553867)) (lf 13577312605488242360368) (lf 918829990421299246)) (node (node (lf 3959808043) (lf 126458199326806) (lf 3959808043) (lf 3959808043)) (node (lf 101553310987325458780586000) (lf 990896384243122236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445872513900345131228) (lf 927837185984806940))) (node (node (node (lf 1237127) (lf 102266258800686) (lf 1237127) (lf 1237127)) (node (lf 1098977826827436180) (lf 124808529166416) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1585320401457315920) (lf 3350935)) (node (node (lf 1712273) (lf 12080513114) (lf 1712273) (lf 1712273)) (node (lf 8338874188302428700867) (lf 140747018584078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941707) (lf 3506547)) (node (node (lf 855771350710796430) (lf 963883575995449422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 121509793849485) (lf 936833391197290522) (lf 121509793849485) (lf 121509793849485)) (lf 2007219) (lf 1474567)) (node (node (lf 12684976269) (lf 17046683738) (lf 12684976269) (lf 12684976269)) (node (lf 6107619411) (lf 1153049060572987452) (lf 6107619411) (lf 6107619411)) (lf 1148555360443678910) (lf 1144027563506122780))) (node (node (node (lf 1646737) (lf 9298122879135705120814) (lf 1646737) (lf 1646737)) (node (lf 105016045559987) (lf 990876589812301836) (lf 105016045559987) (lf 105016045559987)) (lf 1876195) (lf 3490127)) (node (node (lf 1220629) (lf 918836586081779770) (lf 1220629) (lf 1220629)) (node (lf 118211393151171) (lf 990899680093700116) (lf 118211393151171) (lf 118211393151171)) (lf 7315693645) (lf 3441023)) (node (node (lf 11476983971) (lf 125358150811726) (lf 11476983971) (lf 11476983971)) (node (lf 52232238784583) (lf 7010555472807673069606) (lf 52232238784583) (lf 52232238784583)) (lf 16980549861) (lf 688135)) (node (node (lf 1433647) (lf 1022425976460066828) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 891820484667686980) (lf 119311441649815) (lf 119311441649815)) (lf 3482023) (lf 126451354222620))) (node (node (node (lf 1155085) (lf 963872586918969402) (lf 1155085) (lf 1155085)) (node (lf 16980091067) (lf 140746884366348) (lf 16980091067) (lf 16980091067)) (lf 57731273252903) (lf 3473755)) (node (node (lf 14563877015) (lf 9371909862027747311674) (lf 14563877015) (lf 14563877015)) (node (lf 5973352521) (lf 8560136009401529499670) (lf 5973352521) (lf 5973352521)) (lf 8523735119) (lf 139646432673797)) (node (node (lf 96218610196643) (lf 1144039658134208596) (lf 96218610196643) (lf 96218610196643)) (node (lf 936862535504150670) (lf 990895283926171696) (lf 936862535504150670) (lf 936862535504150670)) (lf 1007675) (lf 15301910628)) (node (node (lf 131403519221903) (lf 124809334915092) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159866687688) (lf 972891875030270032) (lf 123159866687688) (lf 123159866687688)) (lf 3326223) (lf 1144016570537721914))))))
set_option maxRecDepth 524288 in
private def p22032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196264ec6d9192f15ac2d44b5787120e0a2eac4f308f315ec2b585aa830b226c23c88cf08c213cc2bd85850302175441781b10ad60a3c2d586d90bca1b2c3178185042611f40ea84e709d6233446c82ad0c4b15642c541858302161444d8479119e11842ea882f036218bc2bd84f3051e15ac2d586d90bca1b2c3568185192e146424a8b57193a099c13585470c4a123264ec57b08f92d5e2c2822d04de2d4608a87f68c5f135426d84d306462242312c7410e7a0b8401181170fed11f6138827f08fa23622eac56b0ba9177e28c86cd0d9e1aba2eac291042a077c64b84f30b4e15ec0bc873f0e7616ac36c86e10bca177c356862f03da07c40cd84ad033a146428e8301014e2d440b386250baa17a62f4804896a32d445ab8191043a171405c84eb04fe076a64bc4f30af605e439f873b050a1fdc14d882f042a15ac2d586d90dc217942ef86ad0c5e07b40f884ad0342146428e8301014e320e04885d18bee17442f3c5e7009131f624f86ac98f313b462e4c73863a15ec60fc6dd0bb619ec36c85e50d961624292840e970b13cc315c57b0b5511e623c87f688fb13642c74479970a026423e874108f2307c2c2862b0362099c0c08635042609c42b3845d09e615ec0c0817904fe236426c858f0d961b342f285db0d321abc242851d05a60e241c24b8588fa1d0423c818a8c570a6c0c544798ace11f422e84f30af606040bc87410e7a01740c881930c5618d40c6801908ca057c2d586df0bba1a742418497119a139c0eb818308f20cf40454b8182c2063231ac09903620a6c106462b832206041428299105e02641b2c1b10419060e22f84e718b906061b288db0c6a060414c882e8303320c1b288db0ad6060446c818f032613bc0bc81830a1e233c44d88d5193631f42d485db0dbe1b342ee869d0c5518d625c84c31906064c0c7818111b218d41b288db0ad615e427784c918c209c42d5858d152f31cc36c46358aae156423b88cc8c5713642bc84ef098612e422e8483092e233423b85570b110d960c088d91906063c0c8806500ba13bc26484b902f21d04285850d0a0a226c46a882f119e13640c680190042027c174828d06ca22143158631853e1fda315c8d50a1a20bc285889b042a2a5c5c0836717090d962b78579033e08840f9825504e207520f9c45d0c6a18e42ed85df0c561a6c35381f3090a0d9425b45e38bc618c20c0c741030231e446d850d0a0a063263ccc970ad60a3c0c0874118f2063464d850f1135325e2b5828f0a0e31e4640cc9b113531e62bd8c83031e064c64088cd08b613bc0bc85b10dbe1b842ee85df0d3a18bc63c882f0306233c46a8c97090531e663c88d48303060446a4c9b886a23020c0cc8302fe20bc1468181119e15bc0c781931902233422d84ef02f2325c63c8483193318b464ac6c50d3931e664184ef099212e40bc8c6104fe31e2647c19f03d9320e64188c1191e20bc0c2850f0a1a226c46d831f086a325263dcc7b0905325e24a84971902233264ac8cf18fa176c33d8c1d1151323e3a081df191e236c282818a8d4b1a9425b4c9185ae1212647c1df11821d0464784351921324e22e84ef098e16ac36c86df0dc217942ee85df0d5a1a74317848503da07c416984ad011a0dfc1c4851c991f077c3a08c8f1923226c283818a991f230418f8c830ad6323c0ef8159099212e40ea81db01720872647c8c109de32363d182710b521b6436e85e50bb61b2c33d8c8b11b209fc442810f1879322e2be840f0a4a1632644c22104a9321e25684b50a3a07841b54c85833e088412e4c81898612e464045a98af616a2641c74118dd31ee2bd8c7a98fb159c2bd84ef18f932062af847698ff19e436d865698fb1b742d44c7b8d3a177436f85a898f322140cf821503d931de208858f18eb19e4639c6db0d9531c635a862e98df061c284818898db01040c38509189d17b635585ec98d70ad417442438062063c0ac8176847308e429f824298d302f40a740d1808206440fc8186819f0344067855498cf08941334c65860e0dcc1d84c638a8e154c1f24c5989120c2c62c4c618322063c0ea4c5f860a0c1c1a74c5d8b0a06ac2694c5b8a0e0c8c2694c57834e315a62cc041031200841754c578a12082a62ac0410916315406d82bb004531562308c530aaa0a962c282a498a711842c185730aa9314605b8144989f063c020815903113136020819103150ea61d480669897096c29984148c6f06ac0ed81d504da01c405c808a8b231604271855f0b4112a625485910d96179431986b704aa12cc29a44a9895212b429a82550d761b1431b4c49819603aa200c05b08010f6e1dd83f307b5311e2878386988b1b6c3194c438db61a221d9c5db0db90eb61d6805f0765310616f8022987f0e2c2214c3d8af60a5c280819f0b5e30b412c4c3b8b0a09fc27585a09873116c161855d067211bc03f816503b511d622f8474986f183c36185fa986b15ec27f831f0b5214ac20746478bc6191a619c49f0d1130c62c784ad04a930be2bd856b0b5930a612b8527185130b636e8c2b8d9e18d2614c259095a162a613c311094530962bd86790cf617942ed86cb0dba162425385a8984717dc3638660984316140d582668d4b1b3c3524c1f8456062260ec57d18370ef4207449f8db61b620a5c5e10dc505260a4805b0295127624e8065093d) (ReplayFast.packedGroup 6 0x2df4124813516311b7e2e586998272161414f826f0a8e04ec0c0850d0a0a20bc1f688ce827b06ac46388c10afa04e42c287410e7a041c08a8ca3027a236c14f869909a604ec2de84d50a8e15d413388b704e216641df8c7711b11a662be81390a16226c46a831f0722104c2eec6790bca1a24221413d918204e42c285a7027a1774269818111b2169c09c88d50b8613645be82431136143c283882f02fa233a2eec4ed0b86107c60a413d827a13cc46a413d84fe04f2242c28f0b5d04f6460847d105e0a6c083857d027216143a082670ad616a436e85db0cf6104420983bf063e22dc44d8099027911f6083857d027215ac14c85b108071b742ed867b07ff10441de88a887db05f41468b6e874f0ffc03184028277161414f85be827306ac46083ed06320e9c09d88b70272236c2c2857d077e1fdc14f85bf0a8e09bc13388d5020e105463a847c87db0e9c09d88b70272236c2c288c10afa0efc3fb829f0b7e150c2a3826f04ce23540838c7908fa2244365831d0bca19e420a43a7827622dc09c88db0a16226c21888c0827704ec3fb4183811a0e0a09dc13911b615d42c2829f0b7e16ec0c0850b0a1a141444d882f119e05f4146813911b60a7c460842716da113446341398af6326c44d81390a0e143c46788d5105e159c10a817d0532324a09cc7f7027204ec2c28c8104de326c44d86df116e099c138857b0e821cf408b81151182328c21484d3118e060c44884e90746139446c837d11aa233416982e509e6116c65488cf0d96159c24b85e50d3212020c1c585027632041378c9b113604e408b811511821cf43a08ca309a61354083857b063a060c1c3837d01320e2441788d51152140410a83bd082a19e42f286ad0a39060e2c2813b190209bc36f88b71936226c09c8117022a230421488c70e7a1d0465182d305ca233c0c18383013220bc27c856708ba15ec14c8cad0909060e3a0858504de045408b873d05be008c16d8ca3074e0dd446a8183028208440b183ed00cd04e609d84c70e7a1d042c28c8104de326c44d88c10fee045419486df116e10a4463813906f20b6c0a0814300ce2d7c41784cb051e17725afc17f042104e639e87410b0a09bc08a83290996131c65783e7027203c41c283a5074e235403381830422058c1f6c82f032a0a64656821516bd0f9e1f6854507cd32be460858504de131c18c81070af622a41de84150cf6176c36e8caf013220bc659c5010af615ac14c85aa995f11441c24c818e821cf4115822d195e0ca46404caf99021b7c45b856b045a08ac09d857b0e821cf43fb88c10852231c657802305be318c65a8099105e0a6465b8cb306f932de14c855106ee113c65688d503062dc265ac45106fd32be09d87f70dbe22dc2a88741012e0a3c09e85dd105d04f6115850f0c6a0e1c108819105ca062209dc13b195e151c2a9822b045a04f436f88b6827b1fdc14d882f0a0215ac142857b0e821cf4460843511360ca409e82d305ca233c22e817d090b121465385aa827b15ac142857b07de04f4659838686530cac194802282771b7c45b813b19011b7e21988c0827704ec3fb469d8af6162454b862f8af6159c27c85aa82770a143a0873d022e0a6c09d8115105e328c2eec56b0a0215ec2c285ab0db21b7c2f285dd0d5a1a743178cb38a0e2354467821502fa324a317ccad0c5e0e1416982e5119e32c622e84848c5f0e2446a862f042a1472656c17902fa32b44674caf8b0a09b43fb8285053620bc13885010ad615ec2d586d90bca1b2c654827f11b132b61728577092532ae1918c78995316342ad88a898e70a742dc46a38bca1a8c25b4b518bc21a02224c4e1048710d42bd81f90b121b2c2f286790db230d20fcc435063e13fc2bd85210a4a16a41d9840e830b1b3c33d4183830609c40fc88d909b213cc2bd858f0d96179436c8c97118206140ac818f030607040c08741086a226c3fb8635030d060e0c081850486056439e8183035616143a0844911360cac1948023045a2d44136444983f223640c081850486056439e818303561d042248ca9045a15ac62a889111821364279843518e616a2654c5851952099a224c159031e1d040c3432d84f21e8a0fcc1850486056439e818f09ce06040c181ab0b4e16143a0827f0abe16442d281870892226c19681f9045a136c4488c55864e0c9401144498b0a0cac1948023045a099c136829b0406172c0c4844918aa0e120fcc741030a05640c78243035606040c1827f0abe061c27385850b4a0c64279857b0ad63274135828503f216ac0ec86d900fe0cfc2f288910cae0e3419b4c9d863215ec08388c1086a104c60fc5a907670ecc33d432d83561614133826d03f20a6c03d81d9067e0cb400f811888b3155415ec07b057a036c011418583560614279857b08b222441c684db0636230421a8c9d0bca1ab4365851d0426318446c8c1f0b5214842c44c6184fe13ac0ea44599182061418f8c9b09da13cc2c2818102f21d0439e845909a60c9c1928c970db21b742f285db0d9619ec65581d503b6318405c8cad02c208b40114cad8b0a099c0fc821c995709c413f8c8b11b132a614d87f698f7125c241445989e6116422f8461119a233c2b3849718f5329e64a86de994b14ac2d44ca388c61194011462589d2139446c8625119932862b484370b51327e36986598d6a)) (q (ReplayFast.packedGroup 6 0x26a04ec03d013903d601f80f481db00bc076447788be11da248c4610921123e230848e891b11842464177806205da166c03305990b2e01982ca85a300cc16842cf80660b3a133c58504cd09a62c2826884d71614135426d8b0a09b223dc45f08f516962c085a48b4716042d145a18b0216822cfc5810b3d241e2bc89068b9f173c0054cdd90ee08544ec4cdb85d6118c15d855499b313340da81b30aaa197e1e283c70045052e2bd84ff06d616c40a5865e98270dbc15c82e8920f15f42bf890697c7010c1f34bc7954607945b84b5998262d642348be2966b0cac04b807c95d304140a74ae586460e0a541cae915060d845724aa195422f341b08bc695bf004c00a811894df2b7c59a811d14dd335e22e84fd0ade05f42414cd5993207b2669c55909ba162e2bc858a99a30c7c60e4ccf833e32222c6c5790b1933360dc84d299970efc21984108cbb1ad432e4cc9886616a2663c1ef198b31c431c4cc3988a190234acc7f066517de35a8694812300d436385f70121330601a8090997f13e424045eb8d8617ac02449998cde182e363860a8d9f1a7c33f46b98d9e1ae429a46718ce2180e364860293170314077495d92ba10942138429129925764c5895d086226624c5c433086a25024a7c94f086e262a65ec9950856256265dc42d085e24fa152c583054932e607f80f48d771b1435d85348ce71b0c3394ca98d8e17da4abc9571952264a4abc433086e255a2f9c6c90be532de05e8066996b02fc03345ed809217b433a4caf8ce61b0c3314cad807a0842340c56908660efc20886810d2218ec3718259096216c2654c4351295327660e855b09561622639c2590c7a105a625c0bf029a018c1da4c438b061434639463d8c7a192434146798b0615cc28285b88b5f310c33c432d8afa10a414585ae81a30cb406888848cdb1b14336432d865a13ac46c46d98afe043c62544d58c9218f2196c32d11b6135436586db0db215ac46a84f3193918ce18983e6865b18cc196469f8d6a1a7a196c32d097a12e42db822118f222dc2b285bd050a139c46685590afe12a41df88c0865b235419686d90db61b2c068888509d6135446c432d865a236c652c28f0ba916ae2bd85ab0a5a095264ec57b052a16aa196c32d1181326e62286ca9927084c104463384ee1e8a196c32d110a13ac46c84d50da21b2c36286db0d7618cc13a87f7192632262bf82871911324e259819f105e139c15088cd0ab2324a64bc43b0b99324e2bf84bd097216fc2b28575116e08841df853489ab15fc26a85890ab2139c4664c91877e10942074c818b0a168429f82669837125c527463188ba324230bc56709f216a22f2c2d70901121624b851888070c8c1a743ff8d8e185a09cc5ed0091034619685850272034446d86310b790346640882f183609c406888d9118215f42808485152e32a209cc4ef183609c406888d9118215f409c8ca90d9619ec2f284850cf2236c20183fe9903034446c88c11926235426c8c809927306c13880d111b223042be832d1926236c65488d50d9613cc2f286d90909324e2c2829d0b79323624484a0991719ec2d44c818a1a143c46d82431135306e60d87a2987313cc2d443ff8afa0ffa60dc0d111b20cb409c869384f22ef2068c8c1065a034409c8c810832306c44888a90cf20c742f286570d2609fc2c888cd09be06ac2758c388d4f1a9c25b4c81865a04e460a4c798aea16da366c5790ad216b2196c32d1181176e2ed86cc96bf0e3428e432d865a2d7c2e2467b8afa1b6436e85e50bb61b2c33d8c8b0956163a196c27f09d6034446a832d020e04e42be8b5f11b613cc24286dd0bb619ec60d8c778b0a169429f81ab04d9306e2be8419112222a418e8c1a96df06c42694b5f88060cb234cc58503620a7428685bf0a8e09ba201c10703561a643fb432d8afa034409c840304e20cb446d85c111aa236426c858f0d96179433c83fe865b169c196474181320e0a201c7a30fee04e4201832d11b21b7c14f8279105e0a345d046df8b0a06c414e850d04ce151c2df468f8db619e2196c1390806236409e857d11b61a3c33c85e50d961214253832d0b1d1a3e2be8413082212bc65244038afa034409c85c111b623542798403090b04e424240d181a21fda312c57b0b5d178627f85ae827b15e436c86dd0bca176c365867b027906062f0868e827b104c20884ab0a4a1622068c8c7027204f418c84c709a203440c0862511b2171c2bc86990276041c2ba88c1116e104c33c85e50d1211041f988a88c4b09fc26884c70b0a1d0439e826b04ce04542a3822b02760ca446d889b0ad613fc64e447d89e6325a0c0c0d1027a131c2c285bd16dd034609e84d1118e04e4142829f0536236c417857b0ad616b436c85e50c8206042e3813101a209c4157821511a903462c280d0830304e4142829f11b615ec2b585ad0db21794344829b105e1404268858504fe0604136847d1181060609c87410e7a08ac1168c550652224461f889a827b04f40da8117030104f60d5813d0303060436f869911b6230409c858518ee0a1414d882f0ad6295c269862501a309b45de822b055a2e640688b5e96fb2df41248b188c4b04e42be85ad0db2179436584d50a0209c43128891063a323263bc69916df236c09c8b6e83031a6446d81390dbe06045b7c28f17b106060c0813916bf) (q (ReplayFast.packedGroup 6 0xaec21d8149026a2c44627883584922dda3cfcd9b042a084c63c84c9097215d42dd8ccb190e1af421d8391057605243cf829f026204d441a8c4f1096043c57a824916450aee0eb80b702922ba40a7813507ce0fa403182bb05d136be6038dad8a2a30626d0c60b0d65366e2ba85bb1996321c21d8da11b32366c5c983131b5702fc1da4da980da02426d0cccb1b42369e21d8da29b4b032c0744da3817a0874030814e9b4310ec5cc8b8f087a36745c94d9f816e2ba26cec105029e017c20445df89b2177a6cdc43b07e2312c05f8135076a0c1c1f34d9981820ed46cbc0650439365627585610b49364e19d834909a536461a280bb0036022a06cc0d900e2098c08d4d8f8c0a17ea6c6c0d90aa9362e06280e482bb05740bb4d89831e061a239c4730949361e1ef80f69b0b0334074486b8912128a430c86b086a21826c1c071011536060348cc1010635fe2f985f8812701a4049409d80de02bc04e45ab8afe35fc34386390dc216aa6bfc5290a6235f63158c2d04a9310632f8ca707ca03cc62045df8bbe16226b4c3291ad104f6214813c9af70efc1dd89769af315c411086c29aef14b412a4d7580da3302653c65f07d11aae2b3862f194e1aaa6b8c5470aa60fa2619c19f03dd054e0a981668b9f1894619844282f705ec2e74c3b835635c461d4d73835609aa6b8c53f04d935be54b858e9adb2a5c2c640f981fa03e26b5c6030c1935a628384d29acf158413e82250b421304136446f89be11ba6b2c05b04390ce618e833887f304e433a83f89ac705e40f84d6189c2163a6afc2791aa5357629584af081d356e264826e9ab315846abc4eb0b413556283857705ca12326a9c55b0b1935462b085a09a9f12b42c54d4d834e08326a5c1a709a535261de84109a8f143414e85be88df0b0c2374d4582ea0902675c56319d5336666c826c9a4f16ec2de85471a4d30961d183230a0e30926a1c49519ad350603780229a7f15bc4e9486f8a0221ba69ec2771a77043c3404d3981f603d269bc17508ed34d622e856f0d7534ce1128268827b04f42d641b5836a09aa698c495091d34be2ad89828bdf17bc3654d2d89a20762695c22104ad34a607f80f89a4f13241334d2580be0b3222cc5b50b66116462e4d2384f2163a690c05b076d347e112823c9a3b15d42df41cd839a134a68dc0fd01e9346630185e89a2f05d468ac4e708f5344e25585889a23143c2694d0f8ad20fcc2d68c330881343611285549a171b742ed85889a1313742ac85889a0f06ac6334d0582de07522d4c3bd0b513096172837c8d7b15cc28285b68b53156c35e8c25081e1b742d44d03893e103c2d4c4af0b5134065a8841099ff2a5c2c54cfd8b1633ee64d825699c710646714cf989ba090a67bc193030d33d61e58af099e706142074cf189c6157c2cf4cef83620842672c4e319c901de03b809a985330a400f82e8835f083410781af031133b60d882669317137c4c54ceb82ea08ea674cc750b151af60c285db0d79174e2e985f899cf182c2f34ce58abe11d2671c4e90b3d338603b809c99bf0c743484ccb8a1a31e265fc50d0b7916be2d78440993b11ac1e6866b0d2d32462708588990f142c63c4c85817e051a639c31d081d30d618f840e9863034c07a4c2987ce0f941e380f493170b0c23546db8332128a36cc50b0b6d0dfe263837e8b9f173c2f346c9863a30720f9c50303e51b1e2bf8c728d8b140c64346378b0a18da361c57909511b062bc8c308d7f0c7436c46818afe1a0235ec57919391ade2bc8c288bcb15b42f246b5886a30d2359c03713151aae22e8cbe8d4f15ec66546918afa3242332c293190909662bf825888d7116c23540e3804e038a240c45d0901059e0148166858b00ac16242c780560b1a042c0250109020601280808107009404140ef806e03ba073c02701cd023e01a808e812700d40494095806a02520b4c02902d1039601380e485b300ec16c45ad8af616b2241c45d090517be36d85ee80171aac005464d8d5619322fec6ab0bf9194e35586648ca31aac32945d78d86175a325c6c30c95183e361860e8c0b1b0c30246498d861942311c6490c4519ae348866a8cb71a4432d46218d221882343c6b50d4d19de35a86b28cd31b14334463f8c7e19da333c63f0ccd195631f86548c4f1a1c31345d38d92174a2e7c6c70b9d14d636085348d531afc29a45f18d7a14d22f7c6b70a6912de35484b6809317c402445d98bde0122005c5d90015175e2eb800a8ba7174c0054c7b89e2117463d45e18af6178212ac57f04a909762bf825c84af15fc12b425b8afe096a2c4c5790b11163e2bc858e8b6315ec2d844138afa104a20bc57d082d103e2be840e882315f420844158afa1052236c45b08d911be22d846e9827010c6094cb9807e32e263cc58318f12e060208b8098db063c6364c6f808231ba635c04318d531860d58c608c6b143c31a4ca189fe3282633c58518cd31660c98c58830f01040c34189808206220c6c04103190bae02182ea85df010c17742e980860ba2173c04305cd0bb602182ec8b77160c2dd45b98b0616e22dec5830b7916de2c185b68b7f160c2df418b8082062a137c58504dd022e016808a82c711940b142bf88c60afa075c02f01d503a601780e8813f00f404f449388c2124a624c02f189103de01f80f681f300fc07c409b807a) (ReplayFast.packedGroup 6 0x54033400d801a004c0334e0d819e03a2705c6b90d3632c203ac1a7057501ce039807509a538261b08cc09c0f04cc6dc4377805a02dc033437186e20ddc2694e058a1616fa6cac2811b2907fe1bc837b09a507de0fb81ff09a5380e1eb80ee9c03031c071486b80c2018c4354473862211ca6ffc029006e0c0c09c467181ca19c41fb4103820603a2200c05f0801026e00c809a9bfb00ac17e81389bf70c341a082ca83b701b404740b983aa076c05c808a8fff0a1c3ff4931892e24c26fcc0af00de026a6facd85047937be018802d03b5369608184088f3f017c3cf4b7788be11844d08b77133503ee07d8da4948f13ac29d8a470b4216946fa8dee9bef04040a74df58a86130c2268da30292172c6f9c2a10b7d37c61e588a89bdf13ac29d8a470b42169426681d91bde113408080b7029d37be27584cd148e075429d85a10b4a154422f8465047a05dc02e8061089a053a6f6c34b05a137ae1a3841a9bd301bc04f4de78c2203ba6f2c4550896167a523c281148e2332646c0fd026a0512466cc8d119a2962523c2810b36291a65bc10101d9233623088cd196e233a466c45f1199378e22f84611306361e4be8497130134de077899907ed32de24b88d481d703340754c9d802e022a646c45f08c2127260dc25b158312d420a4ab989be0b0c64e4aab945a0f2c52446ef88be118c16746eb8dd61bbc0334aa386820c341664a9188be118424e8a0b14b12a161df8d348e7f00bc39f4a4788be118424e88cf119a306c46a4a0b88be11844fac7dd0fc6125c3f0494f861a02ec1a283b692031b7447bcc2b04ad0bb605d82ec8f03169c4ae894e8ebf28d452383d714151cfe066807119451b9e02e814e8c9b1a0c26a82568c130c7c20940c181820ed22f6c55f0b49122e2b18d36884710cc21488f6858f23d42168900846f0c2c3734001806e0004545422f8bda0fda07fc4b90982083206bc161045d01162738474800703fc6c3400181ae00ec55882c700022aac16e85630e7d000611b8a8500762ac424583df1572035c1e5873507960f440018001008a158407386070c12193431f82c507ee0cbc21d8423157908de163803b1562035c01c8a95189208dc2b18a9105ba2aac3c08ac10dcf064c64642dd856a0b3a163c03b1562122c1ef8ab9157e0f4401c8a9500ca0b741858307060a313c0c48ac1156a2aac548801d087a11a416383cb16262a12163c003008a0fdc163864d0ce9122e01d8ab109162ae43af8063060a03dc55580cb0dce2a123afc48b15721d7c07e80f68ebf035c00f80cb150a1cfc2b182cf15561b9e1e5875e891700ec55880ff0612101206bc0fd00722a5401d8ab1007e27dc4fa8de50916035c07b80f505ba04d45518de305562a6c3738cb69bcb00e454a803b156227dc4fa8de5003e007406a818907c601941754de581fa00e454a803b156227dc4fa80f701ea0f8c09a8161154606246f1c19105562a6a1f1c3e107c615523c0c4690f01378606580fb01ed33de11581b304cd12362498cf70919377e23d819708e9377627681da80ef02c403b4ddb807e00f409f4dd9817a2ba234bc2c30d2d375e2fe861a9bab105c5a886e31941179622e85e49ba7162463a8c349ba3142c09d4cf585ca15dc1f24cc98ad2332262dc46118b52f9e5f38cf5181d373e26a86e50c553736285837c848308a406782409b9715dc24645f18be217dc236469788d60ccc32dc65b0d2d100e1d184029b93089411d4dc789b2348a6e2c54704d9370e24f862a9b8309dc2c74dbf84ea163a69bc4e71a6d36f62ad85889b77033c58940d781ae03542aa4db980de02bc045809d01360026191850f16f10016004800506c233046dbc2d91b6319542ff4daf818a039a6d3c4b9098e0d4a1acc359097e0d426b2c34d067e134a591c22b036609b2589c10101d111c601280ab0bcd0d0e2388343059929d600e801902350e1632a861486ff0dfc1c246338a0a16fa176c347076d0aee0308d64812310ec6d38daf0c662c4c15d86bd05da017c02e80a1017a02dc05884a3164636c410a8515180229d455a802500d200d4181885d0bce10ac04842ed9b5e18cc58982bb0d7a10ec6db82ed029e0184251821d1b622c8c28a821518022fc41e9885c85db1af417682eb0a16006c15c85bd070604dc04d4db788761e7a6d7c2bb08760e9a319cb13057610ec31981051896017c0328317029a36bc6da821d173118ce3198b131b6e301c1cb843b1b462c8c10a88449b6f10ec6d3cdb5029118ce58982bb087618cc0ef8215074e369c591463396260aec21d83a7029236d46db8633180e303c1c8884907e6211a6dbc50b064636da572c50b15c936de1c181370b7936d628682a10b7936c6604843d1821366e25c84c706a92c8e5cc8b93087a2e3a589c2bb0d7a10ec591850b0b7a2c4c150814896f313b46a54b139b3608546d880bf087636d46258db700c203f40c58b1304922de26dbc43b029d36d605f8063060e0c4c0a68bf5181e04d442e8db387b22c4a6d8c85d07e621626cdc0bf0876368c0a4814f026a018457d818b04922d92625c105080d2dde24b899e964702fc21d885b876a1e7e031814e8c6718cc212842b109518ce42d842710910aee21d8c870aea16ec15d8c4b017e04d41da83070c650aee6cd821318f2132425c85750b76321c35e843b0f3e)))) (q (q (ReplayFast.packedGroup 6 0x157422d831d09b617dc32c8687131614441994ee788323652772c289033e0962771c2731dc3043c736868309aa3b7e1438d2a8cb7196c19c46a984e60a240cf8edc8cd70f3433586a89dbb043c7368ed78c7a0962764c18518563b1e20a8e93896a0962747c071023539b60878eb898371a3c6228c1a9a8704c40a24c9981b6046a36dc48f1d26124a35cc11d079d147e150863283df3b1c2e0807b03de2362241c1ed1932120a0f7c5c11dae27642bf8583044207bc28681a7054218cc2df89d5056e15942ba845d09e2273c4d3855d09ae125c1dd8d350d721ac434d85191926120a0f7c28713b221dc66e819f09ee1b6c4ea85050ae6350c24584950fca09cc64486390c7631c433b8b5103de146428f808d09b624d473689bd1d9225a26a1c4f7033e0a1c4e784d71a86322431c8d3198e219dc0f6851902f234c26a1c2730fc91b6e27b817d1d1e07b44e7862d091632546a142b798da122c36d82b69db7125424543ab844e0eaa76cc5050ae6123a76bc5c112253b562858e6c9d9b0c3c1654ebf877a0c7c20a43ab83520eaa736c3231d7d0ade0d382b709da069c22f8c6d02ea39b215bc45f09ce31b415b8ecc9da70c7c36342018646080475f435186b20c141a84ed182f2123a767c38306321a1a766cc6d09160c441654ecb87460c8c1aa4d458ac63512764c50319a20d8c0f74ec3851a0aba03dc07b1d860a7c763c5c110393b160d5822504f609b2761cd070b822362683c27b1a0d3b0618f841696bf13d45af4ebf87460e0a75ecacb164e0474531407b80f6171275cc3bd1d7537d615d8ea680f713ac13f81ab11b60894683856104da39746fa8e9100f6033411e407b948e13ac08c807b00e207f40ec4df5835608941368eb91be93aee18e84149d73016c15d8d8303b13ade039808a9d6b0c8c3a042b7856e134a759c4b9098e0d3a758c4e908053906720826c9d5f13dc28c4e9185363a42756c4150632134a024c0490cce0e7a755c05f1d53018c0a242e380860b8c0114c9382f2324a753c0bd02893a9603281889d470ef420a4ea183b2198c6a64e9f9c4a11d474ec30b184d3a6e4df896b086226a200cc22b003209ba6efc0411959309e6ef84a308e911de23b8c2708f53a6627381c108ee11ec36dc3110db53a5e03080e9047d1d0628787408d7f06c414d826e896f0c7425b868709aa19fc35f4cf399920efc2198cf30db93a5635186ac9cbb106472e407b8b0213ac269807b02313a4e18584a49a0b06a46824e918362319a747c4fd042a3352744c1651d113a362b5849f188a18ac745c4b119113a2626e855908d9108e27b84229d0f00c40178238875705bc0b143a987560ea2591c01916453a162ac898699ab05f466a8e769d0709d40cf8cd31d03326c6444e7f84ea162c3658c45051615ac64484b119fd121610a84849cfb13f424b84228033006400e81189cf715ec280819f052e1a1c31c867f04ba14cc20a4e79803206a405c4c8189d606ac6404cff99fe18aa73bc49719ad373e1398dce9c1711747054d6988c235a266cc58519b1342e26c8d0a9cdf136473747ff851e1ffa687c42d1a1d336e0218cda9caf0bfc72b4e45860617aa211c4d91c890b1e21182c6800b029c0024d39819634e265ac03f196938260538e089ceb02a40424d81814636021a1c3150685121e18584869c2304147084bff864e2ffa239c19708e538be0c98e2e8bcb13ec2f24c3b84fe30ea049c0a3012519962bf86649ce704046c24001806a000216ec30505b937a60578de89a2f0c3c37746338ae618ca636c5631a2d304e1838c1282b305646364c6b860a31aa738c50f01320842685cd0b08f1392e1148e4a9cdf33fc23c4e6d96f20cf40eb4e6b8b4e172a734c10f082535461408d509ccf10d42094dcf8516043c6e782589ccb0ecc2d84d7d894e12b46be4e63862e1022730c2cb1c7e0b3a72fc2ff015a179a72ec4e90b49396e01b85ea812b0d8c04a4e59897e0e0a72bc43d06c60e7a72ac4c909a20e1a729c0bf029d02ee05d83471b05394608284510811080610084d29c9f12e426481d49c9b02fc574407980f601e42694487890e0dcc1744da181763682725c227004536260ac8d88996b03f465a4d0d8b0a34322dcc50d054216e2724c22704520ca2723c31b0665391610a8518841f04040a24207841e13241034e4389ee07ba2f6c4e30bd9390626085a49b1b13b41a7417182e2058a1a8c35106aa139416e4ce1816233825ffc08717e706b403e4ab7956e2ffc1b08bf28c970bec159835f0c95073e1658e25056e0df20dec1cf0379036e06d8d8c8dcf01843734e3f89ca11da70fc35f1c3d38f6030805d028938ee01582fb027138e618480669c1301b47044e37888e369233ac1390cea0fea32ac655009136861a2808a8cdf36843374e358ba235d2303c1050811077609c860701cd074e0e984c103b906f60de84d29c6704141bb4e31825e36e2717c489031138b608e8e229c570c441674045808a05da714c34b0115389e05b808a9c4b0ad418282ca9c4701ac0414e218aea381270fc2f505b138760828e1b8162053270cc0691c2f028c6604e1581a603da331c06f015e022a325c3d905b10b161cf86630cc2192c65482c5000e330238ccc371ae91c5e38c871700cd384e28585bc9c230c4c22884069c1f0334081400f801e) (q (ReplayFast.packedGroup 6 0x3bc42b1897d139e158429b8e6f1e761b4c33b8f8f138617344e68c4309b221b4783839112be374440b4f8f8b4e01ec78f88169cdf158c4e7855713a20a3c73789cc9de3273c2b18557121609d477889d10ad639fa778c563139e242c4be8ef10fb93cee4e785570b193bc613a82871e763bc4365899b188a205c6678f0f10d939ae03d86bc9cc7355467a8e631cd51b6e6c481730db53e3675c8c7519213e2e16f83ee9f1301ec2e649cf8ac615844e74f879e5630b47724e658536341a353c4331cca1a9a7c2c4f509ee214a7c1c5a700f53e0618e8cf2987310b42b48c38988f02643a08c47074a0baa7bfc31f09fe33ca2d4c4290b513df610a82ae9ef732947bcc2791add3dde2ed858e9a231704671461b80d2023a059c0b3043907765c98acd07962e22088c0c703b9002e005861b022106c60d88d109eeb0efc2188c348c13043c21386089ee715dc64c4d4f84ea353a7b8c31d0d0d12a61df84a89a9f30ac2ed8d4f19113cee2ad8f3a803306cc00c4e57814e395a04ac0a70129001617a800488df15742374f3d8ace3cf27b7c5750b7532462ad8c909a9716046a5498b8aba262a742c55d1d09320613f8c8088b3161422c4f6989be3da2259c67d0d061aec26a84b304b53db60cb82389ed715846714f0589c63c127b4c2c31ed10ebe02d83ae9ed30e2c7234f6789ea0e4428b4f65858212546724f53833e09525afc4db16bd33ee13a8cfb0b191fa613982750fd139ae2bb8f529aa313ac7358d509a5709cc6954f638352061a7b0c52f18e53d7e1c8851c9ebb0e5c26d851c987f10bc61f439387260da27a8c57f0a02067c34346298c7e18a27a4c5811e913c9e7a884351e4d3a860d38ea09eb713ac6a84f578a1e3d5a7acc4d50dca18ec5a883bf086616c425784169a57043c6954f578132082a7aac10f1d753d4e17283ee9ea313fc21a85b09e9f14047a74e7f8442071614a8e7e836f06dc0e284d29e9f13fc428466b88b60b0c3354f1185a63c4428e42c989ca315416480229e9b03ec1f44f4b8aee0fa2164c2c9069d3a261098e8903a93d262878d4a9e8f05d4636834b03a5372e2848dca9cdf13cc73745ef88b617bc6844f4585be0afa731c0f11cc5342e13b8ef0958313cc68546a3833e1a8a12ecac104b90ece35383b319913d0e2798cc880f301e408d4f4180e2389a351c50306361a8a77ac31f1de93a8e2c584ab1d453cfe26481d89e7b13e46584d13830a176c6898ea29e7709dc2c64f398aea155279bc5cd0b7516ae27f831b0b553cd617285770a0e1232795c2911e55307e60f86c89e672bbc60683cb17c93cc61d98f2f886a334273fcd7d1cfd3cb621985a89e5714043154dc39b861b2a794c2790b193c9e1d98c349adb140414882791ada18aa792cbb917560f2c56a408580d2028c0424f23861e1022790c3e907ce0f141744b6f8b0614345b74d9780be365a78fc29f0b753c760d5826e9d03067c740413b8aea04ea78ac10f1e2916be21385af1e05339e67380ee9e370a847024c9980f2326278cc2e309193c5e13f8c209e2b16bc6a44f13853a33b26a5c4eb148e352a757c2151d5d2ff65d7859b17f93c461c4837e9e1f15d46f94f0d8cee1a32785c55f1e13138c23d4f07842a13dc28e4f05806600c423d4f03884e33426f9c50d1be53c0622e84fb063e1a1a77fc21303b11ae6365868f1d720ef436886690da6196435c8338895309d42bc8287044215c42544ef18442156c7784675860619d277ec4b30a620952778c3bb1de13bee14687a09df30c042f54ef78586391a779c50f0705161e2c385c49d6b0e8c75a4ead83620a6c1354d35844a1afa15bc1071d7d01ee03d85870b8a01ec15b8d35050e09d42ad858d0da21b2c6228ead10ea143440d82a10b7e3bcc2ba83bb13413a06740858c9deb140c3434d3580f60adc1438d3489030d7c2404eeb9dd635d269ac55b04ea13642c586cb188a3ab469a8ef504ea156c26c858b0d96324c3688ef30776218c28685bf0aea264277ac2750ab613642c586cb1926311475688630542204a69ac55b04ea13642c586cb188a3ab436885790f421434110879d054218cc2df87e10aea34d41dd87ca9de718cc2bc82211a6a1b0c43885650a1a16fa778c5710d853ab613a8cce9b7b043c75f4d4785060762649cc450d1e0ef40878ec6892701040218492983b13440eb42b7856e1a664878699105f341c46a4699853e206a2c4c2d319610ade03d86990ab620bc31984d90b121b4c34f8583121a13c42b78885183a20fc28681a7056e242c24b8c7b1926177a60ec6770d3e108c73b84950916242a417c6990b6a16cc482882f107e0a843fd482f850a156c26c85890d961a3c36986770d3e31c43a18747042a13dc211851d092a0c04442848b121639dc4868d63091e029c0bc85eb03da17ec25a81a119820d8c60e46999b7a341c0d584d90ab6230406883bd0b121b2c36b868f0c8e1e8c778882f0a1a160c34c8d47020e150c7564ef184f23b0e10a8ec29b7b0a7c14e87f5053e0a1426c82151b7a1b5c323879d1ddf09e41574eed820e3b121e7c02700560f3a6b1c5050ae618cc24782851ac53bae18085d09da3043c1398ede83df3b440f6407b83de01ec46d4ee1821e26fa03dc1ef00f63b9c4ee407b80f607bc48a89370fce09cc77089be9dd30e3472345118586) (ReplayFast.packedGroup 6 0x5e426d89c50d62084c1df8f111c151a564e38215077224240cf82210d2a1ae412a8c450c820aba059c69d16a20ee4484852501661dec494451f89ee13c4434851f138902ce36289c90b021a745a883b9121225ec2ae88c71386117c3ec810f1d7e256c285832309a636546368175034e122c140834b0682074c1c1819901651b1640a86c50772242413a87970b1a1b243658997188a1b623cbc55b12f51b0e29785230a5214c436146c9877e1b223bdcf550fb11b667878ccf10d11b261dc89090d2a35e2250c46108be1282362c9c7139613cc26c83b912120a542b5862b0dba176c3ec83b91b8224222eac2950ba91ae61dc890904e61f62351c4d90b151a7631d87d9135a0ee47688908881b2d44371868309aa0a2c206469587720a1c484422b8526333c0be8cc503d906ce11581b304dd196e0aa823c8c8f142c32345a38b96168a323c5cd0b7918c627d86308c6f0c7c733452b8aea15cc4cb8a8513890ee6463877b0ef205541128ec51a0e09ec295892909da177c4e183b9148e3d6c3238dc88bbf09ec1128cea877326b44e4852b125213b44e38ec5020e09ec0d585850ab2342436986cb077217dc3478415095e0c7c4ad8c5b138a125c74485de8a5718dc4d643b98d96127c369869f138e341c142827b044a05541dc852b170a272c7898c5310d239dc4e24637938e341c1428ec5020e055418e8637097613ac27389c91386156468486cb0d1e10541dc83bf1a1a265c2ba8ac1139518de76281070c6e27247c6897a8c6f055413d832f1d8a341c112877b0ef2291c7ad86370c8f05bc22c85ca8c5301c401141c58a6614ac29282750389185e3f487ab04f2245a2f7c95d197917860aa8031005e08fa11dc1550475063e0c78e968b73173404845a98a66105a2b3c29f1a0d158e2bf86a28ac304bc67045398d1e340a283c2df06f912661478c2e891f09d43d44485852a20fa206c6250b5a12c46bb43cd833e3bd215bcce919a1097613c858a849714f429b83ee83e70b0c32d846e82ab05544db824b03e6155c206424b82aa15844de41ef89ae0b0c1e68c9082ab07cc0aa81ef0496260c4e3856b0b51092e0f9815503de205c26e857b0aae14f412e8429086a10cc40a895b12f6265c1de8e631a12271436985670d3a1a7c2f7824b18f509760f981ef102e3424365849f08f907be0aa81f30af6205c22d8561130e27644e484d709e610a412e893503de25a418f83911e0633cc33f8b51134e197433b86870dc60da47b386c50c2e0b4c24a88771b96275212ec4d705860c7436483970d2907be0f981550ac2276440b85a70b86158c0f7849d13aa125c20e8c1683df141c0f981550ac2272421489d9102e135c4c383bd0a7614e429b800913b213cc43b8cdd0522189437086dd18e219dc0c28eaf081e125425a81ee82ab07cc40b85610a7614dc15b8155130e276426b84f304ba269c2b484331992307c370893518e219dc24289d50a0e126443b8cdd05223abc24a848f195605e464789128933158475a881c890b205c26b85610a7614e4242800910ed097640b856102aa276426b81f3130e169c2e282b704ba126449a8c2513aa159c40e8eb510ee3abc63e8f2a89330ef440b85630aae14f429b82c315720fc467a83e5093a0b745f4425d892a125c6aa89d482ab07cc40b855709ba126468486cb093e0554652893305861ae43f1415582aa0adc61281f3102e3424365849f04ba206c4e98eb50ace3cac43a425d902e1234684415583e612642dc88171a121b2c622849f0d1e1b4c33b83bd09ba0adc21d845b0aae14ec4d0815509e6203c75a885d090a09744cf864711f516e62b48f2c82ab26840aa8920893307cc2ab8983081b0a3c560425d852e3d4431586250a5a103412e42b783e6205c2b082b703e6205c2b0849912d210d479881f3051e178224cc4dd048634244b2848d8d96120624f8ca4856f261c67c893a83e7123415b81f3100a20242b085371f121b6215bc1f3102607cc4048499091a0adc3fa850d0ac214dc7c485b6856f202440b84dd090234240cf86cb0ff61a3c15b8ec48a23125c2f2449983e6158440e43cd993e3ba20aac6d10cd21b4c2fb83bd0af20b0c288846f13160f340aa849902ce18a41fd448d903e07ce0f9856113ba123443c8e65122a09d440b8cd30d960a1c3f38989192626fa246c1f313b615844ee88170f2e1e4c2dc848d1229191e2838caa8b73085427b857909ae116c13a8289033e334c36986cb18e219dc3438c4518663c1c7578ee5014e0d7424c8e34891b07cc4ed82150ac227742ab8d07050a1f9c79486d70c8e3bba0f9c8170ac615842ab8537091a07cc6f9807b130e260c42c84f7042a3a0c478829f0c66361c2ef44818af2116c77a86d31a1107ce40b85630ac2155c29b85b90db23c7c2dd86bd0b6e0a1424e84ef03e625a44b289cd109d07ce0f9848110ee337448989d5033e3352240c4d7139a20fc438856f1a9e125c34d86af1832120428b49cd939a3a0c48649cd89ae12143588c951ced07ce4ec8875121e274c2bc84dd04ea067c69f817d03e63222246c8170ac2155c29b85cd091a1b644e68965130627644e38427077a13746e949cd8a6e16e440b85610aae02444e4886909ee08542ef84970d7a2712246c5cd136e02444d642e185c2123240bc563139e205c13c87dc902f))) (q (ReplayFast.packedGroup 6 0x33468b85430986132c2a7845f05ba0f941be8a391486292452b835f1265033668b8457019911fe434880514a50e062328463007a01bc011854f0aa204cc09780dc819b2054059409590d2117c2308463012a03341ad8c6b0dde38ac1868a0b14820d8451b435588fe1d8a066c09501990b3626184cb0705033643480cd10d2023426184cb0f2e0d52066c45f08c60c34166832f1b02033440289e486ab0e043de420f816e083a0f8c39f1b52198204ac095011a21a426184cb0c520d5468b880512760e044a289290dde03ec4a0843b0ebe24840f8494180be37da364ca590d92290a494c869011a0d5449d8929128a132c40284c30702256c4a04965809a053a4adc869100a345c4b2811d13c627844ad89e692cb21a44028d1713f628044fe895b86c224ca4a2c93b1a2e150c2a783e49283277c08e89f8927720143cbc4c3099611843cb492990d20d544028a0f011a28341b0892892670f4c21e81f0925328342658869100a130c1c08a0f1a2e28442a1854f12520f9450b83d303e124a621e8a169003018c3774629811a21a426184cb08c203343148797870631aa314c09510d20334314845f08c61e5c68b8ded14262004197886908be118c1684801925228bc51888011846395a494ca3d1c1217fc3338e57148920060538d748f2f117c2318ded149518a6066846106b631ac49040cd88be118c1868796812b023443484c309961184066893300e236841c18c6b1242150c49986290a9e118443484c3099602340388da1070631ac1f78929006602545258a3307b2282204ac4c3099602341c185430e9a27fc5258a3d14121acc400861102621fa42fe85bf144e238c04a82970d9d24ce434893306ab0d54377493588a239323c0ccbb0f0124ce04688690986132c2308805070631ac4998921924228fc1b08a34926721a468b846118d6153c2a183e508d61d7c4a448159486295c21e8a4883e321a44a0844d102a07c23afc9330ebd07c64a5827903e124ce49983d307aa2812499ca3107b2281a235c0fd1c2907c622f8461128625144a584dd0ab2162c36985f708d6125c0f8492988be118c038834b1a4a38a2314c03f01a618a2066c869019a1bbc03180e8828f04b40a3492186c60d9c517486990d228aa040cd7f010123566eb811290d321a446a43eb8a86153c01f804307d5243e01e8d409213040472948d5948e173451644af88c2118c25748c78266386a43aca47083918a62328463005a18a2434c44d145920be72d85fa8bd302ac2f4481b892e0492367ca470b8a1b3a3fac13702891b3e22f8461093a1b3a266c7f50082130c266829b195a1fd62a887f4902f02c4107481588be118c29d8ce305a11b3e52c86cf0249201622f8463154511fe52c8a1b08fe28e23fac6bf0fd3045408b8ca28fc7176c66947d99556280a3cbc3450599053605e814c8dcb03f40a2414d826a0532367c4610d9e125c4eb46cf88be2742364c51514391b162298ae888d328642348a2a86ab132c22f84bb08c60c341aa82d08d730c4c1da46318c621b72350c4d904851a761e58bc28d3312e472c43118622073a34acc0315760d845fb466b956a0d9c5f84665980e2fec1b08abe870f142c1918386892714142b984928c830c7c67940038612000c1ef801f05cd18be01f804307dd18861e983d71631178e1b18d8087630c1c63283b106de134a296c0431c71140e281828702fa0ee434d86a11856178c66782ad191d08f627585a4827715743354125936e07c43f1843b024a276c2e584290a5a1b740c285db0d7227643328107021e30ec48741258fc607c421d862f084e10944b2881b1342142c7878c871c4204ec43a85cd050a243c08782731a5618ec62286210c8213ac0928127055e037c03f821311aa05541408d05047208f40ec8f351b1208a40d689d3023605f458f462f8fc618bc34c890f021e1a5469546998d3221d414e882e8d331a643f1810f04e63b9434ac63b16a219966a489828c5f18bc143890e8c5f0a1441745bb8d9e0ee2296c1f108521262258cba715a20f2c5da41f18a5a206a0f5c1f1096207aa115c4fd045514b605987e30d3a243c4db810f04e616ec145852d0c7613545a886e5082e26844db810f0c6e259431789331cda260a317cc250c5e274a296c28b04b2095c25885330a5a18ac76486dc8b771a744878273136e043c4ed86650b7614dc2ba8edf134218ec26a83bf16a21b5c75d89331a221b12332c69d121e26dc15088750d9224cc33289d90b823dac46a4665854221d4087866509aa1b5c13986948d9326dc35489828d8b1a544ec469d91aa399436486c513b221d465986dd030a1a744db8419130624cc75c81071d8a23523bdc4eb04fe31da36cc10707651b264ed829f105d1b163f18875053214042b58dc30d7309e434a469d9b2a235234acd2f0b1918c60c286368b77276c2dd807b130514ae1df8ec08a3f0c8c77944af860e0baa059c0b313590ee62b686308167147c1dc89090fb2043c05989cb0d3a2d444bd83bd082a12d42578dce8a3f02cc2b589ca882f0a2c2198569077e09cc08784171eb23a4a059c6c5139213ac059895b0d3a2d441dc89090fb2043c75f897a8167205428586c51392271c52380b30b020ee4484857f0a3e088434a886900123c6c04c81a705423c3c73889290aca15cc295820d132e) (q (ReplayFast.packedGroup 6 0x262a458c8b1085210b445748b1917a10cc45848c99192231421288ba8f6b10cc21a87b487170e5c1c587ba88db157423649b797522b4c1e58bb6935f151c13349ad87aa14ca4d0c515169d266604c80fe92bb130425c8dde8137026c0c34781989a058a2f7c10f0765003e4ae85ee801b0034007811a8bdf1e042f789ae907705f441d4929985606140878e69082212d4494499782aa089413e8e4093170e5c22149838ab63a8a326c431072219324bdc22d022a09a22f8c45b103615bc2f8495b851e15ac13a8221128b1d146be86cb1b7d243e0318d2090df065c11f4815884a26fa27cc4f909e621ba0b8c1a902e11e1e0d38f628efb08ec11381868ee30d14165453387f62664077433f897e131c19f80731c4d148629984291a01129e2c7858d094e148464545ad885214cc2d6862516a235723adc29f1a4d1d261398cce8a6710a43718c2e84af14cc12b473b9dae3afa368c4b90b6d1b0e0cf827509ee085426c8d310c721b4c7a986c18a4e1a8a334c28904ea0d72255cc371c310c5618a83b686bb1b0c0cf857909b213dc10a858f0da61b2c63886770d0e31147218f071d5e3b94053835d1dd512062be8f70857f0c9415f440f8956103a19cc4e1067111162188c8a83e709d4145862b0dba30ac2ed858d0a4e1b02094c1290ee21be43ad855b102a19a43688d5e82531d6c3c781290832365439d41298f0e1e3c3b8848109f213ac01280290e9207cc18e877d0abe04a42f68591088a33cc74f876707ce318c07d8d450e75120603d8f5b0e7504a6138827f0df204a43a143cf8902195a094c025004e043c48783cf025125061478f2692770094015831b09b60e3419a49338282050c0334339804a00ac19c49298a66096a1e7c61f077a19a41e7490f8a4e14940128027021e04a460d861c902b0ef41e7480b8b1e31d47ba44cd83160634032802105d1004600884cc8fd300443f4438180220e02296c0110a5920060088f188593004416442e380220b8a1d4c01107511e660088cb48f2b004472447918022392a3c5c0111ad11e260088c408f07004466c477f8022329a32fc0110cbd11660088458857b004415e432980220ca23bcc01118a91a9e0088ca28047004401140678022019a242c5010d4d0a6614c84848ed3160c79c402f85fe00ba26fc4df1ded17be21d85ee8d4f15a435343cd8afa0f3215bc55b056d063e0aa818e8cdf0e3433741b18b0a06c23aec0351029051e07e81468eb3169c73541f389be07ca250c55b1a250bce17984a08eaf1064758475189e63e1230dc0a30c351d2e0aa8d1e80ef04bc03b42018a1e08021c9c4f507251d161478e8c84830554120473d89b63ba2396c0c507b2001c6f3402f887a00ba12ac4ad04a91c9e1eb8ab68e4b2c241b08b0e847f055411f40078bfa1944660800705b11c860628e028e3f009405185e68e3b017c02e84a28e370264287829b19dd1ba621b880a8cdf0c6c27a83688c7b079c0f28b6c8bc32a6454981e3153d11ee00d801f0235056e27681ad010e075a02cc0110a8e154c3178f450045015e31d84d516a21b5c20a84ab0b1d00ce27581d303b2056c0bb40319a5618f475d402f87aa19bc1fd402d979629ac1988bc2802300bc02b801100661c9a008c02d005e015c38e822100b2004413a84dd0ab233f401886e880671cf40198c6c80b300b40178057050e1c7202bc057005a1d1202bc0330e7a31b43bf8e830021014e7bb86ae805b178439e40118e7a11ec0198c6d0f1611ec017872d042a11ec3c1802f00a6015c02c84a5043a11ec02b802f0022061c396802d0f323b643c4849702fa2d8a378c4d106a51bae1df84148aaf13ac2cf422b833e08aa1dcc17d077112de4008aa715520d7c552448d8afa12da016c02d08f71da439e4055823a2ca2016c02d0f2100c60878724805b00b4246803100aa00bc375871d052a2b02018c5570ab6156423d8756805b12340178053005a00c402b84ed035608740eb448d891a1bae14886eb15820152375c55b0eb9123602a802f0e3e123439044e5872e301202ac75909ca15ac2ad802f00aa014c02b80590e3635b437544e58ad6156c01784e50bc21c746b686f089cb156c3a5447b806200cc272847a8e9715ac13a8e7e891b1234648402f8ea21d742ad802d0062069c09284d9005e32442c5874b04e23772017c125091a00ba3b4c2811d0d1d463c8890f05021cf22f0c2250bc11c462ee8cde8c9b17747ba440989b2163a09dc64d082100be3ca802f1b6a1c42017c9330eba1d1403d8779005e1de428685cd02761da47878710827724a43bf82210afe0eec2b883f302761d2c1918d4a805f1d4402a805300b210ec20483b5024a0e44143802f05421c42017c02f00662f045e483cb15ad24ce3ae8795053a32fc36f827f1f11020603480a30102186a494c55f1e09243e0d384eb1bdd0846020803d09a2131c108486998de35340c34815814e38ea402c5810b0a0a0a34bc4df0d2d20064008be106c22f7a400c36706c62f723cbc0690102385a3b1c447029d1bbe3ec88a88cc3099c08d4629805a1194231890e86af112c1ab4385870a03ba250c2b305b10fde17f839f195e0fda066c04f0941025643480cd012a200405885430986051409b85bf148e171204ac869012a03344f8844d0f3e1bba23fc0c91a6d03364348a9108fe) (ReplayFast.packedGroup 6 0x28245cf4ab3960a09245b84a1789b235ba435ca17170d0c2e185886b0325148604a82c10a412ac645483f3116d168e2d185c8955716846b245c38b862ef2554c3f30f9506c60d8865a93cf277c4f34aa7863e37524e7c50f139d2a9645683f3117520e67958838876713cc1d943af80c60eba551c1a900452a4e0b7823a916322c42df44bd897a369c64c4a7f969a29fc08e8af095232b6c598811d14d5082e1558bd882ff05fc1054a8d807a010c1bf4a85853e3dba4a0c56b1281258e1448f5283f307e42c686cb0d1e1ad624f86b484570b7c01141fd8456258a0fac1f503fa134a029c4d900a521363dc884c83c72f1c0f181e7152929865308b2495032b74536811d1665015602a8acc94c3298408e8ac8897b12f4267835294f708541154a71884e300a2bec57d1e011dc626c8f668e3f00d438f46e9886a1ba235cc0b70d7111661868770867f133c19f414d81fa0532132c26508b11b6e0ba86da8223009c08848018aee200250bca17179d271e0df83708f6f1edc60348538a76271a3edcae31672047453847d78de20d8c49844ab94fa2bbc55e8b1709561aca3e7c48909991ee63dc842f0852212a3dcc867084e214a042c6b30c1a17cc04247b78f721f3c3df84290f6d1f3e213842f0fad1ee63ed87b9086a1f3a53cc247048a2bda539ca470b02036c038827f0235296e1918d8c94b3301c6d68b98949313440b1832894872c641238bd88f9b2f641558b988f932f5c1558b9685330a643e4829312291f2614c88788f6b1f343da87b7086e1f223e6c7cd0fae10c43df409d813a37e433183231e91290674d8a41086a10cc4a44a4192aa10dc4c8421b94e6145453d4219843608640334079847201e432d4a3f9b120634113823a94730cac5f949319502296c08e8a8c925b24c44964a2f962e09245bd46b9993a2c4a335ca2f17d9199605f84510d71087e10f866b0cc928de14181cb047d28d605380ad153527f62238d9e93f702a40558b8e880b28d47088105080a27f435e81451d4e1c74101440593fa36d44fd86bd080a0e9c7088447040528d622383a694630a7c78f85bd0a8e356a517c367156528b65a58aef023a29f2515ccc5186520d641a8b1093b7021c4ed8a2789da06fc2694a1d823a047c53441d989da076250dc1c1047d286658d8afb0a2a2c4250bc51517b5284e27681a903ad1e1e3c38d8903ad2846582824515f1283e6ab841e941b151c06e4203980a2e5c28a8c168137080c04d4a078a1a352a31ec2151c85178631e85e1140e2e0a378cae714e6047459e44c1961a09245ba43c989821bc2010c021079101f6193807c82c3313c0b0823e941712ec265834e836b33dc4bd81b494130aac5bf4a0783d22d824edc5510a9e276a502c65b047215440de4a0380f61f12030c06500c12806113823e93fb114c1d34405862e128c030c061080927ee6cb82bb080927e60e48ccc93cf317464c49e389b2202a3fec27304f21ff231ec63d0bc127866c6808a897f12fc69649df89723cfa247c48f0fc9073652385cc837706ec0e6405380a61472236c4bf1839119623680b2832f3c3428e415d99ca0c5c0cb4045808a057423249db81ba1a9a04fc0af00de027c04e4197894612740cb8f0888cb11942aa40938e3e32a404949d98082064403349d78156028c55a49cd8082019a254c559095106560ca82389193065411f48b1826a0fba3d8c043060a019a04fcdf3013d1cb615a80228da30cbc716463b916223222fbc6b31ad6362a2f8c1050162053a2eac429085e25522d0c5830b0210ec2e3843b14aa160420e45358a96150407e810507d1148625d84cb06a5138e1b08e091b620bca0dac1b50045135e2af84e31d3a3392237c3bd0a4111b60928397072224621c5c3670e59094e17a835f0e5908c66028a7d06622f9210fc66506c60d7c558405580aa299203cc079046205944eb853f02ea04943ee85d50dc217dc6a88e5d0f6211bc3e240798fce05d44eb8165024a1bf42bf82270452151c10f87dd09ae01e43d887790f8a1f541de855d0be21f8428289cd0db501e64eb81250b4211b403c84d708b6170405986d10cfe1f541cb857f063a337c3ce87cb1e1e1e8427b8e951e0d01e627585a10b8202cc37e854d0aa2275c1138229044a067c12987a10a1a352c3bc83290f620eb41c587bd0faa01e42138b3e88db275c2d085c101661bf41188227045211b40cf87a10a1a352c3bc83290f620eb41c587bd0faa109c5d8446d824a135c22d89d702ca16842e080b30afe154c10f8c890c7218ec26a85f716a21f143ea83bd08da1574781853510361e743de85710fc2398c3e546d18cee049426b845b09d616842e080b30dfa089c11485510a9a0e5c78387a1034e14343ea84d309020ca427a87bc8b4308c42a3853f0da216824ebc2250f5106c677d8225050e06c42a3828f1be61eaa4e9c49d061631ac613479b856a318a1dbc30d076d06c614382250f35004600881b08667136c33b865906663d9428b49d19ba2142c2a18caa939f069c22f84e709a527362848d4a8d4b15f41cb831d0a3a1abc0c28f610d49272e064853385fe14ca4e4c34b1b05129e13c85390d96129a0b0c16103111a7634e8ada8277043c09d49c78976167a4e2ca79168e047457649c39bb604fc058806693171a2422041938082064c03348bd8302))))) (q (q (q (ReplayFast.packedGroup 6 0x2304094cd95089a3d6a084c0530166042409485c10d7a24346da890511d223ec7ba867f0d3e0ee441f4129824a042448a8109025223ec1df843309e6332436e8185186a23a2094c9050213014c0598109024a170435e8db502ee04a40a58511132104a60d18f5b114a04a41b689708347215c4b7850312e505de2e086bd1b6a09cc427811b94f62582084c0530166046c084898900f63d6a084c125023607cc279815503be0a0472e8177021209cc14b410989e617bc084892482ef13cc4aa85ef1291046e08d88ad12d623140a5c4d51b79046e45b856902ee0eec460811b029505de44a88a309fe0b520a5c2591131042613984db051616ac0d181a5071a0c6c2798569086e32840a586e1006a196449d82930212088c0bb42d5821e0c7c21a84fa852f2644520810f08290a4e65086e10cee197421b8569071a19bc5af814b05aa085c2e9808e84b309cc1458d3a83e704940f9825910f209cc149425984b209cc20b4259883209cc12c41f383e621e43a88423052e218c18e8e6d0cfe2d4432c86e3074a0e3426f833310d90e967a18848852f211c42b8855063633ca0f9c75103e609cc1d241f384e60a5c0cf840d09b616ac0f98954881b2474206892483e7043c18e81f31cf510360878297033e121439d8948874b0e9426d8215088a0e3447286ad0a3612544728657033e391c1608ce5081a1aa426f89b2881b25e4206897e888b2564354893c8847210c2f78840882f067c520896b135226fc7708289077e3b4a20ac31f096509666ca8258881b116c24643a5833e246c4938923021e0efc18f84310d8d0a4e520884f10ba218c206852a84b3290461e810f118107ce291841480a707cc029891283e7014c0f980b304b2169c1d28db51d6a269c03d8d7b12ee247c0878292874b02cc12c805304e60e9443b8125079b29ec4ea43a58eb2261a1ccca7d1776048c577425980a609621c7cbb9174a2ecc17f813702622a740f88b2c84b327744de8273021e0962149c2870061096614989a680a702cc0f98259071e014c76a85a7082e23c2029c38f0b4e014c6da807b11e1014e1c7835b04f2049447d88e1107e24143a387431ac213dc10a831d0da61b2c0298c710cee1a3c1cc84230dd6125477c88850bf6122c6ba890b1ac639f4486438f871e3ad41e6838f1daa023475a83a4882f3e2409b8e1287bb067c144863c874b09dc0928417050e21640cf84f7042a331c667438f871e11146f98565054218cc13b812508121b4c365869f0d1e31141ee8ac10ee626d4278814107490f767688924879b0f74092438f84ee049420486cb188a3b44667886285270a5434042598b1209644d28911082e261212cc589122a162430b81f30166136412c83cd1329096612c8eb5052635843658c451da226fa149c38f124d096612c838f10cd09660cf829304b21dd428945898b12256c47c828f1206090e13c84330485162626c8f7a8afb15f43a286ca8afb13646e0456d8ad223ea298c55b11e1129e2b48433077e129a294c5291e5620da294c569199220e21d2c09902de069c1d28e7106fe05e42c4451384ee067c144825913761ddc1ae425984ee0efc087805704b114464318503136913ee13984b3881a16a40bb41c5838a0a2c02b86b718ea095a20ac52f0a5214c4259841488bb09e40fc42438cf61b320f9c1f30486244c22e89671346239c4dc445d88ba0a8431989a712d21e3c4de836d13a911764d384fb08ba2194428872b06da21ca22ec28908b913ee319828508ba2194473885088bb09cc0cf8969137a0efc0878ad28487090c47d8445824a13641e6899087bb09dc3b5876706ba21721e6ced11936348a121c243024a136413c88e9101624121c9cf7502fa16ea121c1f3024a136413b8393054218cc1e6880b136a090c4d888c108121b4c34f8edb0bc90f3613b838f12a90e4e13b8ad704ee1a3c6228ccf10c63dd4427438f877e043c02b8ed086db0b5c27d856d08ba0efc218831f15c619fc33e865d0d3e19b41b68369072617941ee8513071e396c1e6857d0bf6069404742438ab214446a7869a83e707cc12188ff132a26ac13b89a515ae311476842438486264c4ab894b09fe23f414a856b157616c2121c243131e23e44a3827703f1090e26c844511ea090c471444584ee11140fc8990888b09dc49f82950ad6043c47b41f383e611144b689171382239e26a8ae291cb31141448efd0ac5111630b896b024a136440589be882f0a1c68541f383e6244c1398957081a105c4de41f383e6111426c84f31ef2332465088e4888b239c4818279088907ce14582770ad234f450b895309fe07ca50bca17170923de26c84f3170a33fc36e852711ed2b8e218852a84bb156c12e4ad78d961022222c56909fe1112361c2890d8502e662780b895a710c476946b18d623aba12bc2571d8d0d76144835c8db31b6476241f1814e07c2008c32300212b465dc8b0107aa2ef2564c28f17ad12ce2bf84b28a57043c2954ac1877e3d5255dcc2d1da11a0e26e855919fd135634184d51da124062878eb68d8f0a24363439584fe35ca0b7c09902dd05de14589010c4905be28782191a99046e1458f26808b0a0c113816f047d00862c080710696046c6728c610e9605dc0108044843700241514093872a24c410d803501252ae657e824916cd2ad61558b949413) (ReplayFast.packedGroup 6 0x1f5c44d410d82f63e24455887d0e6a1ccc1ae88a6807300442ba85bf099218cc7878f2107ce0fa401c8d97099a154c137812f0bc1042e7c48826807300442ba86331e1e0a0c0bd8f211b2e2822010c2ab1d79004601c80210022042c0bb8030821700440108091024900e601c80210022042c141829f1b6a024414982eb17b1042e01c8021002236d4048875b02f60a4c45a82eb117e220c110810c804300440f6843b0dce0964085827304e2160c01088850dbe368c14f8d73148e3d04148c1ab09d6277c25f84d280430044085827300420a7c442402183da10ec0858ab1074e00841548bd080430c8409780110c66042c13880211c0a0a442a38c2108f500860f6843b0dce09642c98321002218cc0858271196e13a40a582730b060a5c4bd8cf70dbe045c3f48f170ef2368c01185470aa6279c1a5802113a60afa190c01103da10ec3738259021609cc13883211c0a151c134888486430e5414b4259821609e413881ed002205ec45c829f19ee1b7c4618633030e20c421283ed11a1042e12c81ed02160ce445b42eb917e109445a409f816e027c0a780fd027d0a5e441887f10f619344404293851a20b2148c38715ca0e841754259992e07b2111ca31006107b600880b30b8200e20cbcb2d143a2b520bbc27f0eb50046008817682f709cc13c888680230044059822300c1052e025896482770474575410d877e04ea085c43b15620e9c14b40118022235c12c88c51176042c449864d113e0eec419821509ee13a421d863b0b0206ac62d8aa5051a234c220817d0d1a1a2c638818503da12d4348410b884a0e5c388401184b210ec2c0863b00221ce439b88b5115e13cc2088897021620a414882150b5a173c370829307360e74638888b09d606ac62d88b31142179c0be846f1952052a085c63504260eec44584db032d004621d863b0ad2004445f83bf0a721a2422083f3114d004621d863b04b213cc61c86e10dc631c40c08011065a0ecc6798f810882110c086810b096a0c841fa839d07721cc43978823052208540bd81ec877330e43718181065a11041f984f319e612d432686e118e21604274828f112a209c0d5821503da316c0be88a4865b20ac14883b8802330e4370867709e60964196864d1f022244274801111350cb614d84f3051e0cb431a82131eba22341ddc4e900210cb621d863b11320e441dd8bcc832f0e5c0cb425984b222ec12c88b504b210ec279887f0c7622bc13989290dba0cb2208c39108861a2c34481850d6910364878e52877702fc42d425984b210ec44488ad154a18ec78a88c484b310b412c4197832e110a12cc56904b2220443e83bf07e614e44c5425984b20a2c1dccd0f11450e965fe8c00867310944604053816600c4029829f0b82384a14bcbb7181e166c6054293917a1b8a111c223048611343bd424384fe1134098823d0a7e3c5a111cc81026230ea0f9c133070505e603d88ac80a700c40f5829f1a0e00e646c81eb00a600c46e88547053e3c74083829f0b4e37442a185650a8e14dc319850b06b6274461080391182233c13c8585024a102436986cb0d3e1a3c0bc83bf0dd63aec18c884513f218d20bcc12510ba18d438d8e9902f231ec4cd40399182224413c84e1063a358436986cb0cb21a7c34783391d76104c375852f07820f0c21c868503e613f424081a1033a175c01d8039196107ce375899e83d705dc01881a59a0e04c476241a3803e2c4a0bbc8d911b6230425388b6829735d40f540538062014c14f8d0711b2014c018829f1a0e00c4029814b02ee1d6c13888b7024a1364405889a82ef02cc01880530296169c0bb807b12e105de09284d9034a226a0a5c29f1a0e2302029c031029607cc14d80531a0e2372029c03103e6052c0298223044a1afc08381770346252a0bbc1f30062014c0a58223044a1afc0838957077e2a9c11281768447052c45c805302963dfc44e41f38296014c01881f313ba3d3c4ab82231296217c14886250dba0614776863684473d3c36c41f3829623740a588b900a6052c7a786411139069613c880a8297014c2e28031034a052c018896b063e09ec2ef8ec5020e07cc4ce827919a61b2c3478a41082507ce2188692834b014c0d288bb113e235c13c89e2834b014c253845d112d014e4de89bf00621714460805304f2341c13d85df050a2ef40d284370dba1f8c4c6405384f2341c2ef82850536014a0d2c4ff08f1068e3188957093105de35f810712960efc4ab841116a21b8c24c414b84f207e468385df050a0a6c1218849128614042b5868280a724fc42589510a0213742ac856919fd00c60598053006201842e08f5b11090186018810900a602cc47d814b1eb6220448a81a300c1052e48281770296068e7a4831919e613cc092417780c2052e03d88f280c315b42198061107a23bc2808c1f110a3b9c46f4061877e10cc2b684f30a521b740c28c73110a3b9c47040318166042402980610a1617042de85b7050a14dc0a58d110b823d6c4c888a1077a00c20a5c5c10a1616dc29b8d110b7a0a147ad88c1077e00c60878031112101860bb80b300a604240d281a3029613ac771893708320e8c3ab8ecb151a115c030830f1c650696059817700f6068e4c4817782ee02cc029814b077a043c092827305163b2436e8ca482ef02cc029814b024a13cc2f789708297)) (q (ReplayFast.packedGroup 6 0x6ac0e88a85119a0cfc26984ef04e20a1446d88a911b2354c365849f08f1048e14b8b7c81af035c09a812d1ae6004406b802d026a3dbc0bd80eb85522e9206bc16d005a048c105809f01ae03ac1cc40d7805a32dc0f1409f8022050c0a0802d196e06ac0eb893503c604c40978117022a3d0467b8267013e07b429f85470c5e035c1f7420b824605b4008844708960f9c0eb820b026204bc08b811519ee07b4171809718d6151c21083c904cd082e008816d0246111c0d5820a83af06ac1058131135e075a091c02d024605ec5dd4197868a3892091c17b002205b40168259196e065c0988b01048e048a12cc447028632dc12c89c917722b546f88baa84b3111c65b83e7008610841a5834d05d604dc1c08f6f04b2288c01942eb827e0a14223844b196e22a421d8421065e0d2c4db82eb06b60e3a175c2971e1e1af41754305841604c408b8cf704ce09be2a3809684170f9c021826e82db00b4008816d1e1e1af46438f6f150a04d409b8283060905b60b68131005a236c05988c108521f320b6c16d00220a0c373802d04d62e645a6820b07a204d414d8b1916fa03240c38d8901de05445ae82d58c26189c0b3416d8dce052c0168011061605ec16a812d026204bc08b811519ee30844348547040e08ac0b6430b84d6170a182c17b05d72c0454e8bbd0492226c5b58367099a2eb216ac02d196e10740f142c997b22f4c21e8bce857f145460841e395de2d2c08f8bba835f0afc5c740ff81fe06ba091cadd14da048c5d2416d948605b40f18b8716ca07a454d42bf97162a6c5c484e3165109be6e2826e85530a3c46d416d909a1ee443040d7810e05b406b426f87d205e42a9878284d7230446d8429016507e646088db113607e446c425991520a5c4db423d87ce0fa42bb82e8805b32dc016422d878e08b406e422b8046197c7c541ed951a08ac1bf409787ce010c3bf403385be025c0ff81a9052100b6019802d0b9506d6134879b0369075e098812d013e0fa20bcc5370a7a0fa206cc0a706c635d2016c1ed005a00cc2e285ed0022114c22a80d905ba0f9c099837f02f103660f6802d0066171422988a9002212c4154823d0a6e14f41f4812d026a1a7413740d78ef23632016c4530022035c1f3804303ae0b6c49980330b8a00b40a081ed04b209fc0bf813701b105fe1f382df05b6010c09f8a3905460a4428781a7043205fa12cc01103ae114c06b83e7008600b440282590cc60dec1bc89da84b300cc2e28599100a050c22a813f059a09fc151851f1201090e57982491641075e0f6843b08aa114c06b803300220f4414b8c0315da302c58a80c50a65035e019802d03da04d406b80d984b22a4206bc011100a115409980d9059a00cc2e2859506fe0f8c16d813501e600fc016814103da230401985c5038e09fc0b780d704b21784598810f104106be0d3815903ad036601981ed026a096406c417991360a5c34a40d9852e2f52016c0330b8a114c008812d07ce00b416d81ed05ca010c0988141048605bc53a8259031a05e2016c12d0022036422983e7100a11540f680330b8a16542cc8a47048600b47128c6b1b363dca016c03301b204bc098845503da09641ac802d17962a7c5ea8363123105b60218e25060a0ad43d88c6b059e0b2424d816c81b30044229812d07ce00cc0f684550282050c098812f01b20b7c16d8d8314b6072c2e285951cc209640c98179960609245b640d987ce360c06c81c705a6041c13885c50b2a3c5c539847b0aca15dc63582e909ae3acc03281af04b205e427c862b0dc21a7c1358f87104a0b544604297852e23020b6c16d1c7d027e2a983c7013d02d605a866a852f226c21a88da816b0d7c1b18aae80e702d403942938616122438e41599a9a0564103415b88da13b40ad8a130e5a0d4a148c65f0f122834011426f95b2047c597407386ea01ca135c90d0d563cf440d883a84b3172c147807b131107b601981e1889a172a0bbc78103ad05c61b18aac821b36240ac836482172cac567811d14cd03465238290813f01c4330409385fe08ba01cc2ff07f500ce0088f0f0aea160c01c8e210a1637441428131026e04d404f85c11b46052c373879f01a232dc6ce83e707d20b9429e85530a9e0f1c0c584a3006616944608093081a0dbc5ff84d303521e22049c2710a160d6c57283831492072c2608ebd1262024c10a81e1114e220c76e888e812720b40498822806717042cd8032813f004401c85751ba2027a068c4e9081a1a62019c41b15ca0d1c1a08475006501ce18383b48073004478785750b0600e40988137026a16d408585c10dce1e7c6ce83e90a7a153c03980d10b32043405b8eb7144e072c19d833d1a2a1294460889b0166109c6018b590722232a086c5751b3a0fa41e385530f3e3c8465b86e71b4627143c38ed9094a05c44008bff081a05da068c0d10b4901ce01c829f0216170400881351b3a07b42ba83e90a9e1b9c0a58f0f1b4616d42c1859b0b2e106c0868d6500e606a43bf41ed84e62212086c7871572230444d84270165042e01c829f0022027e78785a7021a042a01cc0111e1e15d431985bf007217046d186e70f3e32dc6ce8f21025a04cc3cc809f13be166c0f64039802215d42df84c90c663c3c2d38cb70b9a113422a8453021600e40968133021a09bc1358b810bc2071c0f6c9c502ef) (q (ReplayFast.packedGroup 6 0x6f604381bc8377021c0dd422d810e326210dc087067d083e0438e30836f021c0db420b810e1da2102c08716dd002604380088403021c1b841f7810e07da0ffc0871c0d036e04380da83f3021c70641f3810e07fa0f6c0870481075e0438db883a3021c6dd41cd810e2de20e4c0871b2507160438264819f021c06741b9810e134a0d9c0870aa9065e6528124830f021c2858caa82ff159c008417b9b8e04920aec15d102505de4ad87a882df0c0c417415d821e05720b6cf89101105ae7c4898682c701ec3e3415d84ea07120adc575116104e60518796819b136c35240958abe0572043c087039a0332043c08702b6214c04a844f0a86153c0b18138812b056c04380950582282c230845f0a76127425d85a5147a292c527816b0662279433189f1059a0d8c0b681cb08d105b622f895e82d7118422f892d1256206c497416382c63d342574163810e292c230845f093a293c52285430a9e0f9451983d316ed056e066808708c2117c24e8a4f1bc63e0c2e2413988c2117c24e8087012a291452789ff0796378a066ca53010f021c026804b0ec621d4043844d07d603340218041007e11843af8354810f291c20e844b088e291c04340dd826634e2043c16f01ba113421084cb01fa130c2a185b70876021c3538c5103e603cc0ad816281bb04e422680dd0e7e025416085510cb61bba06ec54f0a860fa4261844d0b6e10ec26585510a921184231853b01ba05ac10781eb02c6311c1be8d9719b5058e26185430b6e058a0adc0f303d504e6226816c81bb153c2a183e9098616dc367815b087602542a8846108c6037431482cd05de1d7c0bb8921027227bc4f689eb03d603141e5867082ef025416087d9127105be290842082d7117c230816a82db117c23081c702d71274364812482c71ed452b415b812a0bec17e8a3a82a710b4217874c82770f2c073413992421ba44f941238022051208bc015009a03a2066c051019904566c48a01030d0436143891481db35ac6d7409f848e284203eca7702762d0a02cc0110fed00e63fd810f102500ce15f8c00805b0ff41f34011807200b400880591ede027c65b807d006604e40978f6f0832112c22380ec8067027c01c802d00b201f465b80111ede04e42758f6f148e160420c844b088e00cc09980ed86fe389445482a915ba2f4c1e58bc48067376c09f803307cd01f6016801100b23dbc14b807c81d7071c3e4409f805a004402c8f6f055209ac5ec407d85522f6202cc02d007204c461d8137026a291c27585810022027c0a0814301da016464382a30402143c75b8a2d088e112c1f3817f151a0b6c0334059807213ac016809f028203b40a18011026e04c409a80591e1e1af463c84c700fa33c42cf824b02f20c2416e82e9126a0d3c00d808b145901f6223844b07ce133403e8b7c81af009c0158ae080fb20d444d83631516092454a4059807200b404f814101da050c0988135022a01f461d82a3148e13ac2c0841900b23ada04fc02d007204c461d8135148e13ac2c080111b3a05e42cf841b013e321c10d409f802200b46ce879f026a027c2ba86bd1e41027e01c802d09d6004409a8d9d02f2167c20d8cb7026230ec52382a3016604540d38aab00b308140914039802200b406b8a85013e00e462480f3007e01640968133026a3c740d9854701d6071c130810d022b0a5c53f410d966a07b4228878881d7035c01c8135025a35ca06bc02d002200e409a8f6f02f60a0c075409f8022016401c80f118d100e602c802d00220f4465b80390506071c5428153005a004404f8cb700b200e40e08283119a05040e481b9038e02f4223844b07ce010c06b8131025e098c08a8117021a0b6c172816f02ee07b2086c039050600440168a8504e207e206bc01107ce010c0e081c9037200b45428805045a29fc14b81ff05b60b7c59a813f13b2008c12f8162813f00e40088283005a2a1420e80d6807332dc02c80110072043404f844703560c12086cda31bb20a6c7568cf719da045c1374039996e05ec0868011005a0f445808ad50d66185431f8bbb08760f44223844b177200e45d9410d80b200b40088da319960c2a04fc02d013e0e6206bc8db118202cc2148c1480b300b402c810d01ae31240968a2c81af043406b8283002201640168a8507a232dc0a9c07d06b628b409784aa821b035c141801100b200b4542810d026a04e656488da821b035c0e881cb0506004402c81ab005a2a14402816d0286050465b88cd021a0ff449a802d00220f445ad8aef162e2e5c6028029006e1acc05686130c22189c09c815306022dec0c98c16821b0044016845707ce065c1d8840300fb0a5c60a405981ae0a0c008802d02da016403e812d026204bc08b8115150a112c22383e7008610840ad810d16fa05ac14b407d80b205b422580d7050606ac008802d150a01f40798c49026604d40d98a7f052e2cd40f6407d80b205b422380d7050606ac008802d150a0f9c0218cb7045a29fc14b8b3505be0a440d981370086112c210829700fa056c0b5c2db03da05ac499405981ae09c403f8059020e049c30e86230d1e1b5c46088a91306236202cc16d196e035c2238011050600b454281d701e604d478e81b30aa20cfc21088a90696021c5f38059052d075e0b6844701ae0a0c008802d03ae04fc78e81b300de09ba0ebc8050506) (ReplayFast.packedGroup 6 0x1bf438782df0096010402780b3021207ac14e8205089a376c10e80770e510b7e0a582df08a60d06021800d007a0dfc10f8752801b1c4c1a086fd009a012c02780510022376c683800c86830d04026804b1a850d0637e804d0096010c01f814b08761144225845507ce01840a2433d8eca0cf43a7415382a602ca14ec29f021109b613f826c8423303c3108bfa840b0a74108895d040905c60b88bea867f010c01e803f160e0d8c543433d85ae1e1219cc72717dd0c2e03d876085db13d47af40b5816a1a52172c5c10d790a361468287107d0ae6247827904e6244a157c59b012107b636d828103d908360cf8124838b0a1c11082751da2043c0e2419f85720abc10685a7033e36d47878f8912fa25c42548974833f142c15c82af05ca08540cf42dd86460bb2106c2dd042a084c10682e58b4e0b940488c8700a61e82172cf8910b108362858db505423c6c04c89990c66173410685371daa3a7c72a42dd85720abc16e86cb188a1b4c33b827509b23a2c28c849509160aca16ec4d91b7d067e13a84d90afe13dc0cf828905ca162c291852705ba258c04686390cee1a1c783831916ad0b960cf84f70afe1b4c3658c710cee31147218f071dfa02341c48ece855f0b941854255855e191432186771856095428c430b8616014c3f2432d8e92330c761432982aa1e440d9432189da06a40dc430b8a1631e42d3816a85db13b40dc42b985720b9621d85b885b315bc10a8cd705ca325425686b085730ae42d388f11f12321c02987a885730ae42b3829f1c26169c059801114050ae614f82b880ef077c03b85e0857310ec32342b38fee077600887a2838b33ec2928056835f0d2c35c413b84fa2c8c2758d071d8a2b7c0e24017802e0ae2041c3d1074d018e6db8d7480ab0d0420d4017802e2e62017c0110f41005e1858afb05da00bc5c9830b15f6005c02a83d107b22e2c1848c4a80ab023402a802f1726018c189830f061206ba031c30b15f60154594802f17260414196801700c6019c49a80a1171e0d8c6ba85fb0c1e1acc159406380aa0c2c57d8b290192010c5c5836700c6184419440638bfa194470c8e0905e629945c782d9171101560178b93064204bc54d8055171e0d8c51a802f172604141858afb065a005c06282531716010c184852d1c66299470c85fb0c1e03bc1e8840080ab04c45c3802f172604141858afb065a02fc18989cd049a2d92017c30b15f6005c1ea8055165204bc0988a9b0276040456686b3005e18343088b8f0be617f4041806314c9020e5c38afb065a005c03480a31c32186c126835b03be2d941d7832f01060454008413b80aa2ca4739813a80ab0c2c57d83d503d22e3c1858afb019203bc3068603017e041c1f880170f3e242402a8acd1b162e5c0ee833186820eda0f4c3d5087a272a09dc131170e04bc54d830b15f60f541f8832d159a03140178b8f017e04ec03389cd05be2d9410381e90e450cb600b86e686530c2c57d80ef07b22e62190ce0f15990bb654d8137048e2e1a16cc017129d0ace6d28acc80ab005c176805482772b341788313061a0c1c5c98b8917160acc1b383d305b2193c301813a8617005c1858a9b01fa0ae40a780fb025a2e6400b80b7017e299402a8b8f0bc62e5c197841a861703f446342b9802e052209cc28f137d01c646a8cc0802f2e5c00b8447172501261b18e34802f012457d80fd002e04b46184017802e112c0388a65171e2e640248afb01fa04e454d80b10266051209cc363027101c6594804915f6112c5c782ff1732287c0ff8001153628d41b1806d198217ec15c8320802f012457d844b171e0bfc5cc843b143e0c2c0ff8001153628d41b18071165201b40f88cc1065e17ec713801716260c8656680d3804e17aa038c0d300e204b408c430b80922bec15c8055058b034c0968d1a8573012407d8afa80932e5c2238b930876012459480c917320f541908533171d073e00d82b913c101260248b9681b7036c74740499ce62b341628b8906422e3c21d844717322e4c1ea82ff00922a6c51a838b0d662e2c3088e250ca60cbc72b40499ce62b345c78a1f016204bc10780770ac22994287835b13f601241978ea9039d012617f8027006e0122162c2c11ce60b140ee8447172d0b161908b8f065210ec50f832d058a083c53289fb172e111c5cc830b17250b161908b8f065a0ca417d843b153628d4162432d86b6158454d836317310ca619783311e822992031c06305db0bb45cb432188962e5a185c3d507ed0c163928a8885770a1415d42b78e0e0adc3854301896e2a0c1e58ab685df004421d844d088e0f9c01882231ace07aa030c22300c10bae18b8f6d00cd0b9627e817d09050a460c8829085c7125c48540ed81da1aca16fc03f17c50b761448a2b12c50b6e63f84de859b17046da406180c207aa15fc43f0d1a1a2c33b8185081e3c1a15dc10708dd0aa661585db0d82258a14bc14b002231a46d181010a1e08e432d854d0f2a06da148cd890ef90186008899700c10a0e436881b10e109be0d68aa2800f029c1b0800684d70a1c3d540238652141c01142678cd200d41ee41838336132426881831c85099615d8d850e95098e3f087a90f7a140c3e5426192ce0854428417b8dba176c0bd4087810e2aaa12fc087097907d604381f484b3021c4e3424b810e3ada120c087144d)))) (q (q (ReplayFast.packedGroup 6 0x2eb406f80ad002e079c052808f00e217ec17c8605177e045c0088e00815b27641228b6a80e3009c54e806d0076320a031c2c5165a01ac1ef8bad07a22ef45d982f500e204cc0798a9d014e382427180630bf22eac15885f317762c4c4fe8ad514d21b447664071977a01ac1ef8bad17660d7c17a82c500760f4407e8cb91a72035456a802700e2053400b80ad1e462eac32a82f280e32ef45d68bb306be2e947b7826900e238741bf4071900e0a543fc406b81fa03dc694846b165a0764534806b01962b5450e80c3177a04cc54e80a300e1000e5de835b06ce000c5d6407181661f2c215842500e1076605b80fd029d075608980b3084a1f2a0b2c2c5165900a656a802902ca08e470086ed1a31074e114823a833b112c5dd419b804e0bfc2f4417d88aa36aa0b1cd9108b1057e33983fa811b0ad424383431c5e12240af8c130371018e1b38062811315d479b403d80ee069c27681d903aa02240b9803c80171ef4005808d0fca1f9c22487d4811b002c0f6800b0fca002c3de831b09ea078426d8579011a1f140f78c910da6196433b873d066e1474160807f04261f7404a8a510d0e1f540cd8f8d020e1e742738c6d1462351a04ac5a7140502363de81e1065e0eb404687c114e225d2046cc910d961a3c0598f030fa9002e04a808d0f7a0c6c0f0800b0b8216443ee87c50aba05f417287e08017025404687bd063613d40f080b300161f74199868d0faa109c221400b8166002c32c8f690f89002e059867f08ce116c37d86f909b61e740b186ad033a3c3c3d087d50ac6109c005419d8f96337c3ea416389ea136c19782ed0a2e3c1c10989f50f42141415084eb1d41025604687bd03c21f9c04a80b303a61f140b187dd1ed219643468c3e82c70c6c27a83330dc211f204ac7c5012a17b43ee845b0fce15ec18d84f509b60b0c1e7833500fe329437084eb0cee1a1c28e819b1dfd02563f3844d0faa1f142c88f2f05b61f72046c19d0f7a07840b1859d0b3608146f287d5011a1f9c21a8c06811b1f143ea859b04e20c6c27a84db05ca0834668867f0cb2197472384df06d60da416087dd011a0b4c7858095060208d465b420d8fc210c43ce87cb059a2a143d08a7b0f5108160b1859b03c20cbc1d687b7055e02ca0b1c16301660cbc1d687bd03c229c43ea416382c607f62d3814b0565058e0b1855683db0cbc21041e1871a1ef20e9c0b3085e1ef20b1c5c102c5072606489ac836b22a40d0c11b029504a609482b2833b05541594199837e07220c2c0b315521f120bac155091605d423b819903a503364ba83a713220fcc1d2400b89b60e5c78386af030a085427b831d019a31cc209819d03420f041e1800a82fb125c34b417181fa32120a9c3910c12109c2ee414b9b2a07847ad413b84ea0aa208dc1551a0e3d6c14f813a823301040e6400d801a0ca208bc00d05d50426006826e8047003401140d1801a06d2060c00d045502e6006893280ef003410c4067801a0ea2028c00d0f29013e0068790809b00341bb404b801a197a021c00d057901060068778807b00340334015821e136469186cb0d1e311412b4013802600542e680111e1e10ec01882a11a0d00560088567002608344748013041a005401e804110a209840fe40418026083400a803d02360714425403d8c660a8414f85050ae6004c106896911d21b0c427401584f209cc4754013802a18cc14f82a10a0a15cc0088583001a13ac14086db03da004c0208e79007a1e2a020c00d0646316c190803d85c209ba009c8e90026213a00ac5c1007a005201fc6e70f3e128a01ec4f102fe004401e8d95050200fc008801300820a1c1108273147e213c28582550426010c24e871d18da3d1c18a831080872da45d1813504922bfa020c49509160a0a01fc011051a20fc16c849509160b8a01ec17f0b060a842868f0f080a02cc00884eb0502352c01f803d11d100fe0d38e7100120cac05c40158b8205fc4868015054214347878d4b080a02cc01ec273050e00446ca828117422e743cf821b087a12fc5cd829701810056438817f121a004e139832c801b005400683410b82052a006c03f02961bf416f87090022055401e8043001a0dfc00a85810096004c0278040807f00542c0803d008600341bf82df0dfa012c009804f007e1c1400881550082052a01fc00d008600f410f8713009a0c2c389804d0f1a02cc03b803e809b328436e8185009a3dd43b7404d807a010c00684370dfa00440aa80150b020dfc16f804b0026013c01f80418876042413e8e5d1d22022c10e80d0807f0b7c02680510166101c01f4015807a010c006837f05be1bf4026804b009e01440208153002a07ac38287150e2e1a8438540158dfa0b7c0a9803d008600341bf8117002a05f43844117807a010c006837f0ea5005602082df080a124c37e800d00860054009803d040a1c5438684d905ae05c408b82b702322a0c08f8b3a82e30034021803d067e0f540b842058dfa0b7c0a9803d008600341bf817d8022042414e8d0682a710ec0a5403f801a010c01e803f07220ce41824077887600f4021800d06fe0b7c0a9876d08561d52020c03d008600341bf82df0eca1d3c10f8077087610ac2e4803d008600341bf874f007e0c1438782df0082124c19e878516e609340be8aa105421ca203bc03d008600341bf874f043e) (q (ReplayFast.packedGroup 6 0x69c0aa80af023208a40358101019e053c01e843b00ca011c2bb81890476070c104406b802208a432d40698042198c27680af098a131c28681ff005a04040a085a303c500b600884ed029e00f421d8c5f005a011a031cd0503f60eaa02fce21053100a60108137054a075a010c063004200a406e813700be2cc2031c817004100a60148021016204043fa402980aa01ac0148069004202c408086c5028a053c008843b02aa08cc023806300db15042a583e880c7040405881450d8a01840d9857700da0264031818c80db040403081b30aee0f9c589801f003a3a941744029804202c4080812300d600a40fd8290805300a40908a0880d701540358a7916d901ae53c8249160501a65eb802101ba091c58b4063803a2c4a030c54503f1017618b81928043008402a806100ba04dc1238a9080bb2714058814900420154030805d0de2115451640619586047452e405d828a041403e82ff029210ec0e4404780223b140184021958a297c06f807f023a00840238a9100ba017e1238af280bb008402ac0b102661b92023c13700c5008606f807f004224c408e805d191a2bcc02f80470bf6183c02a86b300fa0f44574845308760182023c0df00fe00844e2811d00ba323457989311c32011c3eb405f823a01fc06f802100ba32345798249164224c403480a31c7a05140a4810500fa01542fd808f00da077c22a818b0d7a0a9a02ac11d04922c84051803500fe037c013860f1c8a1acc390805480bb01fc06f893100d2028c01a811d004e02f405f805d1d7a1bc421d814300d62c8412181e501f2186c1e885fb00be17ac03e82f507be1f6a035c0df00fe04743788931014600d4013806d0bf632a42f58ef900d6397c17a8b4915e601f43ed83df18b101b603f89311c321f5c5a3406b814600d408e807f01be009c30785eb1df21acc17a805580aa2d2202ec07f01be02fc378805d004224c403480a3006a04740138149138a004409a87d715e6090c660825302c217ec3ed8ef909122d22010c07f01be2a44498806b017a0082035c0df023a091c57980fd048a2c840518035004e051400882ab164e27640c882f1022a077c2e8861a80c702c471e814501fa2bcc12482471642026c548405f81be01fc71e8eab004e03f407a87991d4e007c3788ebd0336024c2f983cb14de0b2c1978e7480ab1f6c1e88c58808f037c03f893500fa04741248b2100d2028c03f80df008e184430585fd011e38640ef835b1b122c746ff871f16920bdc3e787da808f047435983d5168d00ee1008de88053298c1558a6a8007017c0238a9d014e2ecc050803b00062c040148ad515a22eec2258062808f017c02380a100762ee40018b010052288c02a820f00de198c5968bbd15a22eec1a38e2917663c9421e847e80ab017c01d8003160200a456a8a6901562ecc568819d00d604bc5968a1d177617dc02a8f2480d7017c53480ab176606740a44063818603b202fc03b00062b4402f8003160200a456a80c5004e00dc673405f80762ee417f82fd06060bdc5d98bab177e2eb40018b01144609240468b6a8077018c49a8003160200a456a8607061e0c245d6803b01061aca01dcbab1766000c58086110ca2192c5de400785ea001a014c02901962eca014c0291ce62cb405080b1153a00ec0018b0101922ef456883630e3203ba01dc02900be00ea014c029177604043b1402997720bfc0018b01006e00a453484710c1639cc59680c900d500a65dd8003160239cc59680c9035e2eac0148a9d0eba1844035cad101dd00a65dc8e730052000c51181d7026e35cc5de8ad10f9610f401840299ce600a45d5806b17720bf40018b0107a22cb406480ef0c2a18fc1fd806b17722ef421d843d12122eca035c02917560f440018b011ce62cb4064803b06120c4c5d68bb3177a0e14325402980520c3c01dce37177500a60018b0117722ef41f382b5177637ec7398bb303d22cb2001c0fb00062ee40368bb305fe2ef421e802900762a741b1806b025a00445968bbb03e20cbc7ad8420807700a456a8a2303fe00ea035c02915aa03f40a280b7007728740b24029800601ac1e88bb900da2ecc17f8bbd087a2b541628b2d018e19c4792807108ae00a4534834b1c4a03443ce4029800601ac1e88bb900da2ecc17f8bbd087a2b541628b2d018e19c47928027015602b4711832f1c4a2eb401d80290cea2d4c2398bbe81a32ef40368bb3175a0d7c0358003026604d4068837f174a0a1c3d240ad8bea000c5dc806d17660bfc03583d1177a10f40af407180062ee40368bb300e22ef2036c06b000602fc0ce806d165a2eec06a80f316262b5406180c70166038c0728605015a37ac53440e38022356420e40d5833a05c2065c19d121102b65de8133015a2a72036c19d017e051a035c0f908d62cb40018bb9177a04cc09a8a9d1bc22b545dd806b00e22ecc05f80c300da2874008834702aa283a036cad5018e01b4072860107fe0752061c3311e4902b603685fb0c323864213811280e310f4059406b9776112c21d8b2d15aa031c5dc8a9d17660bfc05383631aea07c42fd832f0c0a01ac00880e50f7a3c94712837e80d734cc01880e28007000c031c4471775000e07e806b00c6000c0798c848007018c1628b2d00d60f7c07e80f5026604d454e8ba5000601c45898ad480e32a7403680bf0626) (ReplayFast.packedGroup 6 0x2c5c044813517ad00d67b7812d006a2d2a044c2851ede02240968b4b006a02ca044c0f10876303460a843d1ca63012006c00d011102be006819e815b003415c40ab801a2772054c00d03d5028e0068a368143003430b409f801a172204ec00d11d5026e006894a812f00343f24095801a269a03fc00d122501e6006841c80eb00344de406f801a21da034c00d130d00161eb800480c7003420f405d801a108201ac0fb182a04cc55e83d1087600d402e8457014e0d8c06c83df0bf617fc5fc86490cce0bd470f84e3073e0ac45f2832f00a900d65eb8107006a01bc159403580c6114422a8133020e2af45778a2d018e071c0b180351e6602940f380e71b1e076a031c455020e078c031405d809e301202dc06900ba01ec35e8c870aea3aac03a8f2100b630a468d40759d5632347904069801a017403d8c79098e12e435e8c870aea160c09a829f02820f9c0bc8d711e4207e4635830703ba115c32d8421146e01a202ec03907fa01ec63c85750b0602e414f807503ba01740ca809480bb049403d86bd199609c4142805d00f220fc43180150f4101e67be86430bb604ec29886a280bb003443b83cd1225001e082805c800b001c0028de680eb32dc5898155019d013e006807e8097003402740138f5a002c3dd400d8252004c006841b1b2a1e8a009c0130252003420d8d9480270044025400d825201e4006828100220522006c07902520524008814b00f204a40a480111eb61e7c00683a70166046c03a8125012e004c13989048027004c1ad839102fa2eba04bc09702a6004a04bc0130b5e1934476407580f204a40a4801102363d6c3cf80b3001a049403a801306b60e440be80cd0c9a054c47d4075825202cc13982b300ea0fcc0da88f080eb04a4059800d132223ec08d822500ea26a203cc7d500f21ef4006812901661f140c285ae80f304a40fe87e7030e1ea42c080090f420a2428582dd064600343e580b30faa10941df81250f8a061410a82bf071237340c1857105a618b433683da801b003402c800d0f4501d613f8c21036a0aec0d5826c801b0034025c129029100362c084eb012e026c0dc81a9035a012c0d08f5b0502055409485cb0aea3474105822d001a08a403a813502b635c406082b5020619946cf83c900f2119408582ad14c101d627580970b02026c0dc81551eb604a42e58575050201d40db81f90471026e04d80971eb60a0409485cb0a16281c2da809d13be393c6f48173027e03f43cf804c813b04a46d1409b8342025c6ca8f5b0502055427581290b0211ec2e5850b140e15d428280db13be05d46cb8d99059e097c20d4097812e15d40a540979b2a04a404b83270835025e2c082811b2a04a40068325083502560b98e4e8127040407d8e731385022604485c680df3bec69a806e811f172c0014035964e04cc5ca8a99006a005c22a8453171a2e4405380d90bf60bfc0698aca80ff171403d85cc80d73c0c035406184f21e7202bc149007300e4094881c8073015c01c858680af0acc02b8f5b103a01843ce40578ff600e440f82b31eb620740ae879c80730acc03d879d1026023c40e80610ff600e413b80570d96311403f406184f60182047c07b1eb60aca02bc58d0b1e149429384ad00ae096a046c3ab012d01fe768879c80f717042d3816d0b4e01ec03f85c10876023c09288f1011a260453d88591e1e00c404a408f8b82169c03d807f0c6614142b982a1024a23c40b586c310b10236478827502d501fe03f80839a0e0aca03fc5b3056605542c181d104f61d2a03ec3511c4901c63d7800b0fa5009601280a902de186a037c28f04d5017e799835900bd01ae26c831f09ea109c3b8839105da3dd41b58369087e029417c83f880d30d5c1a9406383621e8a030c2790005017e118891c80ab3b34165830d08ad014e14a82210ad62512023cca5152e36fa00ac2770029011629e8060807b014c14e402d8482092a014c4e317f1008e04f8ab280430084014802303ae28a42c285830ffd008e02a8021004600a4331803d013201145988a2916062f5401680470876018c0078bcb0a1a0662016c1cb16aa2f54581806f015e00b46cf806307ce01cc5e5402d87a22c0c0648bd5145228940088d071b2a241c0aa827100fe0504016805f0366159451b80df0256187c31186d701de184c313816702d2055c7428cd30d76102c4de405f87a228a4030804b15b6054416a86b2808b0084057806f002200a401181c71b2a341c01e8099008a10ec0238f0f051e0432027c28f13b900b62a38553009e0fbc1f48451005901166cf814f020228dc02285471be6025c0078ab4807b00a401080230022341c6ca80af1bd200f402f814f020228dc2a38e050531017e21d805f008d00f60148021004606fc33184ed166228a45818bd504b207cc5e5803d00c7367c0f48bd0801b013c0068a93009500b615a81ce804700840148d730046075c04e87fd1441008e01080291ae600b403180230b060a645144063804200b46f48055005235cc057837b0a160a645988b9f023e2b6c080814f007b10ec02383e708a62f5a011c6631bd20c8c008806f015e0c840de803d08760e8c02381d3004500f60a78101140900b603480210cc600446ca80291ae602bc02a803d099e160c50a8a291442293401682510c2e050429a82c6807b198c276801100c6))) (q (ReplayFast.packedGroup 6 0x164007843b0062011c01481730472071c1018007145d0046082800500b228b4098812f00922f5c0148065034a0a6403b80fe801f015c0028451002210ec00786bd0152009400d8131058a04bc6b883e71ce60c1c05c88c9002e081c00a401b801e001421d86bd015200942bb845102860504008844b0042152c2a983c5078e011432d801b145a019c19d8349005a04244378509007612445ff83e10119008621d80a900420fa2012c00f000a10ec35e80a90022112c01084511e9635c41f383c7060e063c05c400f801e001421d82c500b6112c010c1350069003e0028451002210ec0078131026e00f4023806d1ae20f9c76282a3060e304c05c8173047e00840d182e8804300140a0830700ee005c0d381df08a2112c1d189cf1eae1ae411b8abd0112303453e8025182d003e0028451002210ec02480a91ae20f9c0078375027e008c6278e73047d003e00284510876012405483e7060e02e46b8801105d2007c0c78022800b00840078149005e04b40028011121210343cf89351b5635c41f3806d0646196c11f83730375003e03c85cb000a38440a4802f006604bc0968c15162e303400783d506b6242425540339c2204b405d8c15162e01cc606402f800a05242e580b3006637ac4a78c15005e0f4448489351e662bbc0768088806700142e5890900f228b2017c055085a2052002c043016616840a480110b9600146d18c69020203f40378229005e089c02084ed03ee07d409f402f80c6006a002cd9d0292013409b804300160a8c2e581a700a6000409a8017016600142ea80a10156085c26c858f0da619dc0178495007e3d9c62b848900a100be00b806b0066286401783d501921e4c67340538292172c1bf851f1eae0a4c0318202800b172c6038b19157e303c5be8a59000a0a4c5fd404d8b96005c15585cb016636741644043801636743cf8149025e04b42e5804d0086087c028c3e700c2014a026c0ad011d010e0a480510b9604c4096847b14ea0b9c6b8823d0dce01340218079012601f402f4051829204bc098812d0022172c0388da318d21d04058810100a208fa038c0710526008a039c3d500a90136373879f009a0404051405386fe014a038c125002e0aac435405391c6026c029894c8013002c004406180c2084458583d517e901be50d865a804302cc0278090801b008400680b3088e11342258bd916662c145e981e9179d0036006843b00ae17c409f400d80ae0f9c21d813f001a2f645e98b33160a07a40398bce8043015c09f800b00420022035cb4100d6005a005c2b3009e09ec092800b04f606ac6338ec500ae0a6c132400b8356319c00b800b0536015a005c039054e0854005406b93420492009c01300ad018616986211b660842017c2ff06063022005c02f04f601bc027800a80b7088c05440458a96011201ec03d0151011e02d8048805310ec05c83fd0151002e0058002803305ec0cb401380220022005c27900160acc13880611d221e842ef80130ad63cac36e85db1a121f4413c800b056609c40308e910f42004c2b58f2b0dba176c6848ec5020e177c25087c2802709e43f38039001709e4004c097001205dc3f3400980160024059807b1b6a1e72005c7c50ab61e843d482751d010026092801300161ea421d809f04ea136402384090dfe1c044df86d30d961b54334865d0cee1a3c0c0800900d61efa004c7a1034e1e74004850f013229544fb8081010e27a2009c00b0f5210ec04f84d900c6011c3d9840d09c9002e3ce800b015e13643d4827508121b4c3658c710cee1a3c00987a1042a099c17686f68027160c2868f0f039a1f2c18c86910fa9002e3d4827508121b4c36586d50cba19dc3478181003202bc009800b00e21bcc37a806a803310ec0a4401580ae085400a802900dd0056037801104e209ec027883f010621e404880b300320a1400a8862810715f403740558f96203c0418055016602a414f804880ab203c02a808302fe203a041c991012a071447d4055812a26a402a88fb00a709dc02940558022025402a86dd0bb634242ef899a80ab08944d480951966217435f8107132215ac147813c809301ec65f801980f63dbc02a80830cf2012400c843b00621f2c3dd87a70f42140c3ef405580aa00644084055803201ec33c8f6f00921fcc40c88030726203200cc07b1ede19e4024843b0032020c01882630f41006603d8f6f0cf2015400c80f9031a008a02acdf500f6005c3ce80491ede19e410a883f0fda1fc43f7870306da1faa01cc083053e00e41598d07053e0522024c07b1c2500a613c804f0005006e51680b70116006c331800103c6072c0e3801716962bbc55e8b5b004e029402a802902221764799862705a2119c0b44029820a28b405b80490052053a02ac2f105962f9417e82fb0179012651680b70116006c0f181c7002e198c5a58abd014a0124606805505e20bf41658be480ab2bbc0138663157a00042f3811119523ccc6ba81631c4a02d2024ca2d03c6071c00b80b70116198c55e80a515de009c5a58c15003600047088ecd180a2f9417d804880530f4435c80b70116006c0f181c7002e198c000843b00aa035c5f28b4b15de2af406380a5017e2c5c0148c0d1e660bf4117402996960f4422883df0052301205fc6b30c22339c71d8dfd05e202f66028e51181902c60e081588113) (q (ReplayFast.packedGroup 4 0x4c0aa8057087600c40a0800700163614022801b021e2d2c2238f4b000a002c001824f00ae10ec0188001002605540078141000e3614006801b021e2d2c02e8eb509da2bd401b82ef088e0f440088c6b13a604dc5a28b41151e2cdc5a780a7005619d2008c001000a000c1278057001e10ec01881410016004c0aa800701d200741f3801f08ae01746c2800d1d6a0ba403281890045003615182990019002e07d80008007000c00580ac800f160c2ba81f880070004002843b0566055400185830072015c018857503a1000e159800304f6245400c807e8003001421d80070016015c018804700020a8c02e80111d6a006c1de8015002e02ac4a0809c803701d400c89be802b002c003800500ae10ec0188001026a011c02e8013088e35c432d8271065e004409b8131050a0f44649810f0c3a2bd45638a8f010a049a000c0050016015c21d8031008e001c00a800100ba004409c804b1d6a136412e86cb0d1e005c6de828b12d5005e00c8914802b00140058057087600c402382990003001c002844717a6003c5e782ff15ba009c0058057087600c402383d100ba00441e580e1178a0d2c5408a6d058a04bc4eb8b050002339a008c989003201a2003c007058a015c0f18a2d026a03aa003c005001e115c02c8057034a015c00880050286) (ReplayFast.packedGroup 0 0x48125009e00140008003049e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22032 : (runProg 6 (evenMask 217) (s22032,get4 s22032 0) p22032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h64 h78 h80 h86 h91 h96 h106 h109 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1399 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1401 27) 28) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22032 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5003 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1169,(R Z6158 u111 111),Z1169,Z1169⟩,⟨(R Z2290 u106 106),(R Z7836 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3412⟩,⟨⟨(R Z249 u22 22),(R (R Z5332 u26 26) u109 109),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u86 Z1544 86),(R Z6897 u46 46),(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2634,Z3739⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z5559 u109 109),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u4 Z1837 4),(R Z7256 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2821 53),(R Z4047 u78 78)⟩,⟨⟨Z947,(R (R (R Z5780 u60 60) u106 106) u124 124),Z947,Z947⟩,⟨Z2026,Z7653,Z2026,Z2026⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5194 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6556 u46 46),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3456⟩,⟨⟨Z334,(R (R Z5373 u26 26) u106 106),Z334,Z334⟩,⟨Z1599,(R Z7006 u111 111),Z1599,Z1599⟩,(R Z2716 u124 124),Z3792⟩,⟨⟨Z660,(R (R Z5677 u60 60) u124 124),Z660,Z660⟩,⟨(R u53 Z1888 53),(R Z7328 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2914 57),(R Z4214 u106 106)⟩,⟨⟨(R u53 Z1039 53),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2057,(R Z7738 u111 111),Z2057,Z2057⟩,Z3206,(R (R (R Z4781 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5249,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1339,Z6666,Z1339,Z1339⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3614⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z5394 u26 26) u60 60) u109 109) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1712,(R Z7036 u64 64),Z1712,Z1712⟩,(R u117 Z2741 117),Z3841⟩,⟨⟨(R u80 Z791 80),Z5718,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1961,(R Z7387 u64 64),Z1961,Z1961⟩,(R u121 Z2935 121),(R (R (R Z4304 u26 26) u60 60) u124 124)⟩,⟨⟨(R u86 Z1113 86),(R Z5837 u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2100 57),Z7770,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3293,(R (R Z4861 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5285 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1478,Z6823,Z1478,Z1478⟩,(R u121 (R u117 Z2544 117) 121),Z3689⟩,⟨⟨Z447,(R (R Z5529 u60 60) u124 124),Z447,Z447⟩,⟨Z1803,(R Z7151 u64 64),Z1803,Z1803⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨(R u65 Z851 65),(R (R Z5744 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1984,(R Z7574 u46 46),Z1984,Z1984⟩,(R u121 Z2979 121),(R Z4588 u106 106)⟩,⟨⟨Z1132,Z6006,Z1132,Z1132⟩,⟨Z2230,(R Z7805 u111 111),Z2230,Z2230⟩,Z3337,(R (R (R Z4895 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1177,(R Z6218 u46 46),Z1177,Z1177⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7842 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3420⟩,⟨⟨(R u86 Z270 86),(R Z5339 u26 26),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u32 Z1555 32),(R Z6914 u111 111),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2649,Z3758⟩,⟨⟨Z605,(R (R Z5569 u60 60) u124 124),Z605,Z605⟩,⟨(R u68 Z1853 68),(R Z7275 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2845 117),(R Z4088 u15 15)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5787 u60 60) u106 106) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2030,(R Z7666 u64 64),Z2030,Z2030⟩,(R (R Z3179 u46 46) u64 64),Z4702⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5199 u26 26),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1271 121),(R Z6588 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2404,Z3496⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z5379 u26 26) u60 60) u106 106) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z7013 u111 111),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R u53 Z2722 53),Z3809⟩,⟨⟨(R Z677 u46 46),(R (R Z5690 u60 60) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1909 117),(R Z7342 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2920 57),(R Z4240 u120 120)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5815 u60 60) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2067,(R Z7745 u111 111),Z2067,Z2067⟩,(R Z3232 u64 64),(R (R (R Z4823 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u20 20),Z5259,(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R u4 Z158 4) u12 12) u20 20)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z6686 u64 64),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,Z2494,Z3620⟩,⟨⟨(R u1 Z398 1),(R Z5402 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1744,Z7112,Z1744,Z1744⟩,(R u117 Z2745 117),Z3868⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R Z5722 u60 60) u124 124),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨Z1966,(R Z7393 u46 46),Z1966,Z1966⟩,(R u121 Z2939 121),(R (R Z4501 u60 60) u124 124)⟩,⟨⟨(R u86 Z1117 86),(R (R Z5850 u60 60) u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R Z2131 u106 106) u109 109),Z7782,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R (R Z3314 u96 96) u120 120),(R (R Z4868 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5295 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1496,(R Z6847 u64 64),Z1496,Z1496⟩,Z2576,Z3710⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5539 u60 60) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1814,(R Z7160 u111 111),Z1814,Z1814⟩,(R u117 Z2787 117),(R Z3982 u78 78)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R (R Z5750 u60 60) u124 124),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z1998,Z7595,Z1998,Z1998⟩,(R u57 Z3011 57),(R (R Z4610 u60 60) u124 124)⟩,⟨⟨Z1146,(R Z6028 u64 64),Z1146,Z1146⟩,⟨(R Z2238 u111 111),(R Z7817 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3352,(R Z4903 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,Z6274,Z1181,Z1181⟩,⟨(R Z2318 u46 46),(R Z7848 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3427⟩,⟨⟨(R Z303 u15 15),(R (R (R Z5360 u26 26) u60 60) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1562 32),(R Z6958 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2663,Z3763⟩,⟨⟨(R Z620 u15 15),(R Z5583 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u68 Z1860 68),(R Z7282 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2865,(R (R (R Z4110 u15 15) u60 60) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2038,(R Z7678 u46 46),Z2038,Z2038⟩,(R Z3183 u46 46),(R (R Z4722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5206 u26 26),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1319,Z6634,Z1319,Z1319⟩,Z2412,Z3543⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z5383 u26 26),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1659,(R Z7021 u64 64),Z1659,Z1659⟩,(R u53 Z2729 53),Z3828⟩,⟨⟨(R u80 Z734 80),(R (R Z5699 u60 60) u124 124),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1937,(R Z7366 u46 46),Z1937,Z1937⟩,(R u57 Z2927 57),(R Z4267 u26 26)⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2079 u120 120),(R Z7756 u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3237,(R (R (R Z4846 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5266,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1450,(R (R Z6697 u46 46) u64 64),Z1450,Z1450⟩,(R u80 Z2498 80),Z3645⟩,⟨⟨(R u65 Z422 65),(R Z5410 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1763 u106 106),(R Z7133 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2751 117),Z3876⟩,⟨⟨Z811,(R Z5726 u109 109),Z811,Z811⟩,⟨Z1972,Z7503,Z1972,Z1972⟩,(R u121 Z2943 121),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u86 Z1122 86),(R (R Z5861 u60 60) u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,(R Z7787 u46 46),Z2189,Z2189⟩,Z3318,(R (R Z4877 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5304 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1500,(R Z6865 u46 46),Z1500,Z1500⟩,Z2598,Z3726⟩,⟨⟨Z526,(R (R (R Z5548 u60 60) u106 106) u124 124),Z526,Z526⟩,⟨Z1818,(R (R Z7171 u64 64) u111 111),Z1818,Z1818⟩,(R u53 Z2807 53),(R Z3994 u78 78)⟩,⟨⟨(R u86 Z897 86),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2007,(R Z7604 u64 64),Z2007,Z2007⟩,(R u57 (R u27 Z3015 27) 57),(R (R (R Z4637 u60 60) u109 109) u124 124)⟩,⟨⟨Z1154,(R Z6086 u46 46),Z1154,Z1154⟩,⟨Z2242,(R Z7822 u64 64),Z2242,Z2242⟩,Z3359,(R Z4932 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5047 u15 15) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1209 86),(R Z6386 u46 46),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2388,(R (R Z7852 u64 64) u111 111),Z2388,Z2388⟩,Z3445⟩,⟨⟨Z327,(R (R Z5365 u26 26) u109 109),Z327,Z327⟩,⟨(R u27 Z1571 27),(R Z6978 u46 46),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2678,Z3784⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5660 u60 60) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1871,(R (R Z7291 u64 64) u111 111),Z1871,Z1871⟩,(R Z2881 u64 64),(R Z4120 u15 15)⟩,⟨⟨(R u68 Z1015 68),Z5801,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2046,(R (R Z7686 u64 64) u111 111),Z2046,Z2046⟩,Z3199,Z4730⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5227 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1335 u92 92),(R Z6650 u64 64),(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R Z2426 u15 15),Z3594⟩,⟨⟨(R u68 Z372 68),(R Z5388 u26 26),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u65 Z1698 65),(R Z7030 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2737 117),Z3835⟩,⟨⟨Z742,(R Z5708 u106 106),Z742,Z742⟩,⟨(R Z1949 u46 46),(R Z7379 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2931 121),(R Z4279 u26 26)⟩,⟨⟨(R u86 Z1104 86),(R (R Z5833 u109 109) u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2083,(R Z7762 u64 64),Z2083,Z2083⟩,Z3259,(R Z4852 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1471,(R Z6710 u64 64),Z1471,Z1471⟩,Z2507,Z3675⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5415 u26 26) u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1787,Z7140,Z1787,Z1787⟩,(R u53 Z2755 53),Z3880⟩,⟨⟨(R u65 Z840 65),(R Z5731 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1976,(R (R Z7561 u46 46) u111 111),Z1976,Z1976⟩,(R u57 Z2951 57),(R (R Z4574 u106 106) u120 120)⟩,⟨⟨(R u86 Z1126 86),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2207,(R (R Z7795 u64 64) u111 111),Z2207,Z2207⟩,Z3323,(R (R (R Z4886 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5311 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1516 32),(R (R Z6878 u46 46) u111 111),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2609,Z3733⟩,⟨⟨(R Z544 u91 91),(R Z5555 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u4 Z1828 4),(R Z7226 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2817 53),(R (R (R Z4037 u60 60) u78 78) u124 124)⟩,⟨⟨Z917,(R (R Z5767 u106 106) u109 109),Z917,Z917⟩,⟨Z2016,(R Z7626 u64 64),Z2016,Z2016⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨Z1160,Z6142,Z1160,Z1160⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7829 u46 46) u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3384,(R Z4968 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5008 u15 15) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1172,(R Z6166 u64 64),Z1172,Z1172⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7837 u46 46) u111 111),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3413⟩,⟨⟨Z250,(R (R Z5336 u26 26) u120 120),Z250,Z250⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6898 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2635,Z3741⟩,⟨⟨(R u68 Z587 68),(R (R Z5562 u109 109) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),(R Z7261 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2822 53),(R Z4053 u15 15)⟩,⟨⟨Z950,(R (R (R (R Z5783 u60 60) u106 106) u120 120) u124 124),Z950,Z950⟩,⟨(R Z2027 u111 111),(R Z7656 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 (R u117 Z3142 117) 121),Z4686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5196 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1254 57),(R Z6568 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2400 u78 78) u106 106),Z3458⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5374 u26 26) u106 106) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7008 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R (R Z2717 u120 120) u124 124),Z3801⟩,⟨⟨Z669,Z5679,Z669,Z669⟩,⟨(R u117 Z1900 117),(R Z7331 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2916 57),Z4220⟩,⟨⟨(R u53 Z1041 53),(R Z5812 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2058,Z7739,Z2058,Z2058⟩,Z3208,(R (R (R (R Z4796 u26 26) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5250 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1340 u92 92),(R Z6670 u64 64),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3615⟩,⟨⟨Z387,(R (R Z5395 u26 26) u109 109),Z387,Z387⟩,⟨Z1729,(R Z7049 u46 46),Z1729,Z1729⟩,(R u117 Z2742 117),Z3854⟩,⟨⟨(R u80 Z793 80),Z5719,(R u80 Z793 80),(R u80 Z793 80)⟩,⟨Z1962,(R Z7388 u46 46),Z1962,Z1962⟩,(R u121 Z2936 121),(R (R Z4409 u60 60) u124 124)⟩,⟨⟨(R u86 Z1114 86),(R (R Z5840 u60 60) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2102 57),(R Z7772 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3311 u120 120) u124 124),(R (R Z4862 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1479,(R Z6825 u46 46),Z1479,Z1479⟩,(R u121 (R u117 Z2550 117) 121),Z3691⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5533,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1805,(R Z7154 u46 46),Z1805,Z1805⟩,(R u117 Z2784 117),Z3885⟩,⟨⟨Z859,Z5745,Z859,Z859⟩,⟨Z1986,Z7576,Z1986,Z1986⟩,(R u121 Z2981 121),Z4604⟩,⟨⟨Z1134,Z6010,Z1134,Z1134⟩,⟨Z2235,(R (R Z7812 u46 46) u111 111),Z2235,Z2235⟩,Z3339,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5021 u15 15) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,(R Z6222 u111 111),Z1178,Z1178⟩,⟨Z2308,(R (R Z7843 u46 46) u111 111),Z2308,Z2308⟩,Z3422⟩,⟨⟨(R Z276 u78 78),(R Z5354 u26 26),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1557 32),(R Z6916 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2659,Z3759⟩,⟨⟨Z606,(R (R Z5574 u60 60) u124 124),Z606,Z606⟩,⟨(R u68 Z1854 68),(R Z7277 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2846 117),(R (R Z4092 u15 15) u109 109)⟩,⟨⟨(R Z968 u91 91),(R Z5789 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2032,(R Z7672 u64 64),Z2032,Z2032⟩,(R Z3180 u64 64),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5200 u26 26) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1279 121),(R Z6614 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2406,Z3538⟩,⟨⟨(R u4 Z347 4),(R (R Z5380 u26 26) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7015 u64 64),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u53 Z2724 53),Z3823⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5694 u120 120),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u117 Z1913 117),Z7356,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2921 57),Z4245⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z5816,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2071,(R Z7747 u64 64),Z2071,Z2071⟩,(R Z3233 u64 64),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5260 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u27 Z1352 27),(R (R Z6690 u46 46) u111 111),(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R u80 Z2495 80),Z3635⟩,⟨⟨(R u65 Z415 65),(R (R Z5404 u26 26) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1760 u106 106),(R Z7114 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2747 117),Z3873⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),Z5723,(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨Z1968,(R (R Z7394 u46 46) u64 64),Z1968,Z1968⟩,(R u121 Z2940 121),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u86 Z1119 86),(R (R Z5851 u60 60) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2151,(R Z7783 u46 46),Z2151,Z2151⟩,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z4873 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5297,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1497,(R Z6852 u46 46),Z1497,Z1497⟩,Z2581,Z3713⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5540,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1815,(R Z7163 u46 46),Z1815,Z1815⟩,(R u117 (R u86 Z2788 86) 117),(R (R Z3986 u26 26) u78 78)⟩,⟨⟨(R u86 Z891 86),(R (R Z5751 u60 60) u124 124),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2001,(R Z7596 u64 64),Z2001,Z2001⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z1150,Z6030,Z1150,Z1150⟩,⟨Z2239,Z7818,Z2239,Z2239⟩,Z3353,(R Z4926 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,(R Z6278 u46 46),Z1182,Z1182⟩,⟨(R Z2319 u46 46),(R (R Z7849 u46 46) u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3428⟩,⟨⟨Z304,(R Z5362 u26 26),Z304,Z304⟩,⟨(R u27 Z1564 27),(R Z6967 u46 46),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2665,Z3775⟩,⟨⟨(R Z621 u15 15),(R (R Z5584 u60 60) u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u68 Z1862 68),(R Z7286 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2871,(R (R (R Z4112 u15 15) u60 60) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z5794 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2040,(R Z7681 u64 64),Z2040,Z2040⟩,Z3196,(R (R Z4725 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5207 u26 26),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1320,(R Z6638 u46 46),Z1320,Z1320⟩,Z2413,Z3589⟩,⟨⟨(R u68 Z366 68),(R Z5385 u26 26),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u1 Z1663 1),(R Z7023 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3829⟩,⟨⟨(R u80 Z736 80),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R Z1945 u46 46),(R Z7369 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2928 57),(R (R Z4273 u26 26) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R Z5827 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2080 u120 120),(R Z7758 u64 64),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3244,(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5267,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1455,(R (R Z6698 u46 46) u64 64),Z1455,Z1455⟩,(R u80 Z2499 80),Z3647⟩,⟨⟨(R u65 Z424 65),(R Z5411 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1765,(R Z7134 u111 111),Z1765,Z1765⟩,(R u117 Z2752 117),Z3877⟩,⟨⟨(R u1 Z814 1),(R (R Z5728 u109 109) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1973,(R Z7530 u64 64),Z1973,Z1973⟩,(R u121 Z2944 121),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R u86 Z1123 86),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2194,(R Z7790 u64 64),Z2194,Z2194⟩,Z3319,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5305,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1503 32),(R Z6870 u46 46),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2602,Z3727⟩,⟨⟨Z532,(R Z5550 u106 106),Z532,Z532⟩,⟨(R u4 Z1822 4),(R Z7184 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2808 53),(R Z4001 u78 78)⟩,⟨⟨(R u86 Z901 86),(R (R Z5763 u106 106) u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2009,(R Z7615 u111 111),Z2009,Z2009⟩,(R u121 Z3036 121),(R (R (R Z4640 u60 60) u109 109) u124 124)⟩,⟨⟨Z1155,(R Z6090 u111 111),Z1155,Z1155⟩,⟨Z2243,(R Z7824 u111 111),Z2243,Z2243⟩,Z3373,(R (R Z4933 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1211 86),(R Z6446 u64 64),(R u86 Z1211 86),(R u86 Z1211 86)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3446⟩,⟨⟨Z328,(R (R (R Z5370 u26 26) u60 60) u124 124),Z328,Z328⟩,⟨Z1593,(R Z6981 u64 64),Z1593,Z1593⟩,Z2696,Z3786⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5662,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u53 Z1874 53),(R Z7292 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2882,(R Z4190 u26 26)⟩,⟨⟨Z1023,(R (R Z5804 u60 60) u124 124),Z1023,Z1023⟩,⟨Z2047,Z7735,Z2047,Z2047⟩,Z3200,(R (R Z4737 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5229,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1336 u92 92),Z6654,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2454,Z3595⟩,⟨⟨(R u68 Z373 68),(R Z5389 u26 26),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1700 65),(R (R Z7031 u46 46) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2738 117),Z3837⟩,⟨⟨Z745,(R (R (R Z5714 u60 60) u106 106) u124 124),Z745,Z745⟩,⟨Z1954,(R Z7380 u111 111),Z1954,Z1954⟩,(R u121 Z2932 121),(R (R (R Z4301 u26 26) u60 60) u124 124)⟩,⟨⟨(R u86 Z1107 86),(R (R Z5834 u109 109) u120 120),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2086 57),(R (R Z7765 u46 46) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3260 u111 111),(R (R Z4855 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5277 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1472,(R Z6727 u46 46),Z1472,Z1472⟩,(R u57 (R u53 Z2512 53) 57),Z3677⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5416 u26 26) u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1796,(R Z7141 u46 46),Z1796,Z1796⟩,(R u53 Z2756 53),Z3881⟩,⟨⟨(R u65 Z843 65),(R (R Z5735 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R (R Z7563 u46 46) u64 64),Z1977,Z1977⟩,(R u57 Z2952 57),(R (R (R Z4577 u60 60) u106 106) u124 124)⟩,⟨⟨(R u86 Z1127 86),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2210,(R Z7796 u64 64),Z2210,Z2210⟩,Z3331,(R Z4888 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5329 u26 26),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1531 86),(R Z6879 u46 46),(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2611,Z3735⟩,⟨⟨(R u68 Z574 68),(R (R Z5556 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1831 4),(R Z7237 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2818 53),(R (R (R Z4039 u60 60) u78 78) u124 124)⟩,⟨⟨(R u27 Z928 27),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z2022,(R (R Z7629 u46 46) u64 64),Z2022,Z2022⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z1161,Z6146,Z1161,Z1161⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7831 u64 64) u111 111),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3385,(R (R (R Z4976 u15 15) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5009 u15 15) u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1173,Z6206,Z1173,Z1173⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7839 u46 46) u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3415⟩,⟨⟨(R Z251 u22 22),(R (R (R Z5337 u26 26) u60 60) u124 124),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1553,(R Z6900 u64 64),Z1553,Z1553⟩,Z2639,Z3753⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u68 Z1848 68),(R Z7264 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2843 117),(R Z4080 u15 15)⟩,⟨⟨Z956,(R (R Z5785 u106 106) u120 120),Z956,Z956⟩,⟨(R Z2028 u111 111),(R Z7657 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5197 u26 26),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1268 121),(R Z6585 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2402,Z3489⟩,⟨⟨(R u4 Z340 4),(R (R Z5377 u26 26) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7009,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R (R Z2718 u120 120) u124 124),Z3803⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z5684 u60 60) u109 109) u124 124),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u117 Z1903 117),Z7337,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2917 57),(R Z4222 u109 109)⟩,⟨⟨(R u53 Z1043 53),(R Z5813 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2061,(R Z7740 u64 64),Z2061,Z2061⟩,Z3209,(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5255 u60 60) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z6674 u46 46),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,Z2492,Z3617⟩,⟨⟨(R u1 Z389 1),(R (R Z5396 u26 26) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1734,(R Z7064 u46 46),Z1734,Z1734⟩,(R u117 Z2743 117),Z3861⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),Z5720,(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1963,(R Z7391 u64 64),Z1963,Z1963⟩,(R u121 Z2937 121),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u86 Z1115 86),(R (R Z5844 u60 60) u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2123 121),(R Z7775 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5290 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1485,(R Z6828 u64 64),Z1485,Z1485⟩,(R u121 (R u117 Z2551 117) 121),Z3692⟩,⟨⟨(R Z462 u12 12),(R Z5534 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1808,(R Z7155 u111 111),Z1808,Z1808⟩,(R u117 Z2785 117),Z3886⟩,⟨⟨Z864,(R (R (R Z5747 u60 60) u120 120) u124 124),Z864,Z864⟩,⟨Z1990,(R Z7577 u64 64),Z1990,Z1990⟩,Z2999,(R Z4608 u120 120)⟩,⟨⟨Z1135,(R Z6014 u46 46),Z1135,Z1135⟩,⟨(R Z2236 u111 111),(R (R Z7814 u46 46) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3341,(R (R (R Z4901 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5025 u15 15) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,Z6266,Z1179,Z1179⟩,⟨Z2310,(R (R Z7845 u46 46) u64 64),Z2310,Z2310⟩,Z3424⟩,⟨⟨Z281,(R (R Z5355 u26 26) u109 109),Z281,Z281⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z6928 u46 46),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,Z2660,Z3761⟩,⟨⟨Z608,(R (R Z5578 u60 60) u124 124),Z608,Z608⟩,⟨(R u68 Z1857 68),(R Z7279 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2847 117),(R Z4104 u15 15)⟩,⟨⟨(R Z969 u91 91),(R Z5790 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2033,(R Z7674 u46 46),Z2033,Z2033⟩,(R (R Z3181 u46 46) u64 64),(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5204 u26 26) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1280 121),(R Z6626 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2407,Z3539⟩,⟨⟨(R u4 Z353 4),(R (R Z5381 u26 26) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7017,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u53 Z2725 53),Z3826⟩,⟨⟨(R u80 Z732 80),(R (R Z5695 u60 60) u124 124),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R Z1919 u109 109),(R Z7361 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2922 57),Z4246⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z5820 u60 60) u109 109) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2077 u120 120),(R Z7753 u64 64),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z3234 u64 64),(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5261,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u27 Z1358 27),(R (R Z6692 u46 46) u111 111),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u80 Z2496 80),Z3637⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5405 u26 26) u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1761,(R Z7117 u64 64),Z1761,Z1761⟩,(R u117 Z2748 117),Z3874⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z5724,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1970,(R (R Z7396 u64 64) u111 111),Z1970,Z1970⟩,(R u121 Z2941 121),Z4520⟩,⟨⟨(R u86 Z1120 86),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2157 u46 46),(R Z7784 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5300 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1498,(R Z6855 u64 64),Z1498,Z1498⟩,Z2582,Z3719⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5542 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1816,(R (R Z7167 u46 46) u111 111),Z1816,Z1816⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z3987 u26 26) u78 78)⟩,⟨⟨Z894,Z5752,Z894,Z894⟩,⟨Z2003,(R Z7601 u46 46),Z2003,Z2003⟩,(R u57 Z3013 57),Z4620⟩,⟨⟨Z1151,Z6034,Z1151,Z1151⟩,⟨(R Z2240 u111 111),(R Z7819 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3355,(R Z4928 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5039 u15 15) u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1191 32),(R Z6280 u46 46),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2320 u46 46),(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3430⟩,⟨⟨(R Z306 u15 15),(R (R Z5363 u26 26) u106 106),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u27 Z1566 27),(R Z6970 u64 64),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2666,Z3780⟩,⟨⟨Z637,(R (R Z5585 u60 60) u124 124),Z637,Z637⟩,⟨(R u68 Z1863 68),(R (R Z7287 u46 46) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2878,(R Z4116 u15 15)⟩,⟨⟨(R u68 Z1008 68),(R Z5795 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2042,(R (R Z7682 u46 46) u111 111),Z2042,Z2042⟩,Z3197,(R (R Z4726 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5224,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1331,(R Z6642 u111 111),Z1331,Z1331⟩,Z2415,Z3591⟩,⟨⟨(R u68 Z367 68),(R (R Z5386 u26 26) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1689 65),(R Z7026 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),Z3830⟩,⟨⟨(R u80 Z737 80),(R (R Z5705 u60 60) u124 124),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1947,(R Z7373 u46 46),Z1947,Z1947⟩,(R u57 Z2929 57),(R (R Z4275 u26 26) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2081 u120 120),(R Z7759 u46 46),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3246,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5268 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1469,(R (R Z6700 u46 46) u64 64),Z1469,Z1469⟩,(R u80 Z2500 80),Z3651⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5412 u26 26) u60 60) u120 120) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1776,(R Z7136 u64 64),Z1776,Z1776⟩,Z2753,Z3878⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5729 u60 60) u109 109) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,(R Z7535 u46 46),Z1974,Z1974⟩,(R u121 Z2945 121),Z4552⟩,⟨⟨(R u86 Z1124 86),(R (R Z5866 u60 60) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2196,(R (R Z7791 u46 46) u111 111),Z2196,Z2196⟩,Z3320,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1504 32),(R Z6873 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2607,Z3729⟩,⟨⟨(R Z540 u91 91),(R Z5551 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1825 4),(R Z7187 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2809 53),(R Z4003 u78 78)⟩,⟨⟨(R u86 Z908 86),(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2010,(R Z7619 u46 46),Z2010,Z2010⟩,(R u121 Z3037 121),(R Z4645 u109 109)⟩,⟨⟨Z1157,(R Z6098 u64 64),Z1157,Z1157⟩,⟨Z2247,(R Z7826 u64 64),Z2247,Z2247⟩,Z3375,(R (R (R Z4934 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6490 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3451⟩,⟨⟨Z329,(R Z5371 u26 26),Z329,Z329⟩,⟨Z1594,(R Z7000 u64 64),Z1594,Z1594⟩,(R (R Z2713 u120 120) u124 124),Z3787⟩,⟨⟨Z657,(R (R (R Z5669 u60 60) u106 106) u124 124),Z657,Z657⟩,⟨(R u53 Z1879 53),(R Z7316 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2883 u64 64),Z4198⟩,⟨⟨(R u53 Z1036 53),Z5806,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2050,Z7736,Z2050,Z2050⟩,Z3204,(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5231 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1337 u92 92),(R Z6658 u46 46),(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2459,Z3596⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z5390 u26 26) u109 109),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u65 Z1703 65),(R (R Z7033 u46 46) u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2739 117),Z3839⟩,⟨⟨Z748,(R Z5716 u106 106),Z748,Z748⟩,⟨Z1957,(R Z7384 u46 46),Z1957,Z1957⟩,(R u121 Z2933 121),(R (R (R Z4302 u26 26) u60 60) u124 124)⟩,⟨⟨(R u86 Z1108 86),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2089 57),(R (R Z7767 u64 64) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3261 u111 111),(R (R (R Z4856 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5282 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1473,(R Z6760 u46 46),Z1473,Z1473⟩,(R u57 (R u53 Z2518 53) 57),Z3684⟩,⟨⟨Z436,(R Z5417 u26 26),Z436,Z436⟩,⟨Z1799,(R Z7144 u64 64),Z1799,Z1799⟩,(R u53 Z2758 53),Z3882⟩,⟨⟨(R u65 Z845 65),Z5737,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1981,(R (R Z7565 u64 64) u111 111),Z1981,Z1981⟩,(R u57 Z2954 57),(R (R (R Z4578 u60 60) u106 106) u124 124)⟩,⟨⟨(R u86 Z1128 86),(R (R Z5872 u60 60) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2215,Z7797,Z2215,Z2215⟩,Z3333,(R (R (R Z4891 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z225,(R (R Z5330 u26 26) u106 106),Z225,Z225⟩,⟨Z1533,(R (R Z6880 u46 46) u64 64),Z1533,Z1533⟩,Z2613,Z3737⟩,⟨⟨(R u80 (R u68 Z577 68) 80),Z5557,(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u4 Z1833 4),(R Z7254 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2819 53),(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨(R u27 Z935 27),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z2024 u111 111),(R (R Z7631 u64 64) u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4681 u60 60) u124 124)⟩,⟨⟨Z1164,Z6150,Z1164,Z1164⟩,⟨Z2273,(R Z7833 u46 46),Z2273,Z2273⟩,Z3386,(R Z4977 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5011 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1176,Z6214,Z1176,Z1176⟩,⟨(R Z2293 u124 124),(R (R Z7841 u64 64) u111 111),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3417⟩,⟨⟨(R u86 Z264 86),(R Z5338 u26 26),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6910,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,Z2645,Z3756⟩,⟨⟨Z599,(R Z5564 u109 109),Z599,Z599⟩,⟨(R u68 Z1851 68),Z7272,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2844 117),(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5786 u60 60) u106 106) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2029 u111 111),(R Z7659 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3158,(R (R Z4697 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5198 u26 26) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1270 121),(R Z6586 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2403,Z3495⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5378 u26 26) u106 106) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1604 u91 91) u96 96),Z7010,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2721 53),Z3806⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5686 u109 109),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u117 Z1907 117),(R Z7339 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2918 57),Z4230⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5814 u60 60) u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2065,(R Z7744 u46 46),Z2065,Z2065⟩,Z3211,(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5258 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z6678 u111 111),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,(R u80 Z2493 80),Z3619⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5400 u26 26) u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1736,(R Z7067 u64 64),Z1736,Z1736⟩,(R u117 Z2744 117),Z3866⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z5721 u120 120),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1965,(R (R Z7392 u46 46) u111 111),Z1965,Z1965⟩,(R u121 Z2938 121),(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R u86 Z1116 86),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2125 121),(R Z7779 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3313 u96 96) u124 124),(R (R Z4867 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5291 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1495,Z6842,Z1495,Z1495⟩,Z2560,Z3696⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5538 u120 120),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1813,(R Z7159 u46 46),Z1813,Z1813⟩,(R u117 (R u86 Z2786 86) 117),(R (R Z3963 u60 60) u124 124)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5748 u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1995,(R Z7594 u111 111),Z1995,Z1995⟩,(R u57 Z3010 57),(R (R Z4609 u60 60) u124 124)⟩,⟨⟨Z1137,(R Z6018 u111 111),Z1137,Z1137⟩,⟨(R Z2237 u111 111),(R (R Z7816 u64 64) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3351,(R (R (R Z4902 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5026 u15 15) u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,Z6270,Z1180,Z1180⟩,⟨(R Z2316 u46 46),(R (R Z7847 u64 64) u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3425⟩,⟨⟨(R Z302 u15 15),(R (R Z5359 u26 26) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6931 u64 64),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,Z2661,Z3762⟩,⟨⟨Z609,(R (R (R Z5581 u60 60) u120 120) u124 124),Z609,Z609⟩,⟨(R u68 Z1859 68),(R Z7280 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2848 117),(R (R Z4108 u15 15) u120 120)⟩,⟨⟨(R u68 Z999 68),(R (R Z5792 u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2036,(R Z7677 u64 64),Z2036,Z2036⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4721 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5205 u26 26) u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1282 u91 91),Z6630,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2409,Z3540⟩,⟨⟨(R u68 Z361 68),(R (R Z5382 u26 26) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z7018 u46 46),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,(R u53 Z2728 53),Z3827⟩,⟨⟨(R u80 Z733 80),(R Z5698 u120 120),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1924,Z7365,Z1924,Z1924⟩,(R u57 Z2926 57),(R Z4265 u26 26)⟩,⟨⟨(R u117 Z1062 117),(R Z5822 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2078,Z7754,Z2078,Z2078⟩,(R Z3235 u64 64),(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5265 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1447,(R Z6694 u46 46),Z1447,Z1447⟩,Z2497,Z3644⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5409 u26 26) u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1762 u106 106),Z7131,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2749 117),Z3875⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R Z5725 u109 109),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨Z1971,(R Z7397 u64 64),Z1971,Z1971⟩,(R u121 Z2942 121),(R Z4540 u120 120)⟩,⟨⟨(R u86 Z1121 86),(R (R Z5860 u60 60) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2161 u46 46),(R Z7786 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3317,(R (R Z4876 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5303 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1499,(R Z6859 u46 46),Z1499,Z1499⟩,Z2585,Z3725⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5547 u106 106) u120 120),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1817,(R (R Z7169 u46 46) u64 64),Z1817,Z1817⟩,Z2806,(R (R Z3988 u26 26) u78 78)⟩,⟨⟨(R u86 Z895 86),(R (R Z5753 u106 106) u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2004,(R Z7602 u111 111),Z2004,Z2004⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4636 u109 109) u120 120)⟩,⟨⟨Z1153,Z6082,Z1153,Z1153⟩,⟨(R Z2241 u111 111),(R Z7820 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3357,(R (R Z4929 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1202 32),(R Z6282 u111 111),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2321,(R (R Z7851 u46 46) u64 64),Z2321,Z2321⟩,Z3441⟩,⟨⟨Z322,(R Z5364 u26 26),Z322,Z322⟩,⟨Z1568,Z6973,Z1568,Z1568⟩,Z2667,Z3782⟩,⟨⟨Z639,Z5586,Z639,Z639⟩,⟨(R u68 Z1864 68),(R (R Z7289 u46 46) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2880 u64 64),(R Z4118 u15 15)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5799 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,(R (R Z7684 u46 46) u64 64),Z2044,Z2044⟩,Z3198,(R (R Z4727 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5226,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1334,Z6646,Z1334,Z1334⟩,Z2418,Z3593⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R (R Z5387 u26 26) u60 60) u124 124),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R u65 Z1692 65),(R Z7028 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2736 53),Z3833⟩,⟨⟨(R u80 Z739 80),(R (R Z5706 u60 60) u124 124),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R Z1948 u46 46),(R Z7376 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2930 121),(R Z4277 u26 26)⟩,⟨⟨(R u86 Z1103 86),(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2082 u120 120),(R Z7760 u111 111),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3258 u111 111),(R (R Z4851 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5269 u106 106) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1470,(R (R Z6706 u64 64) u111 111),Z1470,Z1470⟩,(R Z2501 u111 111),Z3671⟩,⟨⟨(R u65 Z428 65),(R (R Z5414 u26 26) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1782,Z7139,Z1782,Z1782⟩,(R u53 Z2754 53),Z3879⟩,⟨⟨(R u1 Z819 1),(R Z5730 u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1975,(R Z7538 u64 64),Z1975,Z1975⟩,Z2946,(R Z4566 u106 106)⟩,⟨⟨(R u86 Z1125 86),(R (R Z5867 u60 60) u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2198,(R (R Z7793 u46 46) u64 64),Z2198,Z2198⟩,Z3321,(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5310 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1510,(R Z6874 u46 46),Z1510,Z1510⟩,Z2608,Z3732⟩,⟨⟨(R Z543 u91 91),Z5552,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1827 4),(R Z7223 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2810 53),(R Z4005 u78 78)⟩,⟨⟨Z914,(R (R Z5766 u106 106) u109 109),Z914,Z914⟩,⟨Z2013,(R Z7622 u64 64),Z2013,Z2013⟩,(R u121 Z3039 121),(R Z4647 u109 109)⟩,⟨⟨Z1158,(R Z6100 u64 64),Z1158,Z1158⟩,⟨(R Z2264 u12 12),(R (R Z7827 u46 46) u111 111),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3382,(R (R (R (R Z4949 u15 15) u26 26) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z6492 u64 64),Z1235,Z1235⟩,(R (R Z2398 u78 78) u109 109),Z3454⟩,⟨⟨Z330,(R Z5372 u26 26),Z330,Z330⟩,⟨Z1595,(R Z7005 u46 46),Z1595,Z1595⟩,(R (R Z2714 u120 120) u124 124),Z3789⟩,⟨⟨Z658,(R Z5670 u106 106),Z658,Z658⟩,⟨(R u53 Z1885 53),Z7322,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2884 u64 64),Z4206⟩,⟨⟨(R u53 Z1038 53),(R (R Z5808 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2052,(R Z7737 u46 46),Z2052,Z2052⟩,Z3205,(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5232 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1338 u92 92),(R Z6662 u111 111),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3613⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R (R Z5393 u26 26) u109 109) u120 120),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1706,(R (R Z7035 u64 64) u111 111),Z1706,Z1706⟩,(R u117 Z2740 117),Z3840⟩,⟨⟨(R Z757 u111 111),(R Z5717 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1959,(R Z7385 u111 111),Z1959,Z1959⟩,(R u121 Z2934 121),(R (R (R Z4303 u26 26) u60 60) u124 124)⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 Z2095 57),(R Z7768 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3263 u111 111),(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5283,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1474,(R Z6775 u46 46),Z1474,Z1474⟩,(R u121 (R u117 Z2538 117) 121),Z3686⟩,⟨⟨Z440,(R Z5528 u120 120),Z440,Z440⟩,⟨Z1802,(R Z7148 u46 46),Z1802,Z1802⟩,(R u53 Z2759 53),Z3883⟩,⟨⟨(R u65 Z849 65),(R (R Z5740 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1982,Z7569,Z1982,Z1982⟩,(R u121 Z2977 121),(R (R (R Z4579 u60 60) u106 106) u124 124)⟩,⟨⟨Z1129,Z6002,Z1129,Z1129⟩,⟨Z2224,(R Z7800 u111 111),Z2224,Z2224⟩,Z3335,(R (R Z4894 u78 78) u120 120)⟩⟩,⟨⟨⟨Z228,(R Z5331 u26 26),Z228,Z228⟩,⟨(R u86 Z1535 86),(R (R Z6882 u64 64) u111 111),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2623,Z3738⟩,⟨⟨(R u68 Z581 68),Z5558,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1836 4),Z7255,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2820 53),(R Z4045 u78 78)⟩,⟨⟨Z944,(R Z5778 u106 106),Z944,Z944⟩,⟨(R Z2025 u111 111),(R Z7648 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z1165,(R Z6154 u46 46),Z1165,Z1165⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7834 u111 111),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3390,(R Z4978 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22032 ok22032)
